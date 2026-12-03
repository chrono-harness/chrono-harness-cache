//! Pack selected cache files in caller order and publish the complete archive.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::text::exec_same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::text::exec_same_text;

verus! {
enum InstallLock {
    Blocking,
    Try,
}

/// Select the lock mode only for the documented install-groups argument forms.
fn select_install_lock(args: &[String]) -> (mode: Option<InstallLock>)
    ensures mode == if args@.len() >= 4 && args@[0]@ == "--stage"@ && args@[2]@ == "--host-root"@ {
        if args@.len() == 4 { Some(InstallLock::Blocking) }
        else if args@.len() == 5 && args@[4]@ == "--try-lock"@ { Some(InstallLock::Try) }
        else { None }
    } else { None },
{
    if args.len() < 4
        || !exec_same_text(args[0].as_str(), "--stage")
        || !exec_same_text(args[2].as_str(), "--host-root")
    {
        return None;
    }
    match args.len() {
        4 => Some(InstallLock::Blocking),
        5 if exec_same_text(args[4].as_str(), "--try-lock") => Some(InstallLock::Try),
        _ => None,
    }
}

/// Check the observed file length and identity on both sides of the streamed copy.
pub fn complete_member(expected: u64, unread: u64, final_size: u64, same_file: bool) -> (ok: bool)
    ensures ok == (unread == 0 && expected == final_size && same_file),
{
    unread == 0 && expected == final_size && same_file
}

/// Count a group as restorable only when each observed existing file matches.
pub fn group_compatible(compatible: bool, missing: bool, matches: bool) -> (ok: bool)
    ensures ok == (compatible && (missing || matches)),
{
    compatible && (missing || matches)
}

/// Only the designated regular manifest may open a staged archive.
pub fn accepts_manifest(named: bool, regular: bool, bytes: u64, limit: u64) -> (ok: bool)
    ensures ok == (named && regular && 0 < bytes <= limit),
{
    named && regular && 0 < bytes && bytes <= limit
}

/// Propagate an incomplete archive without invoking the destination writer.
pub fn publish_archive<A, V, E, P: FnOnce(A) -> Result<V, E>>(
    ready: Result<A, E>, publish: P,
) -> (out: Result<V, E>)
    requires forall|a: A| publish.requires((a,)),
    ensures match ready {
        Err(e) => out == Err::<V, E>(e),
        Ok(a) => publish.ensures((a,), out),
    },
{
    match ready {
        Ok(archive) => publish(archive),
        Err(e) => Err(e),
    }
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        InstallLock, accepts_manifest, complete_member, group_compatible, publish_archive,
        select_install_lock,
    };
    use crate::files::{file_identity, relative_path};
    use flate2::{Compression, GzBuilder};
    use rustix::fs::{FlockOperation, Mode, OFlags, flock, open, openat};
    use rustix::io::Errno;
    use serde::Deserialize;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::{self, File, Metadata};
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    use std::path::Path;
    use tar::{Builder, Header};
    use tempfile::NamedTempFile;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        fingerprint: String,
        manifest_path: String,
        manifest: String,
        groups: Vec<Group>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Group {
        id: String,
        paths: Vec<String>,
    }

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub(crate) fn admit_name(path: &str) -> Result<()> {
        relative_path(path)?;
        if path.split('/').any(|part| part.is_empty() || part == ".") {
            return Err(format!("non-canonical archive path: {path:?}").into());
        }
        Ok(())
    }

    fn validate(request: &Request) -> Result<()> {
        if request.fingerprint.len() != 64
            || !request
                .fingerprint
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        {
            return Err("expected a lowercase SHA-256 fingerprint".into());
        }
        admit_name(&request.manifest_path)?;
        let mut paths = BTreeSet::from([request.manifest_path.as_str()]);
        let mut ids = BTreeSet::new();
        if request.groups.is_empty() {
            return Err("empty cache archive".into());
        }
        for group in &request.groups {
            if group.id.is_empty() || !ids.insert(&group.id) {
                return Err("empty or duplicate group id".into());
            }
            for name in &group.paths {
                admit_name(name)?;
                if !paths.insert(name) {
                    return Err(format!("duplicate archive entry: {name}").into());
                }
            }
        }
        for path in &paths {
            for (slash, _) in path.match_indices('/') {
                if paths.contains(&path[..slash]) {
                    return Err(format!("regular archive entry is also a directory: {path}").into());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn open_member(root: &File, name: &str) -> Result<File> {
        let mut dir = root.try_clone()?;
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
        let mut parts = name.split('/').peekable();
        while let Some(part) = parts.next() {
            let mode = if parts.peek().is_some() {
                flags | OFlags::DIRECTORY
            } else {
                flags
            };
            dir = File::from(openat(&dir, part, mode, Mode::empty())?);
        }
        Ok(dir)
    }

    pub(crate) fn identity(file: &Metadata) -> (u64, u64, i64, i64, i64, i64) {
        (
            file.dev(),
            file.ino(),
            file.mtime(),
            file.mtime_nsec(),
            file.ctime(),
            file.ctime_nsec(),
        )
    }

    fn header(size: u64, mode: u32) -> Header {
        let mut header = Header::new_ustar();
        header.set_size(size);
        header.set_mode(mode);
        header.set_uid(0);
        header.set_gid(0);
        header.set_mtime(0);
        header.set_entry_type(tar::EntryType::Regular);
        header
    }

    fn append<W: Write>(tar: &mut Builder<W>, root: &File, name: &str) -> Result<()> {
        let input = open_member(root, name)?;
        let before = input.metadata()?;
        if !before.is_file() {
            return Err(format!("expected regular cache file: {name}").into());
        }
        let mut stream = input.take(before.len());
        tar.append_data(
            &mut header(before.len(), before.mode() & 0o777),
            name,
            &mut stream,
        )?;
        let after = stream.get_ref().metadata()?;
        if !complete_member(
            before.len(),
            stream.limit(),
            after.len(),
            identity(&before) == identity(&after),
        ) {
            return Err(format!("file changed while packing: {name}").into());
        }
        Ok(())
    }

    fn write_groups(
        request: &Request,
        root: &File,
        output: &mut File,
    ) -> Result<BTreeMap<String, u64>> {
        let gz = GzBuilder::new()
            .mtime(0)
            .filename(request.fingerprint.as_bytes())
            .write(output, Compression::fast());
        let mut tar = Builder::new(gz);
        let manifest = request.manifest.as_bytes();
        tar.append_data(
            &mut header(manifest.len() as u64, 0o644),
            &request.manifest_path,
            manifest,
        )?;
        tar.get_mut().flush()?;
        let mut position = tar.get_mut().get_mut().stream_position()?;
        let mut sizes = BTreeMap::new();
        for group in &request.groups {
            for name in &group.paths {
                append(&mut tar, root, name)?;
            }
            tar.get_mut().flush()?;
            let end = tar.get_mut().get_mut().stream_position()?;
            sizes.insert(
                group.id.clone(),
                end.checked_sub(position)
                    .ok_or("archive position moved backwards")?,
            );
            position = end;
        }
        tar.into_inner()?.finish()?.flush()?;
        Ok(sizes)
    }

    fn pack(root: &Path, output: &Path, request: Request) -> Result<String> {
        validate(&request)?;
        let dir = File::from(open(
            root,
            OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?);
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut temp = NamedTempFile::new_in(parent)?;
        let ready = write_groups(&request, &dir, temp.as_file_mut()).and_then(|groups| {
            let (sha256, bytes) = file_identity(temp.path())?;
            let receipt = serde_json::json!({"sha256":sha256, "bytes":bytes, "group_sizes":groups});
            Ok((temp, format!("{receipt}\n")))
        });
        publish_archive(ready, |(temp, receipt)| {
            temp.persist(output)?;
            Ok(receipt)
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct UnpackRequest {
        sha256: String,
        bytes: u64,
        manifest_path: String,
        manifest_max_bytes: u64,
    }

    fn stage_files(archive: &mut File, directory: &Path, request: &UnpackRequest) -> Result<u64> {
        archive.rewind()?;
        let mut decoder = flate2::read::GzDecoder::new(archive);
        let mut tar = tar::Archive::new(&mut decoder);
        let mut count: u64 = 0;
        for entry in tar.entries()? {
            let mut entry = entry?;
            let name = std::str::from_utf8(&entry.path_bytes())?.to_owned();
            admit_name(&name)?;
            let regular = entry.header().entry_type() == tar::EntryType::Regular;
            let size = entry.size();
            if count == 0
                && !accepts_manifest(
                    name == request.manifest_path,
                    regular,
                    size,
                    request.manifest_max_bytes,
                )
            {
                return Err("missing or invalid cache archive manifest".into());
            }
            if !regular {
                return Err(format!("unexpected archive member type: {name}").into());
            }
            let output = directory.join(name);
            fs::create_dir_all(output.parent().ok_or("missing archive member directory")?)?;
            let mut file = File::create_new(output)?;
            if io::copy(&mut entry, &mut file)? != size {
                return Err("incomplete cache archive member".into());
            }
            file.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
            count = count
                .checked_add(1)
                .ok_or("archive member count overflow")?;
        }
        if count == 0 {
            return Err("empty cache archive".into());
        }
        // The tar terminator can precede the gzip footer.
        io::copy(&mut decoder, &mut io::sink())?;
        Ok(count)
    }

    fn unpack(input: &Path, output: &Path, request: UnpackRequest) -> Result<String> {
        admit_name(&request.manifest_path)?;
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let mut file = File::from(open(input, flags, Mode::empty())?);
        let meta = file.metadata()?;
        if !meta.is_file() || meta.len() != request.bytes {
            return Err("cache archive length differs".into());
        }
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        // Capture and authenticate the same bytes the tar reader will consume.
        let mut captured = NamedTempFile::new_in(parent)?;
        let copied = io::copy(&mut (&mut file).take(request.bytes), captured.as_file_mut())?;
        if copied != request.bytes
            || file.read(&mut [0; 1])? != 0
            || file_identity(captured.path())?.0 != request.sha256
        {
            return Err("cache archive digest or length differs".into());
        }
        let stage = tempfile::tempdir_in(parent)?;
        let ready =
            stage_files(captured.as_file_mut(), stage.path(), &request).map(|count| (stage, count));
        publish_archive(ready, |(stage, count)| {
            rustix::fs::renameat_with(
                rustix::fs::CWD,
                stage.path(),
                rustix::fs::CWD,
                output,
                rustix::fs::RenameFlags::NOREPLACE,
            )?;
            Ok(format!(
                "{}\n",
                serde_json::json!({"members":count,"sha256":request.sha256,"bytes":request.bytes})
            ))
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct InstallRequest {
        groups: Vec<Group>,
    }

    fn directory_flags() -> OFlags {
        OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW
    }

    struct Created {
        path: String,
        device: u64,
        inode: u64,
        directory: bool,
    }

    fn rollback(target: &File, created: &[Created]) -> Result<()> {
        use rustix::fs::{AtFlags, statat, unlinkat};
        for entry in created.iter().rev() {
            let (parent, name) = split_name(&entry.path);
            let Some(dir) = open_parents(target, parent, None)? else {
                continue;
            };
            let live = match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(live) => live,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(err) => return Err(err.into()),
            };
            if live.st_dev as u64 != entry.device || live.st_ino as u64 != entry.inode {
                continue;
            }
            let flag = if entry.directory {
                AtFlags::REMOVEDIR
            } else {
                AtFlags::empty()
            };
            match unlinkat(&dir, name, flag) {
                Ok(()) => (),
                Err(err)
                    if err == rustix::io::Errno::NOENT
                        || (entry.directory && err == rustix::io::Errno::NOTEMPTY) =>
                {
                    ()
                }
                Err(err) => return Err(err.into()),
            }
        }
        Ok(())
    }

    fn open_parents(
        root: &File,
        parent: &str,
        mut create: Option<&mut Vec<Created>>,
    ) -> Result<Option<File>> {
        let mut dir = root.try_clone()?;
        let mut prefix = String::new();
        for name in parent.split('/').filter(|name| !name.is_empty()) {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(name);
            let next = match openat(&dir, name, directory_flags(), Mode::empty()) {
                Ok(fd) => File::from(fd),
                Err(rustix::io::Errno::NOENT) => {
                    let Some(entries) = create.as_deref_mut() else {
                        return Ok(None);
                    };
                    let ours =
                        match rustix::fs::mkdirat(&dir, name, Mode::from_bits_truncate(0o755)) {
                            Ok(()) => true,
                            Err(rustix::io::Errno::EXIST) => false,
                            Err(err) => return Err(err.into()),
                        };
                    let fd = File::from(openat(&dir, name, directory_flags(), Mode::empty())?);
                    if ours {
                        let meta = fd.metadata()?;
                        entries.push(Created {
                            path: prefix.clone(),
                            device: meta.dev(),
                            inode: meta.ino(),
                            directory: true,
                        });
                    }
                    fd
                }
                Err(err) => return Err(err.into()),
            };
            dir = next;
        }
        Ok(Some(dir))
    }

    fn same_bytes(left: &mut File, right: &mut File) -> Result<bool> {
        use sha2::{Digest, Sha256};
        if left.metadata()?.len() != right.metadata()?.len() {
            return Ok(false);
        }
        let mut local = digest_io::IoWrapper(Sha256::new());
        let mut staged = digest_io::IoWrapper(Sha256::new());
        io::copy(left, &mut local)?;
        io::copy(right, &mut staged)?;
        Ok(local.0.finalize() == staged.0.finalize())
    }

    fn split_name(path: &str) -> (&str, &str) {
        path.rsplit_once('/').unwrap_or(("", path))
    }

    enum Existing {
        Missing,
        Equal,
        Conflict,
    }

    fn observe(target: &File, path: &str, source: &mut File) -> Result<Existing> {
        use rustix::fs::{AtFlags, FileType, statat};
        let (parent, name) = split_name(path);
        let Some(dir) = open_parents(target, parent, None)? else {
            return Ok(Existing::Missing);
        };
        let st = match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(st) => st,
            Err(rustix::io::Errno::NOENT) => return Ok(Existing::Missing),
            Err(err) => return Err(err.into()),
        };
        match FileType::from_raw_mode(st.st_mode) {
            FileType::RegularFile => {
                let mut live = open_member(&dir, name)?;
                if !live.metadata()?.is_file() {
                    return Err("live cache entry changed type".into());
                }
                Ok(if same_bytes(&mut live, source)? {
                    Existing::Equal
                } else {
                    Existing::Conflict
                })
            }
            FileType::Symlink => Err(format!("linked cache entry: {path}").into()),
            _ => Ok(Existing::Conflict),
        }
    }

    fn install_missing(
        stage: &File,
        target: &File,
        paths: &[String],
        created: &mut Vec<Created>,
    ) -> Result<()> {
        for path in paths {
            let (parent, name) = split_name(path);
            let source_dir =
                open_parents(stage, parent, None)?.ok_or("missing staged directory")?;
            let source = open_member(&source_dir, name)?;
            if !source.metadata()?.is_file() {
                return Err("staged cache member is not regular".into());
            }
            let dest =
                open_parents(target, parent, Some(created))?.ok_or("missing cache directory")?;
            let meta = source.metadata()?;
            rustix::fs::linkat(&source_dir, name, &dest, name, rustix::fs::AtFlags::empty())?;
            created.push(Created {
                path: path.clone(),
                device: meta.dev(),
                inode: meta.ino(),
                directory: false,
            });
        }
        Ok(())
    }

    fn install_groups(
        stage: &Path,
        target: &Path,
        request: InstallRequest,
        lock: InstallLock,
    ) -> Result<String> {
        let operation = match lock {
            InstallLock::Blocking => FlockOperation::LockExclusive,
            InstallLock::Try => FlockOperation::NonBlockingLockExclusive,
        };
        let target = File::from(open(target, directory_flags(), Mode::empty())?);
        match flock(&target, operation) {
            Err(Errno::WOULDBLOCK) if matches!(lock, InstallLock::Try) => {
                return Err("cache installation lock is held".into());
            }
            result => result?,
        }
        let stage = File::from(open(stage, directory_flags(), Mode::empty())?);
        let mut names = BTreeSet::new();
        let mut ids = BTreeSet::new();
        let mut accepted = Vec::new();
        let mut missing = Vec::new();
        for group in request.groups {
            if group.id.is_empty() || group.paths.is_empty() || !ids.insert(group.id.clone()) {
                return Err("empty group or duplicate group id".into());
            }
            let mut compatible = true;
            let mut absent = Vec::new();
            for path in group.paths {
                admit_name(&path)?;
                if !names.insert(path.clone()) {
                    return Err(format!("duplicate staged file: {path}").into());
                }
                let mut source = open_member(&stage, &path)?;
                if !source.metadata()?.is_file() {
                    return Err(format!("invalid staged file: {path}").into());
                }
                let state = observe(&target, &path, &mut source)?;
                let absent_file = matches!(state, Existing::Missing);
                compatible =
                    group_compatible(compatible, absent_file, matches!(state, Existing::Equal));
                if absent_file {
                    absent.push(path);
                }
            }
            if compatible {
                accepted.push(group.id);
                missing.extend(absent);
            }
        }
        let mut created = Vec::new();
        if let Err(err) = install_missing(&stage, &target, &missing, &mut created) {
            rollback(&target, &created)
                .map_err(|failure| format!("{err}; cache installation rollback: {failure}"))?;
            return Err(err);
        }
        let result = serde_json::json!({"restored":accepted,"installed":missing.len()});
        Ok(format!("{result}\n"))
    }

    pub(super) fn install_command(args: &[String]) -> Result<String> {
        let lock = select_install_lock(args).ok_or(
            "expected install-groups --stage DIRECTORY --host-root DIRECTORY [--try-lock]",
        )?;
        install_groups(
            Path::new(&args[1]),
            Path::new(&args[3]),
            serde_json::from_reader(io::stdin().lock())?,
            lock,
        )
    }

    pub(super) fn unpack_command(args: &[String]) -> Result<String> {
        let [archive, source, dest, output] = args else {
            return Err("expected unpack-files --archive ARCHIVE --output DIRECTORY".into());
        };
        if archive != "--archive" || dest != "--output" {
            return Err("expected unpack-files --archive ARCHIVE --output DIRECTORY".into());
        }
        unpack(
            Path::new(source),
            Path::new(output),
            serde_json::from_reader(io::stdin().lock())?,
        )
    }

    pub(super) fn dispatch(args: &[String]) -> Result<String> {
        let [host, root, destination, output] = args else {
            return Err("expected pack-files --host-root DIR --output ARCHIVE".into());
        };
        if host != "--host-root" || destination != "--output" {
            return Err("expected pack-files --host-root DIR --output ARCHIVE".into());
        }
        pack(
            Path::new(root),
            Path::new(output),
            serde_json::from_reader(io::stdin().lock())?,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    native::dispatch(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn unpack(args: &[String]) -> Result<String, String> {
    native::unpack_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn install(args: &[String]) -> Result<String, String> {
    native::install_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{admit_name, identity, open_member};
