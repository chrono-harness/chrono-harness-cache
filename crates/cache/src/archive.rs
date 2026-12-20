//! Pack selected cache files in caller order and publish the complete archive.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::text::exec_same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::text::exec_same_text;

verus! {
pub open spec fn hex_digit(c: u8) -> bool { 48 <= c <= 57 || 97 <= c <= 102 }

pub fn fingerprint(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() == 64 && forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] bytes@[i])),
{
    if bytes.len() != 64 { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() == 64, forall|j:int| 0 <= j < i ==> hex_digit(#[trigger] bytes@[j]),
        decreases bytes.len()-i,
    {
        let c = bytes[i];
        if !(b'0' <= c && c <= b'9' || b'a' <= c && c <= b'f') { return false; }
        i += 1;
    }
    true
}

pub enum Member { InvalidManifest, InvalidType, Accept }

pub fn member(count: u64, named: bool, regular: bool, size: u64, limit: u64) -> (action: Member)
    ensures action == if count == 0 && !(named && regular && 0 < size <= limit) {
        Member::InvalidManifest
    } else if !regular { Member::InvalidType } else { Member::Accept },
{
    if count == 0 && !accepts_manifest(named, regular, size, limit) { Member::InvalidManifest }
    else if !regular { Member::InvalidType } else { Member::Accept }
}

pub fn accepted_group<T>(compatible: bool, id: T, absent: Vec<String>) -> (out: Option<(T,Vec<String>)>)
    ensures out == if compatible { Some((id,absent)) } else { None },
{
    if compatible { Some((id,absent)) } else { None }
}

pub fn same_created_entry(device: u64, inode: u64, expected_device: u64, expected_inode: u64)
    -> (ok: bool)
    ensures ok == (device == expected_device && inode == expected_inode),
{
    device == expected_device && inode == expected_inode
}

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
        InstallLock, complete_member, group_compatible, publish_archive, select_install_lock,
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

    // verus-boundary 1f9c40aea67fd1081e1aed29f374066dc23b7a7dfac6d3f94a85f75c3c4bde59 Check native slash-separated path components after accepts_relative validation.
    pub(crate) fn admit_name(path: &str) -> Result<()> {
        relative_path(path)?;
        if path.split('/').any(|part| part.is_empty() || part == ".") {
            return Err(format!("non-canonical archive path: {path:?}").into());
        }
        Ok(())
    }

    // verus-boundary 6b64bc0eac7c73531dbeb870a1e7811e395d7628dd7c992bb41626595d4c838b Feed the request into fingerprint, then check the native path and group indexes for duplicate or colliding names.
    fn validate(request: &Request) -> Result<()> {
        if !super::fingerprint(request.fingerprint.as_bytes()) {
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

    // verus-boundary 74aef3c1f2d686f43d68f37c5e6c6a202163b1a9aa3cfa73a7359b43366d310b Walk the native descriptor tree via openat with no-follow flags.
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

    // verus-boundary d8d0b15d0b8d595696670e2564d47544a8b9d37b376552210cb8dafa8d5ccabc Read native device, inode, timestamps and lengths for complete_member.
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

    // verus-boundary 5ab19c2276d7eb28e991d999eb79a729a74c9a1ce2bfbf68bb290080a3713eff Construct the deterministic tar header through the native archive library.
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

    // verus-boundary f53b17bc6e777ec3391892393b914f0cfd66c6f4578b22c4f0f3bee08d876df6 Stream a regular file and supply its before and after metadata to complete_member.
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

    // verus-boundary a185d2d3009b8de12af6214cc9af7c18768896a74f252d7b55f491a704095b9a Stream manifest and selected group files through the tar and gzip encoders.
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

    // verus-boundary 983b06e91a6eab5b2d8e776d4844a938101132450c0ffa4a4689eee970b2a06a Provide the temporary file and destination rename to publish_archive.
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

    // verus-boundary 6e3160ba958c1e9d5419c7c48cb8c9aeddf01f6fd9e7de3cb784fcc89f29636e Read tar headers into member, perform exclusive writes and consume the gzip footer.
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
            match super::member(
                count,
                name == request.manifest_path,
                regular,
                size,
                request.manifest_max_bytes,
            ) {
                super::Member::InvalidManifest => {
                    return Err("missing or invalid cache archive manifest".into());
                }
                super::Member::InvalidType => {
                    return Err(format!("unexpected archive member type: {name}").into());
                }
                super::Member::Accept => {}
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

    // verus-boundary 7a54b6b19e9a06104627df6e4ea89d59c5c35ee467d7e0e4369ee5371150f780 Verify the captured archive bytes and supply staged files to publish_archive.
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

    // verus-boundary 22b02f809a120b2c9fbababdd9c6f046c5c39a0460b08e55eb7cbb7d55afdfc5 Construct the Unix directory open flags for no-follow traversal.
    fn directory_flags() -> OFlags {
        OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW
    }

    struct Created {
        path: String,
        device: u64,
        inode: u64,
        directory: bool,
    }

    // verus-boundary b9fcff623dcca23458786908ba5750c0eaecbfbd40117015e5672576ab3dce44 Pass device and inode observations to same_created_entry before unlinkat cleanup.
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
            if !super::same_created_entry(
                live.st_dev as u64,
                live.st_ino as u64,
                entry.device,
                entry.inode,
            ) {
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

    // verus-boundary f61b1a44d2d57a1b4e323bf1d30c08212c2cdf05757d2ad3de42f7ca5c86a36b Open or create the native parent chain and retain ownership coordinates for rollback.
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

    // verus-boundary c5e73610170d19f7acc9c0f6d2128a9b801fe1ae67b614e517d8036ba3d4a49a Compare two opened files with native metadata and buffered reads.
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

    // verus-boundary 017fdc9e9b88098d57a9d54a81a90aad17f42348966d88603298c25b867028cb Split the already admitted Unix path into parent and basename for openat.
    fn split_name(path: &str) -> (&str, &str) {
        path.rsplit_once('/').unwrap_or(("", path))
    }

    enum Existing {
        Missing,
        Equal,
        Conflict,
    }

    // verus-boundary fb10d8f7084c720bfd0714c685c580b580c41a6c04c5967b3908c0372abbb908 Read the target directory entry and compare an opened regular file with the staged source.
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

    // verus-boundary 1390bb46ed45522ac0df11d3574fc68671f7ba992a7392233daef98a667ba392 Install missing files through native exclusive handles and retain their device and inode.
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

    // verus-boundary 01058e3bd45a61032140ffc7d48ff10f59f213f84fbf2437c52894619cd75d0f Hold the native target lock while group_compatible and accepted_group select staged members and rollback handles failed writes.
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
            if let Some((id, absent)) = super::accepted_group(compatible, group.id, absent) {
                accepted.push(id);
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

    // verus-boundary 958aa1ed37eddaf98458cb0ba63904b632cb1e914fe0f1ec8d8a8ef449420731 Decode the install request and obtain the requested filesystem lock via select_install_lock.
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

    // verus-boundary 0515404b427645d07e7c472c0a0bf241548e597d28046c4e6534c1e9b085c651 Decode native argument paths and stdin into the unpack request.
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

    // verus-boundary d8c593b3a61c0edd18cbc26aba332c8ae4277128a27ce2f421ef2e432670fcf5 Decode native argument paths and stdin into the pack request.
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
// verus-boundary 33ba15a7668fe99d99fc8be2b0ea839d152a4b5f9e9cc2b6b4b5af6b210fa7ec Render the native tar writer error for the CLI.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    native::dispatch(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1ab95c745015027bde49d7b764dce9c530187ef6c0e19ffefd79b1a89ca3181f Render the native unpack error for the CLI.
pub(crate) fn unpack(args: &[String]) -> Result<String, String> {
    native::unpack_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9644d1e928610bce83e3baedd61319b21971b204c90342431bfd00fc51d0d005 Render the native installation error for the CLI.
pub(crate) fn install(args: &[String]) -> Result<String, String> {
    native::install_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{admit_name, identity, open_member};
