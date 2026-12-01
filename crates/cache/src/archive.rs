//! Pack selected cache files in caller order and publish the complete archive.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// Check the observed file length and identity on both sides of the streamed copy.
pub fn complete_member(expected: u64, unread: u64, final_size: u64, same_file: bool) -> (ok: bool)
    ensures ok == (unread == 0 && expected == final_size && same_file),
{
    unread == 0 && expected == final_size && same_file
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
    use super::{accepts_manifest, complete_member, publish_archive};
    use crate::files::{file_identity, relative_path};
    use flate2::{Compression, GzBuilder};
    use rustix::fs::{Mode, OFlags, open, openat};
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

    fn admit_name(path: &str) -> Result<()> {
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

    fn open_member(root: &File, name: &str) -> Result<File> {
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

    fn identity(file: &Metadata) -> (u64, u64, i64, i64, i64, i64) {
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
