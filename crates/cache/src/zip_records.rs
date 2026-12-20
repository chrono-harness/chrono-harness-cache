//! Restore a flat ZIP of independently produced records into a private staging directory.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub fn zip_header(same_name: bool, same_method: bool, encrypted: bool) -> (ok: bool)
    ensures ok == (same_name && same_method && !encrypted),
{
    same_name && same_method && !encrypted
}

/// The native decoder supplies ranges sorted by local header offset.
pub fn ranges_disjoint(ranges: &[(u64,u64)]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 < i < ranges.len() ==> ranges@[i-1].1 <= ranges@[i].0),
{
    let mut i = 1usize;
    while i < ranges.len()
        invariant 1 <= i, forall|j:int| 0 < j < i ==> ranges@[j-1].1 <= ranges@[j].0,
        decreases ranges.len()-i,
    {
        if ranges[i-1].1 > ranges[i].0 { return false; }
        i += 1;
    }
    true
}

pub fn zip_member(kind: u32, method: u16, encrypted: bool, size: u64, limit: u64) -> (ok: bool)
    ensures ok == ((kind == 0 || kind == 8) && (method == 0 || method == 8)
                    && !encrypted && size <= limit),
{
    (kind == 0 || kind == 8) && (method == 0 || method == 8) && !encrypted && size <= limit
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::zip_member;
    use crate::{archive::admit_name, record_stage::record_total};
    use flate2::bufread::DeflateDecoder;
    use rawzip::ZipArchive;
    use serde::Deserialize;
    use std::{
        fs::{File, OpenOptions},
        io::{self, Read},
        path::Path,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Limits {
        max_archive_bytes: u64,
        max_record_bytes: u64,
        max_bytes: u64,
        max_records: usize,
    }

    // verus-boundary c190ace81434d339c83332504ba0f98bd8ab265a51b6e83e75ae402eb2805c6a Read rawzip metadata into zip_member, record_total, zip_header and ranges_disjoint and copy verified compressed input into a temporary directory.
    pub(super) fn unpack(args: &[String]) -> Result<String> {
        let [archive_flag, path, parent_flag, parent] = args else {
            return Err("expected unpack-zip-records --archive FILE --stage-parent DIR".into());
        };
        if archive_flag != "--archive" || parent_flag != "--stage-parent" {
            return Err("invalid unpack-zip-records options".into());
        }
        let limits: Limits = serde_json::from_reader(io::stdin().lock())?;
        use std::os::unix::fs::OpenOptionsExt;
        let flags = rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK;
        let source = OpenOptions::new()
            .read(true)
            .custom_flags(flags.bits() as i32)
            .open(path)?;
        let metadata = source.metadata()?;
        if !metadata.is_file() || metadata.len() > limits.max_archive_bytes {
            return Err("invalid ZIP source type or size".into());
        }
        let mut bytes = Vec::new();
        source
            .take(metadata.len().saturating_add(1))
            .read_to_end(&mut bytes)?;
        if bytes.len() as u64 != metadata.len() {
            return Err("ZIP source length changed".into());
        }
        let archive = ZipArchive::from_slice(&bytes)?;
        let dir = tempfile::Builder::new()
            .prefix("records-")
            .tempdir_in(parent)?;
        let mut entries = archive.entries();
        let mut total = 0u64;
        let mut count = 0usize;
        let mut names = Vec::new();
        let mut ranges = Vec::new();
        while let Some(entry) = entries.next_entry()? {
            let name = std::str::from_utf8(entry.file_path().as_bytes())?;
            admit_name(name)?;
            if name.contains('/') || name.contains('\\') || Path::new(name).file_name().is_none() {
                return Err("expected a flat ZIP record name".into());
            }
            let method = entry.compression_method().as_u16();
            let size = entry.uncompressed_size_hint();
            let kind = entry.external_attributes() >> 28;
            if !zip_member(
                kind,
                method,
                entry.flags().is_encrypted(),
                size,
                limits.max_record_bytes,
            ) {
                return Err("invalid ZIP record type, method or size".into());
            }
            total = record_total(total, size, limits.max_bytes, count, limits.max_records)
                .ok_or("ZIP records exceed capacity")?;
            let local = archive.get_entry(entry.wayfinder())?;
            let header = local.local_header();
            if !super::zip_header(
                header.file_path().as_bytes() == name.as_bytes(),
                header.compression_method() == entry.compression_method(),
                header.flags().is_encrypted(),
            ) {
                return Err("ZIP record differs from its local header".into());
            }
            let (_, end) = local.compressed_data_range();
            if end > archive.directory_offset() {
                return Err("ZIP member intersects its directory".into());
            }
            ranges.push((entry.local_header_offset(), end));
            let mut target = File::create_new(dir.path().join(name))?;
            let data = local.data();
            let reader: Box<dyn Read> = if method == 8 {
                Box::new(DeflateDecoder::new(data))
            } else {
                Box::new(data)
            };
            let copied = io::copy(
                &mut local.verifying_reader(reader).take(size.saturating_add(1)),
                &mut target,
            )?;
            if copied != size {
                return Err("ZIP record size differs".into());
            }
            names.push(name);
            count += 1;
        }
        if archive.entries_hint() != count as u64 {
            return Err("ZIP entry count differs".into());
        }
        ranges.sort_unstable();
        if !super::ranges_disjoint(&ranges) {
            return Err("overlapping ZIP records".into());
        }
        let receipt =
            serde_json::json!({"path":dir.path(),"names":names,"bytes":total}).to_string() + "\n";
        dir.keep();
        Ok(receipt)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 62a8d7dd5876e3a0a1d34eb666d15795c296f02384685f633e9b190f35100343 Forward the native ZIP decoder result to CLI dispatch.
pub(crate) fn dispatch(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::unpack(args)
}
