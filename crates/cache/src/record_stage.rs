//! Snapshot a bounded collection of named records from multiple producers.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub fn batch_fits(live: usize, batch: usize, limit: usize) -> (fits: bool)
    ensures fits == (live + batch <= limit),
{
    live <= limit && batch <= limit - live
}

pub fn live_records(live: usize, before: Option<Option<u64>>, after: Option<Option<u64>>)
    -> (count: Option<usize>)
    ensures count == match (before, after) {
        (None, Some(Some(_))) => if live == usize::MAX { None } else { Some((live + 1) as usize) },
        (Some(Some(_)), Some(None)) => if live == 0 { None } else { Some((live - 1) as usize) },
        _ => Some(live),
    },
{
    match (before, after) {
        (None, Some(Some(_))) => live.checked_add(1),
        (Some(Some(_)), Some(None)) => live.checked_sub(1),
        _ => Some(live),
    }
}

pub enum RecordAction { Keep, Insert, Conflict }

pub fn record_action(conflicted: bool, present: bool, identical: bool) -> (step: RecordAction)
    ensures
        (step is Keep) == (conflicted || (present && identical)),
        (step is Insert) == (!conflicted && !present),
        (step is Conflict) == (!conflicted && present && !identical),
{
    if conflicted || (present && identical) { RecordAction::Keep }
    else if present { RecordAction::Conflict }
    else { RecordAction::Insert }
}

pub fn record_total(total:u64, size:u64, limit:u64, known:usize, count:usize) -> (next: Option<u64>)
    ensures
        next.is_some() == (known < count && total as int + size <= limit),
        next.is_some() ==> next.unwrap() as int == total as int + size,
{
    if known >= count || total > limit || size > limit-total {None} else {Some(total+size)}
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{RecordAction, record_action, record_total};
    use crate::archive::{admit_name, identity, open_member};
    use rustix::fs::{Mode, OFlags, open};
    use serde::Deserialize;
    use serde_json::json;
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        fs::{self, File},
        io::{self, Read, Seek, Write},
        path::Path,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        path: String,
        sha256: Option<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Stage {
        records: Vec<Record>,
        max_records: usize,
        max_record_bytes: u64,
        max_bytes: u64,
    }

    // verus-boundary 45d3dd87f36c1f2d70dc7549ee3354a568fab3f6b7ba720a6075a8b82051aff3 Copy a bounded record from its opened file while checking native metadata and optional digest.
    fn snapshot(
        root: &File,
        record: &Record,
        scratch: &Path,
        limit: u64,
    ) -> Result<(tempfile::NamedTempFile, u64)> {
        let source = open_member(root, &record.path)?;
        let before = source.metadata()?;
        if !before.is_file() || before.len() == 0 || before.len() > limit {
            return Err("invalid record type or size".into());
        }
        let mut candidate = tempfile::NamedTempFile::new_in(scratch)?;
        let mut digest = Sha256::new();
        let mut buf = [0u8; 32768];
        let mut reader = (&source).take(before.len());
        while reader.limit() > 0 {
            let count = reader.read(&mut buf)?;
            if count == 0 {
                return Err("incomplete record snapshot".into());
            }
            candidate.write_all(&buf[..count])?;
            if record.sha256.is_some() {
                digest.update(&buf[..count]);
            }
        }
        let after = source.metadata()?;
        if before.len() != after.len() || identity(&before) != identity(&after) {
            return Err("record changed during snapshot".into());
        }
        if record
            .sha256
            .as_ref()
            .is_some_and(|expected| *expected != hex::encode(digest.finalize()))
        {
            return Err("record content digest differs".into());
        }
        candidate.as_file().set_permissions(before.permissions())?;
        Ok((candidate, before.len()))
    }

    // verus-boundary aee5bf5874a6fc5157873a543ca29da9f87061dd5206c9e410c247825c83d7a5 Read both native file handles in lockstep for a byte comparison.
    fn equal_bytes(existing: &Path, candidate: &mut File, size: u64) -> Result<bool> {
        let mut previous = File::open(existing)?;
        if previous.metadata()?.len() != size {
            return Ok(false);
        }
        candidate.rewind()?;
        let mut left = [0u8; 16384];
        let mut right = [0u8; 16384];
        let mut remaining = size;
        while remaining > 0 {
            let n = remaining.min(left.len() as u64) as usize;
            previous.read_exact(&mut left[..n])?;
            candidate.read_exact(&mut right[..n])?;
            if left[..n] != right[..n] {
                return Ok(false);
            }
            remaining -= n as u64;
        }
        Ok(true)
    }

    // verus-boundary 2124f6e0678eb2c478252f045215707f49959009b3ec8e5c5258bda4b8f11c74 Apply record_action and record_total to the staged directory and native record index.
    fn merge_record(
        name: &str,
        mut candidate: tempfile::NamedTempFile,
        size: u64,
        target: &Path,
        names: &mut BTreeMap<String, Option<u64>>,
        total: &mut u64,
        max_records: usize,
        max_bytes: u64,
    ) -> Result<()> {
        let prior = names.get(name).copied();
        let identical = matches!(prior,Some(Some(len)) if len==size)
            && equal_bytes(target, candidate.as_file_mut(), size)?;
        match record_action(prior == Some(None), prior.is_some(), identical) {
            RecordAction::Keep => (),
            RecordAction::Conflict => {
                *total -= prior.flatten().ok_or("missing conflicting record")?;
                fs::remove_file(target)?;
                names.insert(name.to_owned(), None);
            }
            RecordAction::Insert => {
                *total = record_total(*total, size, max_bytes, names.len(), max_records)
                    .ok_or("record stage exceeds capacity")?;
                candidate.persist_noclobber(target)?;
                names.insert(name.to_owned(), Some(size));
            }
        }
        Ok(())
    }

    // verus-boundary 1eaa849db5ab4063213b7d9dfa2e57b52a6e4a96c4b434ad9d6d7dc6cceb2936 Decode the record list and open the private staging directory for snapshot and merge_record.
    pub(super) fn stage(args: &[String]) -> Result<String> {
        let [host, root, parent_flag, parent] = args else {
            return Err("expected stage-records --host-root DIR --stage-parent DIR".into());
        };
        if host != "--host-root" || parent_flag != "--stage-parent" {
            return Err("invalid stage-records options".into());
        }
        let spec: Stage = serde_json::from_reader(io::stdin().lock())?;
        let empty = || json!({"path":null,"records":0,"bytes":0}).to_string() + "\n";
        if spec.records.is_empty() {
            return Ok(empty());
        }
        let root = File::from(open(
            root.as_str(),
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?);
        let dir = tempfile::Builder::new()
            .prefix("upload-")
            .tempdir_in(parent)?;
        // A conflicting name stays in the map and continues to count towards capacity.
        let mut names: BTreeMap<String, Option<u64>> = BTreeMap::new();
        let mut total = 0;
        for record in spec.records {
            admit_name(&record.path)?;
            let name = record
                .path
                .rsplit('/')
                .next()
                .ok_or("missing record name")?;
            let target = dir.path().join(name);
            let (candidate, size) = snapshot(&root, &record, dir.path(), spec.max_record_bytes)?;
            merge_record(
                name,
                candidate,
                size,
                &target,
                &mut names,
                &mut total,
                spec.max_records,
                spec.max_bytes,
            )?;
        }
        if total == 0 {
            return Ok(empty());
        }
        let kept = names.values().filter(|x| x.is_some()).count();
        let receipt = json!({"path":dir.path(),"records":kept,"bytes":total}).to_string() + "\n";
        let _ = dir.keep();
        Ok(receipt)
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Batches {
        batches: Vec<Vec<Record>>,
        max_records: usize,
        max_record_bytes: u64,
        max_bytes: u64,
    }

    // verus-boundary 8932b8d78d5bed20d6ad78ec7bcdfc955f011eff53edd582a9b10929d724e07f Supply staged batch sizes to batch_fits and live_records while encoding native batch diagnostics.
    pub(super) fn combine(args: &[String]) -> Result<String> {
        let [host, root, parent_flag, parent] = args else {
            return Err(
                "expected combine-record-batches --host-root DIR --stage-parent DIR".into(),
            );
        };
        if host != "--host-root" || parent_flag != "--stage-parent" {
            return Err("invalid combine-record-batches options".into());
        }
        let spec: Batches = serde_json::from_reader(io::stdin().lock())?;
        let root = File::from(open(
            root.as_str(),
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?);
        let dir = tempfile::Builder::new()
            .prefix("records-")
            .tempdir_in(parent)?;
        let mut names = BTreeMap::new();
        let mut order = Vec::new();
        let mut rejected = Vec::new();
        let mut total = 0u64;
        let mut live = 0usize;
        for (index, batch) in spec.batches.into_iter().enumerate() {
            // New batch totals are checked before deduplication against earlier batches.
            let pending = (|| -> Result<Vec<_>> {
                if !super::batch_fits(live, batch.len(), spec.max_records) {
                    return Err("batch exceeds remaining record count".into());
                }
                let mut seen = std::collections::BTreeSet::new();
                let mut files = Vec::new();
                let mut bytes_left = spec.max_bytes - total;
                for record in batch {
                    admit_name(&record.path)?;
                    let name = record
                        .path
                        .rsplit('/')
                        .next()
                        .ok_or("missing record name")?
                        .to_owned();
                    if !seen.insert(name.clone()) {
                        return Err("duplicate record in one batch".into());
                    }
                    let (file, size) = snapshot(
                        &root,
                        &record,
                        dir.path(),
                        spec.max_record_bytes.min(bytes_left),
                    )?;
                    bytes_left -= size;
                    files.push((name, file, size));
                }
                Ok(files)
            })();
            let pending = match pending {
                Ok(files) => files,
                Err(err) => {
                    rejected.push(json!({"batch":index,"error":err.to_string()}));
                    continue;
                }
            };
            for (name, file, size) in pending {
                let before = names.get(&name).copied();
                if before.is_none() {
                    order.push(name.clone());
                }
                let target = dir.path().join(&name);
                // The batch preflight admitted its entire count and size. Tombstones do
                // not consume the next batch's live-record quota.
                merge_record(
                    &name,
                    file,
                    size,
                    &target,
                    &mut names,
                    &mut total,
                    usize::MAX,
                    spec.max_bytes,
                )?;
                live = super::live_records(live, before, names.get(&name).copied())
                    .ok_or("invalid live record count")?;
            }
        }
        let first_seen = order
            .into_iter()
            .map(|name| {
                let kept = names[&name].is_some();
                json!({"name":name,"kept":kept})
            })
            .collect::<Vec<_>>();
        let receipt=json!({"path":dir.path(),"records":live,"bytes":total,"conflicts":names.len()-live,"first_seen":first_seen,"rejected":rejected}).to_string()+"\n";
        let _ = dir.keep();
        Ok(receipt)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6aa1b2a1d4e29ba74c0dc9bb79272c53af1b6ee14068793b4e9e85fd0887af2 Forward the native staging result to the CLI.
pub(crate) fn dispatch(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::stage(args)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa0c6ea59a344daa93de5f1dbe59f5b07a79ce97feffb1978f9565aac88c06bd Forward the native merge result to the CLI.
pub(crate) fn combine(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::combine(args)
}
