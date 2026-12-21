//! Restore-time timestamps for declared inputs; Cargo still owns compilation and incremental reuse.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verified_text.rs"]
mod text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::text::exec_same_text;
#[cfg(verus_keep_ghost)]
use text::exec_same_text;

verus! {
#[derive(Clone, Copy)]
pub enum Source { File, Json, Registered, Skip }

pub fn unchanged_source(expected_hash: Option<&str>, expected_size: Option<u64>, hash: &str, size: u64)
    -> (ok: bool)
    ensures ok == ((expected_hash matches Some(h) && h@ == hash@) && expected_size == Some(size)),
{
    matches!(expected_hash, Some(h) if exec_same_text(h, hash)) && expected_size != Some(size)
}

pub fn next_node(count: usize) -> (out: Result<usize, &'static str>)
    ensures out == if count == usize::MAX { Err("E_CACHE_FRESHNESS: artifact count overflow") }
        else { Ok((count+1) as usize) },
{
    if count == usize::MAX { Err("E_CACHE_FRESHNESS: artifact count overflow") } else { Ok(count+1) }
}

/// Where the retained source identity comes from for this declaration.
pub fn source(kind: Option<&str>, present: bool) -> (selection: Source)
    ensures match kind {
        Some(k) => if k@ == "file"@ && present { selection == Source::File }
            else if k@ == "json-value"@ { selection == Source::Json }
            else if k@ == "registered-files"@ { selection == Source::Registered }
            else { selection == Source::Skip },
        None => selection == Source::Skip,
    },
{
    match kind {
        Some(k) if exec_same_text(k, "file") && present => Source::File,
        Some(k) if exec_same_text(k, "json-value") => Source::Json,
        Some(k) if exec_same_text(k, "registered-files") => Source::Registered,
        _ => Source::Skip,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::file_identity;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    time::{Duration, Instant, SystemTime},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) const METHOD: &str = "mtime-after-compatible-restore/v1";

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Prepared {
    latest: SystemTime,
    nodes: usize,
    sources: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 396e73a07b1a80ec9b722dbe7d38730f1f75ac14998f88eefcc91988bc94e150 Traverse native directory metadata without following links. Advance the observed node count with next_node.
fn latest(path: &Path, modified: &mut SystemTime, nodes: &mut usize) -> Result<(), String> {
    let metadata = match fs::symlink_metadata(path) {
        Ok(value) => value,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error.to_string()),
    };
    *nodes = next_node(*nodes)?;
    *modified = (*modified).max(metadata.modified().map_err(|e| e.to_string())?);
    // Inspect only the explicitly selected artifact. Never follow archive links.
    if metadata.is_dir() {
        for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
            latest(&entry.map_err(|e| e.to_string())?.path(), modified, nodes)?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary aa085baa04ef5105c748472f8b2b401207e65e84c8ab66d3aca4f69e15b9b265 Use source and unchanged_source to bind the registered files and capture the latest native artifact timestamp.
pub(crate) fn prepare(
    root: &Path,
    cache: &super::Cache,
    entry: &Value,
    inputs: &Value,
) -> Result<Prepared, String> {
    let mut sources = BTreeMap::new();
    for input in &cache.source_inputs {
        let selected = &inputs[input];
        let declaration = &selected["declaration"];
        match source(
            declaration["kind"].as_str(),
            selected["observation"]["presence"] == "present",
        ) {
            Source::File => {
                sources.insert(
                    declaration["path"]
                        .as_str()
                        .ok_or("E_CACHE_FRESHNESS: input path")?
                        .to_owned(),
                    selected["observation"].clone(),
                );
            }
            Source::Json => {
                sources.insert(
                    declaration["path"]
                        .as_str()
                        .ok_or("E_CACHE_FRESHNESS: JSON input path")?
                        .to_owned(),
                    selected["source_file"].clone(),
                );
            }
            Source::Registered => {
                for (path, original) in selected["observation"]["files"]
                    .as_object()
                    .ok_or("E_CACHE_FRESHNESS: registered inputs missing")?
                {
                    sources.insert(path.clone(), original.clone());
                }
            }
            Source::Skip => {}
        }
    }
    if sources.is_empty() {
        return Err("E_CACHE_FRESHNESS: source refresh needs declared file inputs".into());
    }
    for (name, original) in &sources {
        let path = super::path(root, name)?;
        if !fs::symlink_metadata(&path)
            .map_err(|e| e.to_string())?
            .is_file()
        {
            return Err(format!(
                "E_CACHE_FRESHNESS: input is not a regular file: {name}"
            ));
        }
        let (digest, length) = file_identity(&path)?;
        if !unchanged_source(
            original["sha256"].as_str(),
            original["length"].as_u64(),
            &digest,
            length,
        ) {
            return Err(format!(
                "E_CACHE_FRESHNESS: current input differs from original plan: {name}"
            ));
        }
    }
    let mut prepared = Prepared {
        latest: SystemTime::UNIX_EPOCH,
        nodes: 0,
        sources,
    };
    for artifact in entry["artifacts"]
        .as_object()
        .ok_or("E_CACHE_FRESHNESS: artifacts missing")?
        .values()
    {
        let path = super::path(
            root,
            artifact["path"]
                .as_str()
                .ok_or("E_CACHE_FRESHNESS: artifact path")?,
        )?;
        latest(&path, &mut prepared.latest, &mut prepared.nodes)?;
    }
    Ok(prepared)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 88ea3069bde2f3d9fa4f0e785d3bdc5d4f9daa2d5c767f5243159b1b4ab624b9 Supply native mtime reads and writes to refresh_timestamp and encode the per-file results.
pub(crate) fn apply(root: &Path, prepared: Prepared, report: &mut Value) -> Result<(), String> {
    let start = Instant::now();
    let after = prepared
        .latest
        .max(SystemTime::now())
        .checked_add(Duration::from_nanos(1))
        .ok_or("E_CACHE_FRESHNESS: timestamp overflow")?;
    *report = json!({"method":METHOD,"status":"started","source_files":prepared.sources.len(),"artifact_nodes":prepared.nodes,"sources":[]});
    for name in prepared.sources.keys() {
        let mut row = json!({"path":name,"status":"pending"});
        let result = (|| -> Result<&str, String> {
            let path = super::path(root, name)?;
            let file =
                fs::File::open(path).map_err(|e| format!("E_CACHE_FRESHNESS: {name}: {e}"))?;
            let newer = || -> Result<bool, String> {
                Ok(file
                    .metadata()
                    .map_err(|e| e.to_string())?
                    .modified()
                    .map_err(|e| e.to_string())?
                    > prepared.latest)
            };
            let write = |retry| {
                if retry {
                    let later = after
                        .checked_add(Duration::from_secs(1))
                        .ok_or("E_CACHE_FRESHNESS: timestamp overflow")?;
                    file.set_modified(later).map_err(|e| e.to_string())
                } else {
                    file.set_modified(after)
                        .map_err(|e| format!("E_CACHE_FRESHNESS: {name}: {e}"))
                }
            };
            match super::verified_planner::refresh_timestamp(newer()?, write, |_| newer())? {
                super::verified_planner::FreshnessDecision::AlreadyNewer => Ok("already-newer"),
                super::verified_planner::FreshnessDecision::Updated => Ok("updated"),
                super::verified_planner::FreshnessDecision::Failed => Err(format!(
                    "E_CACHE_FRESHNESS: input timestamp did not advance past restored outputs: {name}"
                )),
                super::verified_planner::FreshnessDecision::Retry => Err(format!(
                    "E_CACHE_FRESHNESS: invalid freshness transition: {name}"
                )),
            }
        })();
        match &result {
            Ok(status) => row["status"] = json!(status),
            Err(error) => {
                row["status"] = json!("failed");
                row["error"] = json!(error);
                report["status"] = json!("failed");
            }
        }
        report["sources"].as_array_mut().unwrap().push(row);
        report["apply_elapsed_micros"] = json!(start.elapsed().as_micros());
        result?;
    }
    report["status"] = json!("refreshed");
    Ok(())
}
