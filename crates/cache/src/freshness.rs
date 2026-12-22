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

use vstd::string::StringExecFns;

verus! {
#[derive(Clone, Copy)]
pub enum Source { File, Json, Registered, Skip }

pub fn unchanged_source(expected_hash: Option<&str>, expected_size: Option<u64>, hash: &str, size: u64)
    -> (ok: bool)
    ensures ok == ((expected_hash matches Some(h) && h@ == hash@) && expected_size == Some(size)),
{
    matches!(expected_hash, Some(h) if exec_same_text(h, hash)) && expected_size == Some(size)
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
/// The OS reports a node once. Missing entries do not affect either accumulator.
/// Read the timestamp only after charging the node. Recurse only for directories.
pub fn observe_artifact<M, T, R, C, D>(
    latest: T, nodes: usize, metadata: Result<(M, bool), (u32, String)>, missing: u32,
    read: R, later: C, descend: D,
) -> (out: Result<(T, usize), String>)
    where R: FnOnce(M) -> Result<T, String>, C: FnOnce(&T, &T) -> bool,
        D: FnOnce(T, usize) -> Result<(T, usize), String>,
    requires forall|m: M| read.requires((m,)),
        forall|a: &T, b: &T| later.requires((a, b)),
        forall|t: T, n: usize| descend.requires((t, n)),
    ensures match metadata {
        Err((kind, error)) => if kind == missing { out == Ok::<_, String>((latest, nodes)) }
            else { out == Err::<(T, usize), _>(error) },
        Ok((m, directory)) => if nodes == usize::MAX {
            out matches Err(e) && e@ == "E_CACHE_FRESHNESS: artifact count overflow"@
        } else {
            exists|time: Result<T, String>| #[trigger] read.ensures((m,), time)
                && match time {
                    Err(error) => out == Err::<(T, usize), _>(error),
                    Ok(current) => exists|newer: bool|
                        #[trigger] later.ensures((&current, &latest), newer)
                        && {
                            let high = if newer { current } else { latest };
                            let count = (nodes + 1) as usize;
                            if directory { descend.ensures((high, count), out) }
                            else { out == Ok::<_, String>((high, count)) }
                        },
                }
        },
    },
{
    let (entry, directory) = match metadata {
        Err((kind, error)) => return if kind == missing { Ok((latest, nodes)) } else { Err(error) },
        Ok(pair) => pair,
    };
    let count = match next_node(nodes) {
        Err(error) => return Err(error.to_string()),
        Ok(count) => count,
    };
    let current = read(entry)?;
    let newer = later(&current, &latest);
    let high = if newer { current } else { latest };
    if directory { descend(high, count) } else { Ok((high, count)) }
}

/// A JSON projection's digest describes the selected value. Refresh the file
/// only against its original raw bytes, even if that projection is unchanged.
pub enum Binding<K, V, M> { One(K, V), Registered(M), Skip }

pub fn bind_input<K, V, M>(kind: Source, path: Option<K>, observation: V,
    raw: V, files: Option<M>) -> (out: Result<Binding<K, V, M>, &'static str>)
    ensures match kind {
        Source::File => match path {
            Some(key) => out == Ok::<_, &str>(Binding::<K,V,M>::One(key, observation)),
            None => out == Err::<Binding<K,V,M>, _>("E_CACHE_FRESHNESS: input path"),
        },
        Source::Json => match path {
            Some(key) => out == Ok::<_, &str>(Binding::<K,V,M>::One(key, raw)),
            None => out == Err::<Binding<K,V,M>, _>("E_CACHE_FRESHNESS: JSON input path"),
        },
        Source::Registered => match files {
            Some(entries) => out == Ok::<_, &str>(Binding::<K,V,M>::Registered(entries)),
            None => out == Err::<Binding<K,V,M>, _>("E_CACHE_FRESHNESS: registered inputs missing"),
        },
        Source::Skip => out == Ok::<_, &str>(Binding::<K,V,M>::Skip),
    },
{
    match kind {
        Source::File => match path {
            Some(key) => Ok(Binding::One(key, observation)),
            None => Err("E_CACHE_FRESHNESS: input path"),
        },
        Source::Json => match path {
            Some(key) => Ok(Binding::One(key, raw)),
            None => Err("E_CACHE_FRESHNESS: JSON input path"),
        },
        Source::Registered => match files {
            Some(entries) => Ok(Binding::Registered(entries)),
            None => Err("E_CACHE_FRESHNESS: registered inputs missing"),
        },
        Source::Skip => Ok(Binding::Skip),
    }
}

pub fn verify_source<F>(name: &str, regular: bool, hash: Option<&str>, size: Option<u64>,
    identify: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(String, u64), String>,
    requires identify.requires(()),
    ensures if !regular {
        out matches Err(e) && e@ == "E_CACHE_FRESHNESS: input is not a regular file: "@ + name@
    } else {
        exists|value: Result<(String, u64), String>| #[trigger] identify.ensures((), value)
            && match value {
                Err(e) => out == Err::<(), _>(e),
                Ok((digest, length)) => if (hash matches Some(h) && h@ == digest@)
                    && size == Some(length) { out == Ok::<_, String>(()) }
                    else { out matches Err(e) && e@ ==
                        "E_CACHE_FRESHNESS: current input differs from original plan: "@ + name@ },
            }
    },
{
    if !regular {
        return Err("E_CACHE_FRESHNESS: input is not a regular file: ".to_string().concat(name));
    }
    let (digest, length) = identify()?;
    if !unchanged_source(hash, size, digest.as_str(), length) {
        return Err("E_CACHE_FRESHNESS: current input differs from original plan: ".to_string().concat(name));
    }
    Ok(())
}

/// Do not inspect any output until the complete set of original inputs passes.
pub fn prepare_sources<S, A, V, F>(sources: S, collected: Result<(), String>, empty: bool,
    verify: V, scan: F) -> (out: Result<A, String>)
    where V: FnOnce(&S) -> Result<(), String>, F: FnOnce(S) -> Result<A, String>,
    requires verify.requires((&sources,)), scan.requires((sources,)),
    ensures match collected {
        Err(e) => out == Err::<A, _>(e),
        Ok(()) => if empty {
            out matches Err(e) && e@ == "E_CACHE_FRESHNESS: source refresh needs declared file inputs"@
        } else {
            (exists|e: String| #[trigger] verify.ensures((&sources,), Err::<(), _>(e))
                && out == Err::<A, _>(e))
            || (verify.ensures((&sources,), Ok::<_, String>(())) && scan.ensures((sources,), out))
        },
    },
{
    collected?;
    if empty {
        return Err("E_CACHE_FRESHNESS: source refresh needs declared file inputs".to_string());
    }
    verify(&sources)?;
    scan(sources)
}

/// The native clock orders SystemTime and supplies checked arithmetic. The
/// first target is one nanosecond past the higher observation. Only a coarse
/// readback can request the additional one-second step.
pub fn refresh_target<T, A>(latest: T, now: T, clock_ahead: bool, add: A)
    -> (out: Result<T, &'static str>)
    where A: FnOnce(T, u64) -> Option<T>,
    requires forall|t: T| add.requires((t, 1u64)),
    ensures ({
        let base = if clock_ahead { now } else { latest };
        match out {
            Ok(t) => add.ensures((base, 1u64), Some(t)),
            Err(e) => e@ == "E_CACHE_FRESHNESS: timestamp overflow"@
                && add.ensures((base, 1u64), None::<T>),
        }
    }),
{
    match add(if clock_ahead { now } else { latest }, 1) {
        Some(t) => Ok(t),
        None => Err("E_CACHE_FRESHNESS: timestamp overflow"),
    }
}

pub fn write_refresh<T, A, W>(after: T, retry: bool, add: A, write: W)
    -> (out: Result<(), String>)
    where A: FnOnce(T, u64) -> Option<T>, W: FnOnce(T) -> Result<(), String>,
    requires add.requires((after, 1_000_000_000u64)), forall|t: T| write.requires((t,)),
    ensures if !retry { write.ensures((after,), out) }
        else {
            (add.ensures((after, 1_000_000_000u64), None::<T>)
                && (out matches Err(e) && e@ == "E_CACHE_FRESHNESS: timestamp overflow"@))
            || exists|t: T| #[trigger] add.ensures((after, 1_000_000_000u64), Some(t))
                && write.ensures((t,), out)
        },
{
    if !retry { return write(after); }
    match add(after, 1_000_000_000) {
        None => Err("E_CACHE_FRESHNESS: timestamp overflow".to_string()),
        Some(t) => write(t),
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
// verus-boundary 3b241dbb17e6a7d1cb365baa85dcb98e3080bc4b8bf746ed2d57e4c4dfa3797f Supply symlink metadata, SystemTime ordering and the streaming read_dir iterator to observe_artifact.
fn latest(path: &Path, state: (SystemTime, usize)) -> Result<(SystemTime, usize), String> {
    let metadata = fs::symlink_metadata(path)
        .map(|value| {
            let directory = value.is_dir();
            (value, directory)
        })
        .map_err(|e| (e.kind() as u32, e.to_string()));
    observe_artifact(
        state.0,
        state.1,
        metadata,
        std::io::ErrorKind::NotFound as u32,
        |entry| entry.modified().map_err(|e| e.to_string()),
        |current, previous| current > previous,
        |high, count| {
            fs::read_dir(path)
                .map_err(|e| e.to_string())?
                .try_fold((high, count), |state, entry| {
                    latest(&entry.map_err(|e| e.to_string())?.path(), state)
                })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2561b5f10a2ac2c3f8d67d421f34cd9c4ffbfcdbb53f00d6233afaff73db9d2c Project JSON and sorted file bindings, resolve native paths and supply metadata and file_identity to the ordered preparation passes.
pub(crate) fn prepare(
    root: &Path,
    cache: &super::Cache,
    entry: &Value,
    inputs: &Value,
) -> Result<Prepared, String> {
    use super::recovery::plan_recovery_caches;

    let (sources, collected) = plan_recovery_caches(
        BTreeMap::new(),
        &cache.source_inputs,
        &|mut sources: BTreeMap<String, Value>, _, input: &String| {
            let selected = &inputs[input];
            let declaration = &selected["declaration"];
            let observed = &selected["observation"];
            let binding = bind_input(
                source(
                    declaration["kind"].as_str(),
                    observed["presence"] == "present",
                ),
                declaration["path"].as_str(),
                observed,
                &selected["source_file"],
                observed["files"].as_object(),
            );
            match binding {
                Ok(Binding::One(path, value)) => {
                    sources.insert(path.to_owned(), value.clone());
                }
                Ok(Binding::Registered(files)) => {
                    sources.extend(files.iter().map(|(k, v)| (k.clone(), v.clone())));
                }
                Ok(Binding::Skip) => {}
                Err(error) => return (sources, Err(error.into())),
            }
            (sources, Ok(()))
        },
    );
    let empty = sources.is_empty();
    prepare_sources(
        sources,
        collected,
        empty,
        |sources| {
            let rows: Vec<_> = sources.iter().collect();
            plan_recovery_caches(
                (),
                &rows,
                &|(), _, &(name, original): &(&String, &Value)| {
                    let result = super::path(root, name).and_then(|path| {
                        let regular = fs::symlink_metadata(&path)
                            .map_err(|e| e.to_string())?
                            .is_file();
                        verify_source(
                            name,
                            regular,
                            original["sha256"].as_str(),
                            original["length"].as_u64(),
                            || file_identity(&path),
                        )
                    });
                    ((), result)
                },
            )
            .1
        },
        |sources| {
            let artifacts: Vec<_> = entry["artifacts"]
                .as_object()
                .ok_or("E_CACHE_FRESHNESS: artifacts missing")?
                .values()
                .collect();
            let ((latest, nodes), scanned) = plan_recovery_caches(
                (SystemTime::UNIX_EPOCH, 0usize),
                &artifacts,
                &|state, _, artifact: &&Value| {
                    let result = artifact["path"]
                        .as_str()
                        .ok_or_else(|| "E_CACHE_FRESHNESS: artifact path".to_string())
                        .and_then(|name| super::path(root, name))
                        .and_then(|path| latest(&path, state));
                    match result {
                        Ok(next) => (next, Ok(())),
                        Err(error) => (state, Err(error)),
                    }
                },
            );
            scanned?;
            Ok(Prepared {
                latest,
                nodes,
                sources,
            })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8fcae540629075aebfed7eafa68a8b1f13a0d5a3d25c3ba1b7c57b4918efc81f Supply SystemTime and file operations to refresh_timestamp and encode rows and terminal status from record_refresh and refresh_files.
pub(crate) fn apply(root: &Path, prepared: Prepared, report: &mut Value) -> Result<(), String> {
    let start = Instant::now();
    let now = SystemTime::now();
    let add = |time: SystemTime, nanos| time.checked_add(Duration::from_nanos(nanos));
    let after = refresh_target(prepared.latest, now, now > prepared.latest, add)?;
    let names: Vec<_> = prepared.sources.keys().collect();
    let update = |name: &str| {
        let path = super::path(root, name)?;
        let file = fs::File::open(path).map_err(|e| format!("E_CACHE_FRESHNESS: {name}: {e}"))?;
        let newer = || -> Result<bool, String> {
            Ok(file
                .metadata()
                .map_err(|e| e.to_string())?
                .modified()
                .map_err(|e| e.to_string())?
                > prepared.latest)
        };
        let write = |retry| {
            write_refresh(after, retry, add, |target| {
                file.set_modified(target).map_err(|e| {
                    if retry {
                        e.to_string()
                    } else {
                        format!("E_CACHE_FRESHNESS: {name}: {e}")
                    }
                })
            })
        };
        super::verified_planner::refresh_timestamp(newer()?, write, |_| newer())
    };
    let (updated, result) = super::recovery::refresh_files(
        std::mem::take(report),
        &names,
        |_, status, count| json!({"method":METHOD,"status":status,"source_files":count,"artifact_nodes":prepared.nodes,"sources":[]}),
        &|report, _, &name: &&String| {
            super::recovery::record_refresh(
                report,
                name,
                update(name),
                |mut report: Value, status, error| {
                    let mut row = json!({"path":name,"status":status});
                    if let Some(error) = error {
                        row["error"] = json!(error);
                    }
                    report["sources"].as_array_mut().unwrap().push(row);
                    report["apply_elapsed_micros"] = json!(start.elapsed().as_micros());
                    report
                },
            )
        },
        |mut report, status| {
            report["status"] = json!(status);
            report
        },
    );
    *report = updated;
    result
}
