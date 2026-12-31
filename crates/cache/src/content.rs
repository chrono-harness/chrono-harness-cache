//! Producer-bound inventories for explicitly opted-in primary-checkout caches.
//! Inventories describe output bytes; they contain no cached execution verdicts.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    plan_recovery_caches,
    plan_source::{collect_plan_inputs, input_result},
    producer_can_seal, recovery_plan_prefix,
};
#[cfg(not(verus_keep_ghost))]
use crate::collect_plan_inputs;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::{plan_recovery_caches, producer_can_seal};
use vstd::string::StringExecFns;

verus! {

pub const METHOD: &str = "producer-manifest/v1";

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub struct Manifest<'a, V, K> {
    schema: &'static str,
    cache: &'a str,
    producer: &'a V,
    key: K,
    artifact_id: &'a str,
    artifact: &'a V,
    files: &'a V,
}

fn content_manifest<'a, V, K>(cache: &'a str, producer: &'a V, key: K,
    artifact_id: &'a str, artifact: &'a V, files: &'a V) -> (out: Manifest<'a, V, K>)
    ensures out.schema@ == "producer-manifest/v1"@ && out.cache == cache
        && out.producer == producer && out.key == key && out.artifact_id == artifact_id
        && out.artifact == artifact && out.files == files,
{
    Manifest { schema: METHOD, cache, producer, key, artifact_id, artifact, files }
}

pub fn content_name(text: Option<&str>, link: bool) -> (out: Result<&str, String>)
    ensures match text {
        Some(s) => out == Ok::<&str, String>(s),
        None => out matches Err(e) && e@ == if link { "non-UTF8 cache symlink"@ }
            else { "non-UTF8 cache content path"@ },
    },
{
    match text {
        Some(s) => Ok(s),
        None => Err(if link { "non-UTF8 cache symlink".to_string() }
            else { "non-UTF8 cache content path".to_string() }),
    }
}

fn seal_outcome<'a, F: FnOnce() -> String>(
    save_on_failure: bool, outcome: Option<&'a str>, reject: F,
) -> (out: Result<&'a str, String>)
    requires reject.requires(()),
    ensures match outcome {
        Some(value) if value@ == "success"@ || (save_on_failure && value@ == "failure"@) =>
            out == Ok::<&str, String>(value),
        _ => out matches Err(e) && reject.ensures((), e),
    },
{
    if producer_can_seal(save_on_failure, outcome) { Ok(outcome.unwrap()) }
    else { Err(reject()) }
}
pub fn seal_step(method: bool, requested: Option<&str>, id: &str, saved: Option<bool>, bootstrap: bool)
    -> (step: Option<&'static str>)
    ensures step == if !method || (requested matches Some(name) && name@ != id@) || saved == Some(false) {
        None
    } else if bootstrap { Some("--bootstrap") } else { Some("--work") },
{
    if !method || matches!(requested, Some(name) if name != id) || saved == Some(false) { None }
    else if bootstrap { Some("--bootstrap") } else { Some("--work") }
}

/// Check both input groups only for a cache selected for sealing. Earlier
/// observations are shared with later selected caches in the same invocation.
fn check_seal_inputs<S, K, R, A>(state: S, step: Option<&str>, compatibility: &[String], source: &[String],
    known: &K, read: &R, add: &A) -> (out: (S, Result<(), String>))
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<()>, String>,
        A: Fn(S, &String, ()) -> S,
    requires forall|s: &S, id: &String| known.requires((s, id)),
        forall|id: &String| read.requires((id,)),
        forall|s: S, id: &String| add.requires((s, id, ())),
    ensures if step.is_none() { out == (state, Ok::<(), String>(())) }
        else { exists|first: (S, Result<(), String>)|
            #[trigger] input_result(state, compatibility, known, read, add, first)
            && if first.1.is_err() { out == first }
               else { input_result(first.0, source, known, read, add, out) }
        },
{
    if step.is_none() { return (state, Ok(())); }
    collect_plan_inputs(state, compatibility, source, known, read, add)
}

/// A failed revalidation stops the whole invocation before publication starts.
pub(crate) fn seal_after_revalidation<S, R, T, C, P>(
    initial: S, rows: &[R], check: &C, publish: P,
) -> (out: Result<T, String>)
    where C: Fn(S, usize, &R) -> (S, Result<(), String>),
        P: FnOnce(&[R]) -> Result<T, String>,
    requires forall|state: S, index: usize, row: &R| check.requires((state, index, row)),
        (exists|states: Seq<S>|
            #[trigger] recovery_plan_prefix(rows@, states, initial, check)
            && states.len() == rows@.len() + 1) ==> publish.requires((rows,)),
    ensures exists|states: Seq<S>|
        #[trigger] recovery_plan_prefix(rows@, states, initial, check)
        && if states.len() == rows@.len() + 1 {
            publish.ensures((rows,), out)
        } else {
            exists|state: S, error: String|
                #[trigger] check.ensures(
                    (states.last(), (states.len() - 1) as usize, &rows@[states.len() - 1]),
                    (state, Err::<(), String>(error)),
                )
                && out == Err::<T, String>(error)
        },
{
    plan_recovery_caches(initial, rows, check).1?;
    assert(exists|states: Seq<S>|
        #[trigger] recovery_plan_prefix(rows@, states, initial, check)
        && states.len() == rows@.len() + 1);
    publish(rows)
}

pub(crate) fn check_seal_input<F: FnOnce() -> String>(expected: &str,
    actual: Result<String, String>, mismatch: F) -> (out: Result<(), String>)
    requires mismatch.requires(()),
    ensures match actual {
        Err(e) => out == Err::<(), String>(e),
        Ok(a) => if a@ == expected@ { out == Ok::<(), String>(()) }
            else { out matches Err(e) && mismatch.ensures((), e) },
    },
{
    if actual?.as_str() == expected { Ok(()) } else { Err(mismatch()) }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "lowercase"))]
pub enum InventoryRow<H, L> {
    File { sha256: H, bytes: u64, executable: u32 },
    Symlink { target: L },
    Directory,
}

pub enum InventoryError<E, P> {
    Observation(E),
    RootType,
    Unsupported(P),
}

pub open spec fn entry_kind(file: bool, symlink: bool, directory: bool) -> ContentEntry {
    if file { ContentEntry::File }
    else if symlink { ContentEntry::Symlink }
    else if directory { ContentEntry::Directory }
    else { ContentEntry::Unsupported }
}

#[verifier::prophetic]
pub open spec fn inventory_row_result<P, H, L, E, F, S>(
    path: &P, kind: ContentEntry, file: F, link: S, out: Result<InventoryRow<H,L>, InventoryError<E,&P>>,
) -> bool
    where F: FnOnce() -> Result<(H, u64, u32), E>, S: FnOnce() -> Result<L, E>,
{
    match kind {
        ContentEntry::Directory => out == Ok::<InventoryRow<H,L>,InventoryError<E,&P>>(
            InventoryRow::Directory),
        ContentEntry::Unsupported => out == Err::<InventoryRow<H,L>,InventoryError<E,&P>>(
            InventoryError::Unsupported(path)),
        ContentEntry::File => exists|observed: Result<(H,u64,u32),E>|
            #[trigger] file.ensures((), observed) && match observed {
                Ok((sha256,bytes,mode)) => out == Ok::<InventoryRow<H,L>,InventoryError<E,&P>>(
                    InventoryRow::File { sha256, bytes, executable: mode & 0o111 }),
                Err(error) => out == Err::<InventoryRow<H,L>,InventoryError<E,&P>>(
                    InventoryError::Observation(error)),
            },
        ContentEntry::Symlink => exists|observed: Result<L,E>|
            #[trigger] link.ensures((), observed) && match observed {
                Ok(target) => out == Ok::<InventoryRow<H,L>,InventoryError<E,&P>>(
                    InventoryRow::Symlink { target }),
                Err(error) => out == Err::<InventoryRow<H,L>,InventoryError<E,&P>>(
                    InventoryError::Observation(error)),
            },
    }
}

pub fn inventory_row<P, H, L, E, F, S>(
    path: &P, file_type: (bool, bool, bool), file: F, link: S,
) -> (out: Result<InventoryRow<H,L>, InventoryError<E,&P>>)
    where F: FnOnce() -> Result<(H, u64, u32), E>, S: FnOnce() -> Result<L, E>,
    requires
        entry_kind(file_type.0, file_type.1, file_type.2) == ContentEntry::File ==> file.requires(()),
        entry_kind(file_type.0, file_type.1, file_type.2) == ContentEntry::Symlink ==> link.requires(()),
    ensures inventory_row_result(path, entry_kind(file_type.0, file_type.1, file_type.2), file, link, out),
{
    match content_entry(file_type.0, file_type.1, file_type.2) {
        ContentEntry::File => {
            let observed = file();
            assert(file.ensures((), observed));
            match observed {
                Ok((sha256, bytes, mode)) => Ok(InventoryRow::File { sha256, bytes, executable: mode & 0o111 }),
                Err(error) => Err(InventoryError::Observation(error)),
            }
        },
        ContentEntry::Symlink => {
            let observed = link();
            assert(link.ensures((), observed));
            match observed {
                Ok(target) => Ok(InventoryRow::Symlink { target }),
                Err(error) => Err(InventoryError::Observation(error)),
            }
        },
        ContentEntry::Directory => Ok(InventoryRow::Directory),
        ContentEntry::Unsupported => Err(InventoryError::Unsupported(path)),
    }
}

#[cfg(verus_keep_ghost)]
pub ghost struct InventorySnapshot<P, D, K, H, L> {
    pub pending: Option<(bool, P)>,
    pub directories: Seq<(bool,D)>,
    pub rows: Seq<(K,InventoryRow<H,L>)>,
}

#[verifier::prophetic]
pub open spec fn inventory_step<P,D,K,H,L,E,O,W,N>(
    before: InventorySnapshot<P,D,K,H,L>, after: Result<InventorySnapshot<P,D,K,H,L>,E>,
    observe: O, open: W, next: N,
) -> bool
    where O: Fn(&P) -> Result<(K,InventoryRow<H,L>),E>, W: Fn(&P) -> Result<D,E>,
        N: Fn(D) -> (D,Result<Option<(P,bool)>,E>),
{
    match before.pending {
        Some((at_root,path)) => exists|observed: Result<(K,InventoryRow<H,L>),E>|
            #[trigger] observe.ensures((&path,), observed) && match observed {
                Err(error) => after == Err::<InventorySnapshot<P,D,K,H,L>,E>(error),
                Ok(row) => {
                    let rows = before.rows.push(row);
                    if matches!(row.1, InventoryRow::Directory) {
                        exists|opened: Result<D,E>| #[trigger] open.ensures((&path,), opened)
                            && match opened {
                                Err(error) => after == Err::<InventorySnapshot<P,D,K,H,L>,E>(error),
                                Ok(directory) => after == Ok::<InventorySnapshot<P,D,K,H,L>,E>(
                                    InventorySnapshot { pending: None, rows,
                                        directories: before.directories.push((at_root,directory)) },
                                ),
                            }
                    } else {
                        after == Ok::<InventorySnapshot<P,D,K,H,L>,E>(
                            InventorySnapshot { pending: None, rows, directories: before.directories },
                        )
                    }
                },
            },
        None => before.directories.len() > 0 && {
            let (at_root, current) = before.directories.last();
            let remaining = before.directories.drop_last();
            exists|advanced: (D,Result<Option<(P,bool)>,E>)|
                #[trigger] next.ensures((current,),advanced) && match advanced.1 {
                    Err(error) => after == Err::<InventorySnapshot<P,D,K,H,L>,E>(error),
                    Ok(child) => after == Ok::<InventorySnapshot<P,D,K,H,L>,E>(
                        InventorySnapshot {
                            pending: match child {
                                Some((path,marker)) if !(at_root && marker) => Some((false,path)),
                                _ => None,
                            },
                            directories: if child.is_some() {
                                remaining.push((at_root,advanced.0))
                            } else { remaining },
                            rows: before.rows,
                        },
                    ),
                }
        },
    }
}

#[verifier::prophetic]
pub open spec fn inventory_trace<P,D,K,H,L,E,O,W,N>(
    root: P, states: Seq<InventorySnapshot<P,D,K,H,L>>, observe: O, open: W, next: N,
) -> bool
    where O: Fn(&P) -> Result<(K,InventoryRow<H,L>),E>, W: Fn(&P) -> Result<D,E>,
        N: Fn(D) -> (D,Result<Option<(P,bool)>,E>),
{
    states.len() > 0 && states[0] == (InventorySnapshot::<P,D,K,H,L> {
        pending: Some((true,root)), directories: Seq::empty(), rows: Seq::empty(),
    }) && forall|i: int| 0 <= i < states.len() - 1 ==>
        #[trigger] inventory_step(states[i], Ok::<InventorySnapshot<P,D,K,H,L>,E>(states[i+1]), observe, open, next)
}

#[verifier::prophetic]
pub open spec fn complete_inventory<P,D,K,H,L,E,O,W,N>(
    root: P, physical: Result<bool,E>, observe: O, open: W, next: N,
    out: Result<Vec<(K,InventoryRow<H,L>)>,InventoryError<E,P>>,
) -> bool
    where O: Fn(&P) -> Result<(K,InventoryRow<H,L>),E>, W: Fn(&P) -> Result<D,E>,
        N: Fn(D) -> (D,Result<Option<(P,bool)>,E>),
{
    match physical {
        Err(error) => out == Err::<Vec<(K,InventoryRow<H,L>)>,InventoryError<E,P>>(
            InventoryError::Observation(error)),
        Ok(false) => out == Err::<Vec<(K,InventoryRow<H,L>)>,InventoryError<E,P>>(
            InventoryError::RootType),
        Ok(true) => exists|states: Seq<InventorySnapshot<P,D,K,H,L>>|
            #[trigger] inventory_trace(root,states,observe,open,next) && match out {
                Ok(rows) => states.last().pending.is_none() && states.last().directories.len() == 0
                    && rows@ == states.last().rows,
                Err(InventoryError::Observation(error)) => inventory_step(
                    states.last(), Err::<InventorySnapshot<P,D,K,H,L>,E>(error), observe,open,next,
                ),
                _ => false,
            },
    }
}

/// Depth-first inventory in the directory stream's observation order.
/// The external iterator supplies completion. No later child is read after an error.
#[verifier::exec_allows_no_decreases_clause]
pub fn walk_inventory<P,D,K,H,L,E,O,W,N>(
    root: P, physical: Result<bool,E>, observe: O, open: W, next: N,
) -> (out: Result<Vec<(K,InventoryRow<H,L>)>,InventoryError<E,P>>)
    where O: Fn(&P) -> Result<(K,InventoryRow<H,L>),E>, W: Fn(&P) -> Result<D,E>,
        N: Fn(D) -> (D,Result<Option<(P,bool)>,E>),
    requires forall|path: &P| observe.requires((path,)),
        forall|path: &P| open.requires((path,)),
        forall|directory: D| next.requires((directory,)),
    ensures complete_inventory(root,physical,observe,open,next,out),
{
    match physical {
        Err(error) => return Err(InventoryError::Observation(error)),
        Ok(false) => return Err(InventoryError::RootType),
        Ok(true) => {},
    }
    let ghost original_root = root;
    let mut pending = Some((true, root));
    let mut directories: Vec<(bool,D)> = Vec::new();
    let mut rows: Vec<(K,InventoryRow<H,L>)> = Vec::new();
    let ghost mut states = seq![InventorySnapshot { pending, directories: directories@, rows: rows@ }];
    while pending.is_some() || directories.len() != 0
        invariant inventory_trace(original_root,states,observe,open,next),
            states.last() == (InventorySnapshot { pending, directories: directories@, rows: rows@ }),
            physical == Ok::<bool,E>(true), root == original_root,
            forall|path: &P| observe.requires((path,)),
            forall|path: &P| open.requires((path,)),
            forall|directory: D| next.requires((directory,)),
    {
        let ghost before = states.last();
        match pending {
            Some((at_root,path)) => {
                let observed = observe(&path);
                let ghost actual = observed;
                let row = match observed {
                    Ok(row) => row,
                    Err(error) => {
                        assert(inventory_step(before, Err::<InventorySnapshot<P,D,K,H,L>,E>(error), observe,open,next));
                        return Err(InventoryError::Observation(error));
                    },
                };
                assert(observe.ensures((&path,),actual));
                let directory = matches!(row.1, InventoryRow::Directory);
                rows.push(row);
                if directory {
                    let opened = open(&path);
                    assert(open.ensures((&path,),opened));
                    match opened {
                        Ok(contents) => directories.push((at_root,contents)),
                        Err(error) => {
                            assert(inventory_step(before, Err::<InventorySnapshot<P,D,K,H,L>,E>(error), observe,open,next));
                            return Err(InventoryError::Observation(error));
                        },
                    }
                }
                pending = None;
            },
            None => {
                let (at_root, directory) = directories.pop().unwrap();
                assert(before.directories.last() == (at_root, directory));
                assert(before.directories.len() > 0);
                let (advanced, child) = next(directory);
                assert(next.ensures((directory,),(advanced,child)));
                pending = match child {
                    Err(error) => {
                        assert(inventory_step(before, Err::<InventorySnapshot<P,D,K,H,L>,E>(error), observe,open,next));
                        return Err(InventoryError::Observation(error));
                    },
                    Ok(None) => None,
                    Ok(Some((path,marker))) => {
                        directories.push((at_root,advanced));
                        if include_content_child(at_root,marker) { Some((false,path)) } else { None }
                    },
                };
            },
        }
        let ghost after = InventorySnapshot { pending, directories: directories@, rows: rows@ };
        assert(inventory_step(before,Ok::<InventorySnapshot<P,D,K,H,L>,E>(after),observe,open,next));
        proof {
            let extended = states.push(after);
            assert forall|i: int| 0 <= i < extended.len() - 1 implies
                #[trigger] inventory_step(extended[i], Ok::<InventorySnapshot<P,D,K,H,L>,E>(extended[i+1]), observe,open,next)
            by {
                if i < states.len() - 1 {
                    assert(inventory_step(states[i], Ok::<InventorySnapshot<P,D,K,H,L>,E>(states[i+1]), observe,open,next));
                } else {
                    assert(extended[i] == before);
                }
            }
            states = extended;
        }
    }
    Ok(rows)
}

pub enum ContentEntry { File, Symlink, Directory, Unsupported }

pub fn content_entry(file: bool, symlink: bool, directory: bool) -> (entry: ContentEntry)
    ensures entry == entry_kind(file, symlink, directory),
{
    if file { ContentEntry::File }
    else if symlink { ContentEntry::Symlink }
    else if directory { ContentEntry::Directory }
    else { ContentEntry::Unsupported }
}

/// Only the root's producer marker is excluded from its own inventory.
pub fn include_content_child(at_root: bool, is_marker: bool) -> (include: bool)
    ensures include == !(at_root && is_marker),
{
    !(at_root && is_marker)
}

/// Check the registration before rebuilding. Missing or inconsistent consumers
/// must not trigger any custody operation, even for otherwise valid plans.
pub fn revalidate_plan<C, L, M, V>(registered: bool, load: L, consumer: Option<&str>,
    matches_plan: M, validate: V) -> (out: Result<C, String>)
    where L: FnOnce() -> Result<C, String>, M: FnOnce(&C, &str) -> Result<bool, String>,
        V: FnOnce(bool) -> Result<(), String>,
    requires load.requires(()), forall|c: &C, name: &str| matches_plan.requires((c, name)),
        validate.requires((false,)),
    ensures if !registered {
        out matches Err(e) && e@ == "E_CACHE_CONTENT: expected host registration"@
    } else {
        exists|loaded: Result<C, String>| #[trigger] load.ensures((), loaded) &&
        match loaded {
            Err(e) => out == Err::<C, String>(e),
            Ok(c) => match consumer {
                None => out matches Err(e) && e@ == "E_CACHE_CONTENT: consumer missing"@,
                Some(name) => exists|matched: Result<bool, String>|
                    #[trigger] matches_plan.ensures((&c, name), matched) && match matched {
                        Err(e) => out == Err::<C, String>(e),
                        Ok(false) => out matches Err(e) && e@ ==
                            "E_CACHE_CONTENT: plan differs from current registration or host"@,
                        Ok(true) => match out {
                            Err(e) => validate.ensures((false,), Err(e)),
                            Ok(config) => config == c && validate.ensures((false,), Ok(())),
                        },
                    },
            },
        }
    },
{
    if !registered { return Err("E_CACHE_CONTENT: expected host registration".to_string()); }
    let loaded = load();
    assert(load.ensures((), loaded));
    let config = loaded?;
    let consumer = match consumer {
        None => return Err("E_CACHE_CONTENT: consumer missing".to_string()),
        Some(name) => name,
    };
    let matched = matches_plan(&config, consumer);
    assert(matches_plan.ensures((&config, consumer), matched));
    if !matched? {
        return Err("E_CACHE_CONTENT: plan differs from current registration or host".to_string());
    }
    validate(false)?;
    Ok(config)
}

/// A full seal gives up the attempt only after the plan handoff succeeds.
pub fn finish_handoff<E, R, V>(release_plan: R, validate: V) -> (out: Result<(), E>)
    where R: FnOnce() -> Result<(), E>, V: FnOnce(bool) -> Result<(), E>,
    requires release_plan.requires(()), validate.requires((true,)),
    ensures exists|released: Result<(), E>| #[trigger] release_plan.ensures((), released)
        && match released {
            Err(e) => out == Err::<(), E>(e),
            Ok(()) => validate.ensures((true,), out),
        },
{
    let result = release_plan();
    assert(release_plan.ensures((), result));
    result?;
    validate(true)
}

/// Seal and recovery compare the same rebuilt plan after carrying forward its recorded planner.
pub fn compare_rebuilt_plan<T, P, E, B, C>(
    rebuilt: Result<T, E>, original_planner: P, bind: B, compare: C,
) -> (out: Result<bool, E>)
    where B: FnOnce(T, P) -> T, C: FnOnce(T) -> bool,
    requires forall|t: T, p: P| bind.requires((t,p)), forall|t: T| compare.requires((t,)),
    ensures match rebuilt {
        Err(error) => out == Err::<bool, E>(error),
        Ok(t) => exists|bound: T| #[trigger] bind.ensures((t, original_planner), bound)
            && match out { Ok(b) => compare.ensures((bound,), b), _ => false },
    },
{
    match rebuilt {
        Err(error) => Err(error),
        Ok(value) => {
            let bound = bind(value, original_planner);
            assert(bind.ensures((value, original_planner), bound));
            Ok(compare(bound))
        }
    }
}

#[verifier::prophetic]
pub open spec fn seal_output_result<S, W, E, H, P>(
    initial: S, opened: Result<W, E>, complete: bool, handoff: H, publish: P,
    out: (S, Result<(), E>),
) -> bool
    where H: FnOnce(S) -> (S, Result<(), E>), P: FnOnce(S, W) -> (S, Result<(), E>),
{
    match opened {
        Err(error) => out == (initial, Err::<(), E>(error)),
        Ok(writer) if !complete => publish.ensures((initial, writer), out),
        Ok(writer) => exists|state: S, result: Result<(), E>|
            #[trigger] handoff.ensures((initial,), (state, result))
            && match result {
                Err(error) => out == (state, Err::<(), E>(error)),
                Ok(()) => publish.ensures((state, writer), out),
            },
    }
}

/// An invalid list has priority over a missing single-cache request.
fn seal_scope(saves: bool, bootstrap: bool, requested: Option<bool>)
    -> (out: Result<bool, &'static str>)
    ensures if !saves || !bootstrap {
        out matches Err(e) && e@ == "E_CACHE_CONTENT: invalid cache selection"@
    } else if requested == Some(false) {
        out matches Err(e) && e@ == "E_CACHE_CONTENT: unknown cache"@
    } else { out == Ok::<bool,&str>(requested.is_none()) },
{
    if !saves || !bootstrap { return Err("E_CACHE_CONTENT: invalid cache selection"); }
    if requested == Some(false) { return Err("E_CACHE_CONTENT: unknown cache"); }
    Ok(requested.is_none())
}

/// Retain the row and use its index in the unfiltered plan, even after skips.
fn record_seal<R,V,F,P>(report:R, mut outputs:String, index:usize, result:Result<Option<(V,bool)>,String>,
    put:F, prefix:P) -> (out: ((R,String),Result<(),String>))
    where F:FnOnce(R,V)->R, P:FnOnce(usize)->String,
    requires forall|v:V| put.requires((report,v)), prefix.requires((index,)),
    ensures match result {
        Err(e) => out == ((report,outputs),Err::<(),String>(e)),
        Ok(None) => out == ((report,outputs),Ok::<(),String>(())),
        Ok(Some((row,sealed))) => out.1.is_ok() && put.ensures((report,row),out.0.0)
            && if sealed { exists|name:String| #[trigger] prefix.ensures((index,),name)
                && out.0.1@ == outputs@ + name@ + "_sealed=true\n"@ }
            else { out.0.1 == outputs },
    },
{
    match result {
        Err(error) => ((report,outputs),Err(error)),
        Ok(None) => ((report,outputs),Ok(())),
        Ok(Some((row,sealed))) => {
            let report = put(report,row);
            if !sealed { return ((report,outputs),Ok(())); }
            let name = prefix(index);
            assert(prefix.ensures((index,),name));
            outputs.append(&name);
            outputs.append("_sealed=true\n");
            ((report,outputs),Ok(()))
        },
    }
}

/// A failed traversal cannot publish a partial report. Retain the serialized
/// report before publishing its pointer. Only then may the caller open flags.
fn seal_receipt<B,O,E,C,R,P>(planned:Result<(),E>, encode:C, retain:R, publish:P)
    -> (out:Result<O,E>)
    where C:FnOnce()->Result<B,E>, R:FnOnce(B)->Result<O,E>, P:FnOnce(&O)->Result<(),E>,
    requires encode.requires(()), forall|b:B| retain.requires((b,)),
        forall|o:&O| publish.requires((o,)),
    ensures match planned {
        Err(e) => out == Err::<O,E>(e),
        Ok(()) => exists|raw:Result<B,E>| #[trigger] encode.ensures((),raw) && match raw {
            Err(e) => out == Err::<O,E>(e),
            Ok(bytes) => exists|original:Result<O,E>| #[trigger] retain.ensures((bytes,),original)
                && match original {
                    Err(e) => out == Err::<O,E>(e),
                    Ok(o) => match out {
                        Err(e) => publish.ensures((&o,),Err(e)),
                        Ok(v) => o == v && publish.ensures((&o,),Ok(())),
                    },
                },
        },
    },
{
    planned?;
    let raw = encode();
    assert(encode.ensures((),raw));
    let bytes = raw?;
    let kept = retain(bytes);
    assert(retain.ensures((bytes,),kept));
    let original = kept?;
    publish(&original)?;
    Ok(original)
}

/// An open error still precedes custody, and no save flags precede custody.
pub fn publish_seal_outputs<S, W, E, H, P>(
    state: S, opened: Result<W, E>, complete: bool, handoff: H, publish: P,
) -> (out: (S, Result<(), E>))
    where H: FnOnce(S) -> (S, Result<(), E>), P: FnOnce(S, W) -> (S, Result<(), E>),
    requires opened.is_ok() && complete ==> handoff.requires((state,)),
        forall|s: S, w: W| publish.requires((s, w)),
    ensures seal_output_result(state, opened, complete, handoff, publish, out),
{
    let writer = match opened {
        Err(error) => return (state, Err(error)),
        Ok(writer) => writer,
    };
    if !complete { return publish(state, writer); }
    let ghost initial = state;
    let (state, result) = handoff(state);
    assert(handoff.ensures((initial,), (state, result)));
    match result {
        Err(error) => (state, Err(error)),
        Ok(()) => publish(state, writer),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{decode, file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    time::Instant,
};

#[cfg(not(verus_keep_ghost))]
pub(crate) const MARKER: &str = ".chrono-cache-content-v1.json";
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::content_preflight::{
    ArtifactIo, manifest_status, map_manifests, observe_manifest, publish_marker, read_marker,
    require_artifacts, with_artifacts,
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 53661d60e5c29ef3d1712b9dfe762310257c324f55a67e9d877d68538136aaba Supply physical file types, names, links, modes, directory entries and bytes to content_name, inventory_row and walk_inventory. Serialize the path map.
fn inventory(root: &Path) -> Result<Value, String> {
    let physical = fs::symlink_metadata(root)
        .map(|metadata| metadata.is_dir())
        .map_err(|error| error.to_string());
    let rows = walk_inventory(
        PathBuf::new(),
        physical,
        |relative: &PathBuf| {
            let path = root.join(relative);
            let metadata = fs::symlink_metadata(&path).map_err(|error| error.to_string())?;
            let key = content_name(relative.to_str(), false)?.to_owned();
            let row = inventory_row(
                &path,
                (metadata.is_file(), metadata.is_symlink(), metadata.is_dir()),
                || {
                    let (sha256, bytes) = file_identity(&path)?;
                    #[cfg(unix)]
                    let mode = {
                        use std::os::unix::fs::PermissionsExt;
                        metadata.permissions().mode()
                    };
                    #[cfg(not(unix))]
                    let mode = 0;
                    Ok((sha256, bytes, mode))
                },
                || {
                    let target = fs::read_link(&path).map_err(|error| error.to_string())?;
                    content_name(target.to_str(), true).map(str::to_owned)
                },
            )
            .map_err(|error| match error {
                InventoryError::Observation(error) => error,
                InventoryError::Unsupported(path) => {
                    format!("unsupported cache content type: {}", path.display())
                }
                InventoryError::RootType => unreachable!("row has no root admission"),
            })?;
            Ok((key, row))
        },
        |relative: &PathBuf| {
            fs::read_dir(root.join(relative))
                .map(|children| (relative.clone(), children))
                .map_err(|error| error.to_string())
        },
        |(relative, mut children): (PathBuf, fs::ReadDir)| {
            let child = children
                .next()
                .transpose()
                .map(|child| {
                    child.map(|child| {
                        let name = child.file_name();
                        (relative.join(&name), name == MARKER)
                    })
                })
                .map_err(|error| error.to_string());
            ((relative, children), child)
        },
    )
    .map_err(|error| match error {
        InventoryError::Observation(error) => error,
        InventoryError::RootType => "cache artifact must be a physical directory".into(),
        InventoryError::Unsupported(_) => unreachable!("walk delegates entry observations"),
    })?;
    let files: BTreeMap<_, _> = rows.into_iter().collect();
    Ok(json!(files))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ec857c5ef4c0a40819ff706a3645a78bbcafcd7ab92388b42b71bf47322cee72 Compare the reconstructed native JSON plan via compare_rebuilt_plan.
pub(crate) fn matches_registered_plan(
    root: &Path,
    config: &super::Config,
    consumer: &str,
    plan: &Value,
) -> Result<bool, String> {
    compare_rebuilt_plan(
        super::prepare_with_inputs(root, config, consumer, Some(&plan["inputs"])),
        &plan["planner"],
        |mut expected, planner| {
            expected["planner"] = planner.clone();
            expected
        },
        |expected| expected == *plan,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d37affe0afb9c960d3d84886ddd565be99ce2cf3ba81214443cc5a5e2b773cb Load the registered host configuration and supply the consumer, plan comparison and attempt observation to revalidate_plan.
pub(crate) fn revalidate(
    root: &Path,
    config_path: &str,
    plan: &Value,
) -> Result<super::Config, String> {
    revalidate_plan(
        config_path.starts_with(".chrono-harness/"),
        || decode(&fs::read(no_symlink_parents(root, config_path)?).map_err(|e| e.to_string())?),
        plan["consumer"].as_str(),
        |config, consumer| matches_registered_plan(root, config, consumer, plan),
        |release| super::attempt::validate(root, plan, release),
    )
}

/// Keep the producer manifest and observed inventory before recovery removes outputs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b7cd9ce0700015a3d98ef728f032f0e82d0d4b53cdb4abb0d92ce66d569cf07 Supply plan fields, marker metadata, bytes, retention IO and JSON comparison to map_manifests, read_marker, observe_manifest and manifest_status.
pub(crate) fn verify(
    root: &Path,
    directory: &str,
    id: &str,
    cache: &Value,
    matched: &str,
) -> Result<Value, String> {
    let start = Instant::now();
    let artifacts = require_artifacts(cache["artifacts"].as_object())?;
    let rows: Vec<_> = artifacts
        .iter()
        .map(|(id, value)| (id.as_str(), value, value["path"].as_str()))
        .collect();
    let (valid, observations) =
        map_manifests(&rows, true, |mut valid, artifact_id, artifact, relative| {
            let target = super::path(root, relative)?;
            let observed = inventory(&target);
            let path = target.join(MARKER);
            let marker = read_marker(
                fs::symlink_metadata(&path)
                    .map(|metadata| metadata.is_file())
                    .map_err(|e| e.to_string()),
                || fs::read(&path).map_err(|e| e.to_string()),
                |raw| super::retain_original(root, directory, "content-manifest", raw),
                |raw| decode::<Value>(raw),
            )?;
            let matches = observe_manifest(
                &mut valid,
                observed.as_ref().ok(),
                marker.decoded.as_ref().ok(),
                |files, value| {
                    *value
                        == json!(content_manifest(
                            id,
                            &cache["producer"],
                            matched,
                            artifact_id,
                            artifact,
                            files,
                        ))
                },
            );
            let mut row = json!({"observed":observed.as_ref().ok(),
            "observation_error":observed.as_ref().err(),"status":manifest_status(matches)});
            if let Some(original) = marker.original {
                row["manifest_original"] = json!(original);
            }
            if let Err(error) = marker.decoded {
                row["manifest_error"] = json!(error);
            }
            Ok((valid, row))
        })?;
    let observations: BTreeMap<_, _> = observations.into_iter().collect();
    let raw = serde_json::to_vec(&json!({"schema":METHOD,"cache":id,"producer":cache["producer"],"matched_key":matched,"artifacts":observations})).map_err(|e| e.to_string())?;
    let original = super::retain_original(root, directory, "content-verification", &raw)?;
    Ok(
        json!({"method":METHOD,"status":manifest_status(valid),"original":original,
        "elapsed_seconds":start.elapsed().as_secs_f64(),"measurement":"wall-clock inventory, manifest read and evidence publication"}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6208eb7393866c41f943f22404c7a3c39ce2e357ee7dcbe68c8aeb1a3d814fb8 Supply argv and step JSON to seal_scope and seal_step. Pass the ordered rows, native observations and publication IO to seal_after_revalidation, check_seal_inputs, record_seal, seal_receipt and publish_seal_outputs.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let options = super::parse_options(args, true)
        .ok_or("E_CACHE_CONTENT: invalid or duplicate seal option")?;
    let required = |key: &str| {
        options
            .get(key)
            .ok_or_else(|| format!("E_CACHE_CONTENT: missing {key}"))
    };
    let root = fs::canonicalize(required("--host-root")?).map_err(|e| e.to_string())?;
    let _activity = crate::retention::Session::scope(&root)?;
    let plan_path = required("--plan")?;
    if !crate::verified_planner::restore_prefix(plan_path, Some(".chrono-harness/state/")) {
        return Err("E_CACHE_CONTENT: expected retained state plan".into());
    }
    let plan_raw = fs::read(no_symlink_parents(&root, plan_path)?).map_err(|e| e.to_string())?;
    let plan: Value = decode(&plan_raw)?;
    let config = revalidate(&root, required("--config")?, &plan)?;
    let current = super::current_executable_identity()?;
    if !super::verified_planner::matches_planner_identity(
        plan["planner"]["sha256"].as_str(),
        plan["planner"]["version"].as_str(),
        current["sha256"].as_str(),
        current["version"].as_str(),
    ) {
        return Err("E_CACHE_CONTENT: seal executable differs from planner".into());
    }
    let steps_raw = std::env::var(required("--steps-env")?).map_err(|e| e.to_string())?;
    let steps: Value = decode(steps_raw.as_bytes())?;
    let directory = plan_path
        .rsplit_once('/')
        .ok_or("E_CACHE_CONTENT: plan directory")?
        .0
        .to_owned()
        + "/";
    let saves: Option<Vec<String>> = options
        .get("--save-caches")
        .map(|s| decode(s.as_bytes()))
        .transpose()?;
    let bootstrap_saves: Vec<String> = options
        .get("--save-after-bootstrap")
        .map(|s| decode(s.as_bytes()))
        .transpose()?
        .unwrap_or_default();
    let caches = plan["caches"]
        .as_object()
        .ok_or("E_CACHE_CONTENT: caches missing")?;
    let known = |id: &String| caches.contains_key(id);
    let requested = options.get("--cache");
    let complete = seal_scope(
        super::known_selection(saves.as_deref().unwrap_or_default(), &known),
        super::known_selection(&bootstrap_saves, &known),
        requested.map(|id| caches.contains_key(id)),
    )?;
    let groups: Vec<_> = super::ordered_caches(caches)
        .into_iter()
        .map(|(id, cache)| {
            let step = seal_step(
                cache["content_verification"] == METHOD,
                requested,
                id,
                saves.as_ref().map(|items| super::for_consumer(items, id)),
                super::for_consumer(&bootstrap_saves, id),
            );
            (id, cache, step)
        })
        .collect();
    let seal_cache = |id: &String,
                      cache: &Value,
                      step: Option<&str>|
     -> Result<Option<(Value, bool)>, String> {
        let Some(step) = step else {
            return Ok(None);
        };
        let work = required(step)?;
        let outcome = steps[work]["outcome"].as_str();
        let outcome = seal_outcome(cache["save_on_failure"] == true, outcome, || {
            format!(
                "E_CACHE_CONTENT: producer step {work} has no accepted outcome for {id}: {outcome:?}"
            )
        })?;
        // A scoped check may not produce every statically declared cache.
        // Check all roots before publishing any marker for this cache.
        let artifacts = cache["artifacts"].as_object().map(|artifacts| {
            artifacts
                .iter()
                .map(|(id, artifact)| (id.as_str(), artifact["path"].as_str()))
                .collect::<Vec<_>>()
        });
        let io = ArtifactIo {
            resolve: |(), relative: &str| ((), super::path(&root, relative)),
            observe: |(), target: &std::path::PathBuf| {
                (
                    (),
                    fs::symlink_metadata(target)
                        .map(|metadata| metadata.is_dir())
                        .map_err(|error| (error.kind() as u32, error)),
                )
            },
            error_text: |error: std::io::Error| error.to_string(),
            render: |parts: [&str; 4]| parts.concat(),
        };
        let (_, result) = with_artifacts(
            (),
            artifacts.as_deref(),
            std::io::ErrorKind::NotFound as u32,
            &io,
            |(), absent| {
                (
                    (),
                    Ok((
                        json!({"status":"unavailable","reason":"artifact-absent","producer":cache["producer"],"producer_step":work,"producer_outcome":outcome,"absent_artifacts":absent}),
                        false,
                    )),
                )
            },
            |()| {
                (
                    (),
                    (|| {
                        let start = Instant::now();
                        let inputs: Vec<_> = require_artifacts(cache["artifacts"].as_object())?
                            .iter()
                            .map(|(id, value)| (id.as_str(), value, value["path"].as_str()))
                            .collect();
                        let ((), manifests) =
                            map_manifests(&inputs, (), |(), artifact_id, artifact, relative| {
                                let target = super::path(&root, relative)?;
                                let files = inventory(&target)
                                    .map_err(|e| format!("E_CACHE_CONTENT: {relative}: {e}"))?;
                                let manifest = json!(content_manifest(
                                    id,
                                    &cache["producer"],
                                    &cache["key"],
                                    artifact_id,
                                    artifact,
                                    &files,
                                ));
                                let original = publish_marker(
                                    serde_json::to_vec(&manifest).map_err(|e| e.to_string()),
                                    || {
                                        crate::files::prepare_publication(
                                            &root,
                                            &format!("{}/{MARKER}", relative.trim_end_matches('/')),
                                        )
                                    },
                                    |marker, raw| fs::write(marker, raw).map_err(|e| e.to_string()),
                                    |raw| {
                                        super::retain_original(
                                            &root,
                                            &directory,
                                            "producer-manifest",
                                            raw,
                                        )
                                    },
                                )?;
                                Ok(((), original))
                            })?;
                        let manifests: BTreeMap<_, _> = manifests.into_iter().collect();
                        Ok((
                            json!({"status":"sealed","producer":cache["producer"],"producer_step":work,"producer_outcome":outcome,"manifests":manifests,"elapsed_seconds":start.elapsed().as_secs_f64(),"measurement":"wall-clock content hashing and manifest publication"}),
                            true,
                        ))
                    })(),
                )
            },
        );
        result.map(Some)
    };
    let ((report, outputs), status) = seal_after_revalidation(
        BTreeSet::new(),
        &groups,
        &|seen, _, &(id, _, step)| {
            let registered = &config.caches[id];
            check_seal_inputs(
                seen,
                step,
                &registered.compatibility_inputs,
                &registered.source_inputs,
                &|seen: &BTreeSet<String>, input| seen.contains(input),
                &|input| {
                    super::recheck_seal_input(
                        &root,
                        input,
                        &config.inputs[input],
                        &plan["inputs"][input],
                    )
                    .map(Some)
                },
                &|mut seen: BTreeSet<String>, input, ()| {
                    seen.insert(input.clone());
                    seen
                },
            )
        },
        |groups| {
            let report = json!({"schema":"chrono-cache-seal/v1","plan":{"path":plan_path,"sha256":crate::sha256(&plan_raw)},
                "native_steps":super::retain_original(&root,&directory,"producer-steps",steps_raw.as_bytes())?,"caches":{}});
            // Indices stay relative to the full plan, including skipped caches.
            Ok(plan_recovery_caches(
                (report, String::new()),
                groups,
                &|(report, outputs), index, &(id, cache, step)| {
                    record_seal(
                        report,
                        outputs,
                        index,
                        seal_cache(id, cache, step),
                        |mut report, row| {
                            report["caches"][id] = row;
                            report
                        },
                        |index| format!("cache_{index}"),
                    )
                },
            ))
        },
    )?;
    let original = seal_receipt(
        status,
        || serde_json::to_vec(&report).map_err(|e| e.to_string()),
        |raw| super::retain_original(&root, &directory, "producer-seal", &raw),
        |original| {
            let pointer =
                crate::files::prepare_publication(&root, &format!("{directory}seal.json"))?;
            fs::write(
                pointer,
                serde_json::to_vec(original).map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())
        },
    )?;
    let opened = options
        .get("--github-output")
        .map(|output| {
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)
        })
        .transpose()
        .map_err(|e| e.to_string());
    publish_seal_outputs(
        (),
        opened,
        complete,
        |()| {
            // Validate the enrolled plan before releasing its attempt reference.
            // The enclosing read scope keeps both originals live throughout.
            let result = finish_handoff(
                || super::attempt::release_plan(&root, plan_path, &plan_raw),
                |release| super::attempt::validate(&root, &plan, release),
            );
            ((), result)
        },
        |(), writer| {
            let result = writer
                .map(|mut file| file.write_all(outputs.as_bytes()))
                .transpose()
                .map(|_| ())
                .map_err(|e| e.to_string());
            ((), result)
        },
    )
    .1?;
    Ok(
        serde_json::to_string(&json!({"report":original,"observation":report}))
            .map_err(|e| e.to_string())?
            + "\n",
    )
}
