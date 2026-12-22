//! Cache planning owns its original probe attempts; retention owns custody and disposal.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::string::StringExecFns;

#[cfg(verus_keep_ghost)]
use super::text::exec_same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::text::exec_same_text;

verus! {
pub enum ResumePhase { Maintain, Unfinished, Publish, CheckOriginal }

/// Return the direct plan only after every registered cache has declined
/// the command path. A command stops the scan at its first selected cache.
pub fn direct_plan<C, T, F, D>(caches: &[C], probe: F, direct: D) -> (out: Option<T>)
    where F: Fn(&C) -> bool, D: FnOnce() -> T,
    requires forall|c: &C| probe.requires((c,)), direct.requires(()),
    ensures match out {
        Some(plan) => direct.ensures((), plan) &&
            forall|j: int| 0 <= j < caches.len() ==> #[trigger] probe.ensures((&caches@[j],), false),
        None => exists|i: int| 0 <= i < caches.len() && #[trigger] probe.ensures((&caches@[i],), true)
            && forall|j: int| 0 <= j < i ==> #[trigger] probe.ensures((&caches@[j],), false),
    },
{
    let mut i = 0usize;
    while i < caches.len()
        invariant i <= caches.len(), forall|c: &C| probe.requires((c,)),
            forall|j: int| 0 <= j < i ==> #[trigger] probe.ensures((&caches@[j],), false),
        decreases caches.len() - i,
    {
        if probe(&caches[i]) { return None; }
        i += 1;
    }
    Some(direct())
}

pub enum AttemptRoute<T> {
    Replay(T),
    Fresh(Result<bool, String>),
}

/// Recheck enrollment only when there was no retained record. Preserve
/// lookup errors instead of falling through to a new attempt.
pub fn attempt_route<T, F: FnOnce() -> Result<bool, String>>(
    existing: Result<Option<T>, String>, fresh: F,
) -> (out: Result<AttemptRoute<T>, String>)
    requires existing == Ok(None) ==> fresh.requires(()),
    ensures match existing {
        Err(error) => out == Err::<AttemptRoute<T>, String>(error),
        Ok(Some(record)) => out == Ok::<AttemptRoute<T>, String>(AttemptRoute::Replay(record)),
        Ok(None) => out matches Ok(AttemptRoute::Fresh(admitted)) && fresh.ensures((), admitted),
    },
{
    match existing? {
        Some(record) => Ok(AttemptRoute::Replay(record)),
        None => Ok(AttemptRoute::Fresh(fresh())),
    }
}

/// A command in either input list matters only for a selected cache.
/// The host supplies the registered kind for each visited input ID.
#[verifier::prophetic]
pub open spec fn command_observed<F: Fn(&String) -> bool>(ids: &[String], command: F, found: bool) -> bool {
    if found {
        exists|i: int| 0 <= i < ids.len() && #[trigger] command.ensures((&ids@[i],), true)
    } else {
        forall|i: int| 0 <= i < ids.len() ==> #[trigger] command.ensures((&ids@[i],), false)
    }
}

fn has_command<F: Fn(&String) -> bool>(ids: &[String], command: &F) -> (found: bool)
    requires forall|id: &String| command.requires((id,)),
    ensures command_observed(ids, *command, found),
{
    let mut i = 0usize;
    while i < ids.len()
        invariant i <= ids.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] command.ensures((&ids@[j],), false),
            forall|id: &String| command.requires((id,)),
        decreases ids.len() - i,
    {
        if command(&ids[i]) { return true; }
        i += 1;
    }
    false
}

pub fn cache_requires_probe<F: Fn(&String) -> bool>(selected: bool, compatibility: &[String],
    source: &[String], command: F) -> (required: bool)
    requires forall|id: &String| command.requires((id,)),
    ensures if !selected { !required } else {
        (required && command_observed(compatibility, command, true)) ||
        (command_observed(compatibility, command, false) && command_observed(source, command, required))
    },
{
    selected && (has_command(compatibility, &command) || has_command(source, &command))
}

pub fn attempt_directory<T, E, N, U>(output: Option<&str>, named: N, unique: U)
    -> (path: Result<T, E>)
    where N: FnOnce(&str) -> T, U: FnOnce() -> Result<T, E>,
    requires forall|name: &str| named.requires((name,)), unique.requires(()),
    ensures match output {
        Some(name) => path matches Ok(p) && named.ensures((name,), p),
        None => unique.ensures((), path),
    },
{
    match output { Some(name) => Ok(named(name)), None => unique() }
}

/// Carry the same request identity from reservation to intent and receipt.
/// A probe error is a result to record, not a failed attempt to start.
#[verifier::prophetic]
pub open spec fn fresh_result<S, T, D, C, B, W, P, F>(
    relative: &str, fresh: Result<bool, String>, digest: D, started: C, begin: B, write: W,
    prepare: P, finished: F, out: Result<(S, String, bool, Result<T, String>, u64), String>,
) -> bool
    where D: FnOnce() -> Result<String, String>, C: FnOnce() -> Result<u64, String>,
        B: FnOnce(&String) -> Result<S, String>, W: FnOnce(S, &String, u64) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, bool, Result<T, String>), F: FnOnce() -> Result<u64, String>,
{
    match fresh {
        Err(e) => out matches Err(error) && error == e,
        Ok(false) => out matches Err(error) && error@ ==
            "E_CACHE_ATTEMPT: original unavailable or released; no redispatch; original "@ + relative@,
        Ok(true) => exists|identity: Result<String, String>| #[trigger] digest.ensures((), identity) &&
            match identity {
                Err(e) => out matches Err(error) && error == e,
                Ok(hash) => exists|clock: Result<u64, String>| #[trigger] started.ensures((), clock) &&
                    match clock {
                        Err(e) => out matches Err(error) && error == e,
                        Ok(time) => exists|ticket: Result<S, String>| #[trigger] begin.ensures((&hash,), ticket) &&
                            match ticket {
                                Err(e) => out matches Err(error) && error == e,
                                Ok(owner) => exists|recorded: S, written: Result<(), String>|
                                    #[trigger] write.ensures((owner, &hash, time), (recorded, written)) &&
                                    match written {
                                        Err(e) => out matches Err(error) && error == e,
                                        Ok(()) => exists|observed: S, unknown: bool, result: Result<T, String>|
                                            #[trigger] prepare.ensures((recorded,), (observed, unknown, result)) &&
                                            match out {
                                                Err(e) => finished.ensures((), Err(e)),
                                                Ok((state, request, terminal, value, updated)) =>
                                                    state == observed && request == hash && terminal == !unknown
                                                    && value == result && finished.ensures((), Ok(updated)),
                                            },
                                    },
                            },
                    },
            },
    }
}

pub fn start_cache_attempt<S, T, D, C, B, W, P, F>(relative: &str, fresh: Result<bool, String>,
    digest: D, started: C, begin: B, write: W, prepare: P, finished: F)
    -> (out: Result<(S, String, bool, Result<T, String>, u64), String>)
    where D: FnOnce() -> Result<String, String>, C: FnOnce() -> Result<u64, String>,
        B: FnOnce(&String) -> Result<S, String>, W: FnOnce(S, &String, u64) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, bool, Result<T, String>), F: FnOnce() -> Result<u64, String>,
    requires digest.requires(()), started.requires(()), finished.requires(()),
        forall|hash: &String| begin.requires((hash,)),
        forall|s: S, hash: &String, time: u64| write.requires((s, hash, time)),
        forall|s: S| prepare.requires((s,)),
    ensures fresh_result(relative, fresh, digest, started, begin, write, prepare, finished, out),
{
    if !fresh? {
        return Err("E_CACHE_ATTEMPT: original unavailable or released; no redispatch; original ".to_owned().concat(relative));
    }
    let hash = digest()?;
    let time = started()?;
    let owner = begin(&hash)?;
    let ghost initial = owner;
    let (state, written) = write(owner, &hash, time);
    assert(write.ensures((initial, &hash, time), (state, written)));
    written?;
    let ghost recorded = state;
    let (state, unknown, result) = prepare(state);
    assert(prepare.ensures((recorded,), (state, unknown, result)));
    let updated = finished()?;
    Ok((state, hash, !unknown, result, updated))
}

pub fn resume_phase(phase: &str, maintained: bool) -> (next: ResumePhase)
    ensures next == if phase@ == "sealing"@ {
        if maintained { ResumePhase::Unfinished } else { ResumePhase::Maintain }
    } else if phase@ == "publishing"@ { ResumePhase::Publish } else { ResumePhase::CheckOriginal },
{
    if exec_same_text(phase, "sealing") {
        if maintained { ResumePhase::Unfinished } else { ResumePhase::Maintain }
    } else if exec_same_text(phase, "publishing") { ResumePhase::Publish } else { ResumePhase::CheckOriginal }
}

pub fn fresh_attempt<E,F: FnOnce() -> bool>(enrolled: Result<bool,E>, directory_exists: F)
    -> (fresh: Result<bool,E>)
    requires enrolled == Ok(false) ==> directory_exists.requires(()),
    ensures match enrolled {
        Err(e) => fresh == Err(e),
        Ok(true) => fresh == Ok(false),
        Ok(false) => fresh matches Ok(value) && directory_exists.ensures((), !value),
    },
{
    match enrolled { Err(e) => Err(e), Ok(true) => Ok(false), Ok(false) => Ok(!directory_exists()) }
}

#[verifier::prophetic]
pub open spec fn cache_record_publication_result<S, B, P, Q, F, E, W, L, R, D, O, Y>(
    initial: S, encode: E, write: W, link: L, remove: R, parent: D, open: O, sync: Y,
    out: (S, Result<(), String>)) -> bool
    where E: FnOnce(S) -> (S, Result<B, String>),
        W: FnOnce(S, &B) -> (S, Result<P, String>),
        L: FnOnce(S, &P) -> (S, Result<(), String>),
        R: FnOnce(S, &P) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Option<Q>),
        O: FnOnce(S, Q) -> (S, Result<F, String>),
        Y: FnOnce(S, F) -> (S, Result<(), String>),
{
    exists|encoded: S, encoding: Result<B, String>|
        #[trigger] encode.ensures((initial,), (encoded, encoding))
        && match encoding {
            Err(error) => out == (encoded, Err::<(), String>(error)),
            Ok(bytes) => exists|written: S, writing: Result<P, String>|
                #[trigger] write.ensures((encoded, &bytes), (written, writing))
                && match writing {
                    Err(error) => out == (written, Err::<(), String>(error)),
                    Ok(temporary) => exists|linked: S, linking: Result<(), String>|
                        #[trigger] link.ensures((written, &temporary), (linked, linking))
                        && match linking {
                            Err(error) => out == (linked, Err::<(), String>(error)),
                            Ok(()) => exists|removed: S, removal: Result<(), String>|
                                #[trigger] remove.ensures((linked, &temporary), (removed, removal))
                                && match removal {
                                    Err(error) => out == (removed, Err::<(), String>(error)),
                                    Ok(()) => exists|parented: S, directory: Option<Q>|
                                        #[trigger] parent.ensures((removed,), (parented, directory))
                                        && match directory {
                                            None => out.0 == parented && match out.1 {
                                                Err(error) => error@ == "E_CACHE_ATTEMPT: record parent"@,
                                                _ => false,
                                            },
                                            Some(path) => exists|opened: S, opening: Result<F, String>|
                                                #[trigger] open.ensures((parented, path), (opened, opening))
                                                && match opening {
                                                    Err(error) => out == (opened, Err::<(), String>(error)),
                                                    Ok(file) => sync.ensures((opened, file), out),
                                                },
                                        },
                                },
                        },
                },
        }
}

/// 编码、落盘、链接、移除临时文件及父目录同步保留原顺序和首错。
pub fn record_cache_attempt<S, B, P, Q, F, E, W, L, R, D, O, Y>(state: S,
    encode: E, write: W, link: L, remove: R, parent: D, open: O, sync: Y,
) -> (out: (S, Result<(), String>))
    where E: FnOnce(S) -> (S, Result<B, String>),
        W: FnOnce(S, &B) -> (S, Result<P, String>),
        L: FnOnce(S, &P) -> (S, Result<(), String>),
        R: FnOnce(S, &P) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Option<Q>),
        O: FnOnce(S, Q) -> (S, Result<F, String>),
        Y: FnOnce(S, F) -> (S, Result<(), String>),
    requires forall|state: S| encode.requires((state,)),
        forall|state: S, bytes: &B| write.requires((state, bytes)),
        forall|state: S, temporary: &P| link.requires((state, temporary)),
        forall|state: S, temporary: &P| remove.requires((state, temporary)),
        forall|state: S| parent.requires((state,)),
        forall|state: S, path: Q| open.requires((state, path)),
        forall|state: S, file: F| sync.requires((state, file)),
    ensures cache_record_publication_result(state, encode, write, link, remove, parent, open, sync, out),
{
    let ghost initial = state;
    let (state, encoding) = encode(state);
    let ghost encoded = state;
    let ghost encoding_result = encoding;
    assert(encode.ensures((initial,), (encoded, encoding_result)));
    let bytes = match encoding { Err(error) => return (state, Err(error)), Ok(bytes) => bytes, };
    let (state, writing) = write(state, &bytes);
    let ghost written = state;
    let ghost writing_result = writing;
    assert(write.ensures((encoded, &bytes), (written, writing_result)));
    let temporary = match writing { Err(error) => return (state, Err(error)), Ok(path) => path, };
    let (state, linking) = link(state, &temporary);
    let ghost linked = state;
    let ghost linking_result = linking;
    assert(link.ensures((written, &temporary), (linked, linking_result)));
    match linking { Err(error) => return (state, Err(error)), Ok(()) => (), }
    let (state, removal) = remove(state, &temporary);
    let ghost removed = state;
    let ghost removal_result = removal;
    assert(remove.ensures((linked, &temporary), (removed, removal_result)));
    match removal { Err(error) => return (state, Err(error)), Ok(()) => (), }
    let (state, directory) = parent(state);
    let ghost parented = state;
    let ghost directory_result = directory;
    assert(parent.ensures((removed,), (parented, directory_result)));
    let path = match directory {
        None => return (state, Err("E_CACHE_ATTEMPT: record parent".to_string())),
        Some(path) => path,
    };
    let (state, opening) = open(state, path);
    let ghost opened = state;
    let ghost opening_result = opening;
    assert(open.ensures((parented, path), (opened, opening_result)));
    let file = match opening { Err(error) => return (state, Err(error)), Ok(file) => file, };
    let out = sync(state, file);
    assert(sync.ensures((opened, file), out));
    out
}

pub enum CacheAttemptFailure {
    Original(String),
    Recording(String, Option<String>),
    Sealing(String, Option<String>),
}

pub enum CacheAttemptStage<S, U> {
    BeforeSeal(S),
    AfterSeal(U),
}

pub open spec fn attempt_original_error<T>(result: Result<T, String>) -> Option<String> {
    match result { Ok(_) => None, Err(error) => Some(error), }
}

pub open spec fn attempt_result_forwarded<T>(before: Result<T, String>,
    after: Result<T, CacheAttemptFailure>) -> bool
{
    match before {
        Ok(value) => after == Ok::<T, CacheAttemptFailure>(value),
        Err(error) => after == Err::<T, CacheAttemptFailure>(CacheAttemptFailure::Original(error)),
    }
}

fn forward_attempt_result<T>(result: Result<T, String>) -> (out: Result<T, CacheAttemptFailure>)
    ensures attempt_result_forwarded(result, out),
{
    match result { Ok(value) => Ok(value), Err(error) => Err(CacheAttemptFailure::Original(error)), }
}

#[verifier::prophetic]
pub open spec fn cache_attempt_finalization_result<S, U, T, H, R, D, C, L>(initial: S,
    terminal: bool, result: Result<T, String>, record: R, digest: D, seal: C, release: L,
    out: (CacheAttemptStage<S, U>, Result<T, CacheAttemptFailure>)) -> bool
    where R: FnOnce(S, &Result<T, String>) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Result<H, String>),
        C: FnOnce(S, &H) -> (U, Result<(), String>),
        L: FnOnce(U) -> (U, Result<(), String>),
{
    exists|recorded: S, recording: Result<(), String>|
        #[trigger] record.ensures((initial, &result), (recorded, recording))
        && match recording {
            Err(error) => out == (CacheAttemptStage::<S, U>::BeforeSeal(recorded), Err::<T, CacheAttemptFailure>(
                CacheAttemptFailure::Recording(error, attempt_original_error(result)))),
            Ok(()) => if !terminal {
                out.0 == CacheAttemptStage::<S, U>::BeforeSeal(recorded) && attempt_result_forwarded(result, out.1)
            } else {
                exists|digested: S, hashing: Result<H, String>|
                    #[trigger] digest.ensures((recorded,), (digested, hashing))
                    && match hashing {
                        Err(error) => out == (CacheAttemptStage::<S, U>::BeforeSeal(digested), Err::<T, CacheAttemptFailure>(
                            CacheAttemptFailure::Original(error))),
                        Ok(hash) => exists|sealed: U, sealing: Result<(), String>|
                            #[trigger] seal.ensures((digested, &hash), (sealed, sealing))
                            && match sealing {
                                Err(error) => out == (CacheAttemptStage::<S, U>::AfterSeal(sealed), Err::<T, CacheAttemptFailure>(
                                    CacheAttemptFailure::Sealing(error, attempt_original_error(result)))),
                                Ok(()) => match result {
                                    Ok(value) => out == (CacheAttemptStage::<S, U>::AfterSeal(sealed), Ok::<T, CacheAttemptFailure>(value)),
                                    Err(original) => exists|released: U, releasing: Result<(), String>|
                                        #[trigger] release.ensures((sealed,), (released, releasing))
                                        && out == (CacheAttemptStage::<S, U>::AfterSeal(released), Err::<T, CacheAttemptFailure>(
                                            CacheAttemptFailure::Original(match releasing {
                                                Err(error) => error, Ok(()) => original,
                                            }))),
                                },
                            },
                    }
            },
        }
}

/// 先记录结果；未知任务保留恢复能力，终态封存后只释放失败计划的引用。
pub fn finalize_cache_attempt<S, U, T, H, R, D, C, L>(state: S, terminal: bool,
    result: Result<T, String>, record: R, digest: D, seal: C, release: L,
) -> (out: (CacheAttemptStage<S, U>, Result<T, CacheAttemptFailure>))
    where R: FnOnce(S, &Result<T, String>) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Result<H, String>),
        C: FnOnce(S, &H) -> (U, Result<(), String>),
        L: FnOnce(U) -> (U, Result<(), String>),
    requires forall|state: S, result: &Result<T, String>| record.requires((state, result)),
        forall|state: S| digest.requires((state,)),
        forall|state: S, hash: &H| seal.requires((state, hash)),
        forall|state: U| release.requires((state,)),
    ensures cache_attempt_finalization_result(state, terminal, result, record, digest, seal, release, out),
{
    let ghost initial = state;
    let (state, recording) = record(state, &result);
    let ghost recorded = state;
    let ghost recording_result = recording;
    assert(record.ensures((initial, &result), (recorded, recording_result)));
    match recording {
        Err(error) => {
            let original = match result { Ok(_) => None, Err(original) => Some(original), };
            return (CacheAttemptStage::BeforeSeal(state), Err(CacheAttemptFailure::Recording(error, original)));
        },
        Ok(()) => (),
    }
    if !terminal { return (CacheAttemptStage::BeforeSeal(state), forward_attempt_result(result)); }
    let (state, hashing) = digest(state);
    let ghost digested = state;
    let ghost hashing_result = hashing;
    assert(digest.ensures((recorded,), (digested, hashing_result)));
    let hash = match hashing {
        Err(error) => return (CacheAttemptStage::BeforeSeal(state), Err(CacheAttemptFailure::Original(error))),
        Ok(hash) => hash,
    };
    let (state, sealing) = seal(state, &hash);
    let ghost sealed = state;
    let ghost sealing_result = sealing;
    assert(seal.ensures((digested, &hash), (sealed, sealing_result)));
    match sealing {
        Err(error) => {
            let original = match result { Ok(_) => None, Err(original) => Some(original), };
            return (CacheAttemptStage::AfterSeal(state), Err(CacheAttemptFailure::Sealing(error, original)));
        },
        Ok(()) => (),
    }
    match result {
        Ok(value) => (CacheAttemptStage::AfterSeal(state), Ok(value)),
        Err(original) => {
            let (state, releasing) = release(state);
            assert(release.ensures((sealed,), (state, releasing)));
            (CacheAttemptStage::AfterSeal(state), Err(CacheAttemptFailure::Original(match releasing {
                Err(error) => error, Ok(()) => original,
            })))
        },
    }
}

pub open spec fn cache_attempt_failure_parts(relative: &str, failure: &CacheAttemptFailure,
    parts: [&str; 7]) -> bool
{
    match failure {
        CacheAttemptFailure::Original(error) => parts@[0]@ == error@
            && parts@[1]@ == ""@ && parts@[2]@ == ""@ && parts@[3]@ == ""@
            && parts@[4]@ == ""@ && parts@[5]@ == ""@ && parts@[6]@ == ""@,
        CacheAttemptFailure::Recording(publication, original) => match original {
            Some(error) => parts@[0]@ == error@ && parts@[1]@ == "; result publication: "@
                && parts@[2]@ == publication@ && parts@[3]@ == "; attempt "@
                && parts@[4]@ == relative@ && parts@[5]@ == ""@ && parts@[6]@ == ""@,
            None => parts@[0]@ == "E_CACHE_ATTEMPT: result publication: "@
                && parts@[1]@ == publication@ && parts@[2]@ == "; original "@
                && parts@[3]@ == relative@ && parts@[4]@ == ""@
                && parts@[5]@ == ""@ && parts@[6]@ == ""@,
        },
        CacheAttemptFailure::Sealing(publication, original) =>
            parts@[0]@ == match original { Some(error) => error@, None => ""@ }
            && parts@[1]@ == match original { Some(_) => "; "@, None => ""@ }
            && parts@[2]@ == "E_CACHE_ATTEMPT: terminal publication: "@
            && parts@[3]@ == publication@ && parts@[4]@ == "; original "@
            && parts@[5]@ == relative@ && parts@[6]@ == "/result.json"@,
    }
}

/// 同一错误类型选择完整诊断片段；适配器只按原顺序连接。
pub fn cache_attempt_failure_fragments<'a>(relative: &'a str, failure: &'a CacheAttemptFailure)
    -> (out: [&'a str; 7])
    ensures cache_attempt_failure_parts(relative, failure, out),
{
    match failure {
        CacheAttemptFailure::Original(error) => [error.as_str(), "", "", "", "", "", ""],
        CacheAttemptFailure::Recording(publication, original) => match original {
            Some(error) => [error.as_str(), "; result publication: ", publication.as_str(),
                "; attempt ", relative, "", ""],
            None => ["E_CACHE_ATTEMPT: result publication: ", publication.as_str(),
                "; original ", relative, "", "", ""],
        },
        CacheAttemptFailure::Sealing(publication, original) => {
            let original = match original { Some(error) => Some(error.as_str()), None => None, };
            cache_publication_error_fragments(relative, publication.as_str(), original)
        },
    }
}

pub open spec fn cache_result_replay<'a, T>(plan: Option<&'a T>, plan_is_null: bool,
    error: Option<&str>, out: Result<&'a T, String>) -> bool
{
    if plan.is_some() && !plan_is_null && error.is_none() {
        out == Ok::<&T, String>(plan.unwrap())
    } else {
        match out {
            Err(message) => if (plan.is_none() || plan_is_null) && error.is_some() {
                message@ == error.unwrap()@
            } else {
                message@ == "E_CACHE_ATTEMPT: invalid original result; no redispatch"@
            },
            _ => false,
        }
    }
}

/// 只有非 Null 的 JSON 计划与缺失错误的组合可以重放；原错误不改写。
pub fn replay_cache_result<'a, T>(plan: Option<&'a T>, plan_is_null: bool,
    error: Option<&str>) -> (out: Result<&'a T, String>)
    ensures cache_result_replay(plan, plan_is_null, error, out),
{
    let selected = if plan_is_null { None } else { plan };
    match (selected, error) {
        (Some(value), None) => Ok(value),
        (None, Some(error)) => Err(error.to_string()),
        _ => Err("E_CACHE_ATTEMPT: invalid original result; no redispatch".to_string()),
    }
}

/// 原错误是否存在决定前缀；固定片段保留完整错误与原件地址的顺序。
pub fn cache_publication_error_fragments<'a>(relative: &'a str,
    publication: &'a str, original: Option<&'a str>) -> (out: [&'a str; 7])
    ensures
        out@[0]@ == match original { Some(error) => error@, None => ""@ },
        out@[1]@ == match original { Some(_) => "; "@, None => ""@ },
        out@[2]@ == "E_CACHE_ATTEMPT: terminal publication: "@,
        out@[3]@ == publication@,
        out@[4]@ == "; original "@,
        out@[5]@ == relative@,
        out@[6]@ == "/result.json"@,
{
    let (previous, separator) = match original {
        Some(error) => (error, "; "), None => ("", ""),
    };
    [previous, separator, "E_CACHE_ATTEMPT: terminal publication: ",
        publication, "; original ", relative, "/result.json"]
}

pub fn require_inputs<T>(inputs: Option<T>) -> (out: Result<T, String>)
    ensures match inputs {
        Some(rows) => out == Ok::<T, String>(rows),
        None => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: inputs"@,
    },
{
    match inputs {
        Some(rows) => Ok(rows),
        None => Err("E_CACHE_ATTEMPT: inputs".to_string()),
    }
}

/// Borrowed fields from one registered input, in native plan order.
pub struct CustodyInput<'a> {
    pub kind: Option<&'a str>,
    pub path: Option<&'a str>,
    pub digest: Option<&'a str>,
    pub owner: Option<&'a str>,
}

pub open spec fn needs_original(row: CustodyInput) -> bool {
    row.kind matches Some(kind) && kind@ == "command"@
}

pub fn has_originals(rows: &[CustodyInput]) -> (found: bool)
    ensures found == exists|i: int| 0 <= i < rows.len() && needs_original(rows@[i]),
{
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), forall|j: int| 0 <= j < i ==> !needs_original(rows@[j]),
        decreases rows.len() - i,
    {
        if same_attempt("command", rows[i].kind) { return true; }
        i += 1;
    }
    false
}

#[verifier::prophetic]
pub open spec fn custody_step<'a, F>(row: &CustodyInput<'a>, publish: bool, check: &F,
    before: Seq<&'a str>, after: Seq<&'a str>) -> bool
    where F: Fn(&CustodyInput<'a>, &'a str) -> Result<&'a str, String>,
{
    if needs_original(*row) {
        row.path matches Some(path) &&
        exists|selected: &'a str| #[trigger] before.push(selected) == after &&
            (if publish { selected == path } else { check.ensures((row, path), Ok(selected)) })
    } else { after == before }
}

#[verifier::prophetic]
pub open spec fn custody_prefix<'a, F>(rows: &[CustodyInput<'a>], publish: bool, check: &F,
    states: Seq<Seq<&'a str>>) -> bool
    where F: Fn(&CustodyInput<'a>, &'a str) -> Result<&'a str, String>,
{
    0 < states.len() <= rows.len() + 1 && states[0].len() == 0 &&
    forall|i: int| 0 <= i < states.len() - 1 ==>
        #[trigger] custody_step(&rows@[i], publish, check, states[i], states[i+1])
}

/// Publication needs every original in input order, including repetitions.
/// Validation checks each command before considering the next row.
pub fn command_paths<'a, F>(rows: &[CustodyInput<'a>], publish: bool, check: F)
    -> (out: Result<Vec<&'a str>, String>)
    where F: Fn(&CustodyInput<'a>, &'a str) -> Result<&'a str, String>,
    requires forall|row: &CustodyInput<'a>, path: &'a str| check.requires((row, path)),
    ensures exists|states: Seq<Seq<&'a str>>| #[trigger] custody_prefix(rows, publish, &check, states)
        && match out {
            Ok(paths) => states.len() == rows.len() + 1 && paths@ == states.last(),
            Err(e) => states.len() <= rows.len() && {
                let row = &rows@[states.len()-1];
                needs_original(*row) && match row.path {
                    None => e@ == if publish { "E_CACHE_ATTEMPT: original missing"@ }
                        else { "E_CACHE_ATTEMPT: missing process original"@ },
                    Some(path) => !publish && check.ensures((row, path), Err(e)),
                }
            },
        },
{
    let mut paths = Vec::new();
    let ghost mut states = seq![paths@];
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i+1, paths@ == states.last(),
            custody_prefix(rows, publish, &check, states),
            forall|row: &CustodyInput<'a>, path: &'a str| check.requires((row, path)),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        if same_attempt("command", row.kind) {
            let path = match row.path {
                None => return Err(if publish { "E_CACHE_ATTEMPT: original missing".to_string() }
                    else { "E_CACHE_ATTEMPT: missing process original".to_string() }),
                Some(path) => path,
            };
            let selected = if publish { path } else { check(row, path)? };
            paths.push(selected);
            assert(states[i as int].push(selected) == paths@);
        }
        proof {
            assert(custody_step(row, publish, &check, states[i as int], paths@));
            let prior = states;
            states = states.push(paths@);
            assert forall|j: int| 0 <= j < states.len()-1 implies
                #[trigger] custody_step(&rows@[j], publish, &check, states[j], states[j+1]) by {
                if j < i { assert(custody_step(&rows@[j], publish, &check, prior[j], prior[j+1])); }
            }
        }
        i += 1;
    }
    Ok(paths)
}

/// Both native parent lookups must succeed, and the directory must reside
/// under the registered store before opening an owner session.
pub fn original_directory<'a>(parents: Option<Option<(&'a str, bool)>>)
    -> (out: Result<&'a str, String>)
    ensures match parents {
        None => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original address"@,
        Some(None) => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original UTF-8"@,
        Some(Some((_, false))) => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original outside attempt"@,
        Some(Some((path, true))) => out == Ok::<&str, String>(path),
    },
{
    match parents {
        None => Err("E_CACHE_ATTEMPT: original address".to_string()),
        Some(None) => Err("E_CACHE_ATTEMPT: original UTF-8".to_string()),
        Some(Some((_, false))) => Err("E_CACHE_ATTEMPT: original outside attempt".to_string()),
        Some(Some((path, true))) => Ok(path),
    }
}

/// Check the process owner before reading the member. Forward the exact
/// identity and consumption reply within the caller's open session.
pub fn with_process_owner<L, C, U>(status: Result<Option<String>, String>, consume: C, use_it: U)
    -> (out: Result<(), String>)
    where C: FnOnce(&String) -> Result<L, String>, U: FnOnce(&String, L) -> Result<(), String>,
    requires forall|id: &String| consume.requires((id,)),
        forall|id: &String, lease: L| use_it.requires((id, lease)),
    ensures match status {
        Err(e) => out == Err::<(), String>(e),
        Ok(None) => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original identity missing"@,
        Ok(Some(id)) => exists|held: Result<L, String>| #[trigger] consume.ensures((&id,), held)
            && match held {
                Err(e) => out == Err::<(), String>(e),
                Ok(lease) => use_it.ensures((&id, lease), out),
            },
    },
{
    let id = match status? { None => return Err("E_CACHE_ATTEMPT: original identity missing".to_string()), Some(id) => id };
    let held = consume(&id);
    assert(consume.ensures((&id,), held));
    use_it(&id, held?)
}

/// Use one observation of the process bytes for the plan binding, sealed
/// membership and launch check. A successful launch alone is insufficient.
pub fn check_process<M, L>(row: &CustodyInput, owner: &str, bytes: Result<(String, u64), String>,
    member: M, launch: L) -> (out: Result<(), String>)
    where M: FnOnce(&String, u64) -> Result<bool, String>, L: FnOnce(&String) -> Result<(), String>,
    requires forall|hash: &String, size: u64| member.requires((hash, size)),
        forall|hash: &String| launch.requires((hash,)),
    ensures match bytes {
        Err(e) => out == Err::<(), String>(e),
        Ok((hash, size)) => if (row.digest matches Some(d) && d@ == hash@)
            && (row.owner matches Some(id) && id@ == owner@) {
            exists|sealed: Result<bool, String>| #[trigger] member.ensures((&hash, size), sealed)
                && match sealed {
                    Err(e) => out == Err::<(), String>(e),
                    Ok(false) => out matches Err(e) && e@ ==
                        "E_CACHE_ATTEMPT: process original is not sealed and bound"@,
                    Ok(true) => launch.ensures((&hash,), out),
                }
        } else { out matches Err(e) && e@ ==
            "E_CACHE_ATTEMPT: original digest or attempt identity differs"@ },
    },
{
    let (hash, size) = bytes?;
    if !same_attempt(&hash, row.digest) || !same_attempt(owner, row.owner) {
        return Err("E_CACHE_ATTEMPT: original digest or attempt identity differs".to_string());
    }
    let sealed = member(&hash, size);
    assert(member.ensures((&hash, size), sealed));
    if !sealed? {
        return Err("E_CACHE_ATTEMPT: process original is not sealed and bound".to_string());
    }
    launch(&hash)
}

/// Recheck the result before asking for its owner. Only a final consumer
/// may release a bound, terminal, sealed publication.
pub fn check_attempt<L, S, C, R>(bound: bool, terminal: bool, sealed: Result<bool, String>,
    release: bool, status: S, consume: C, retire: R) -> (out: Result<(), String>)
    where S: FnOnce() -> Result<Option<String>, String>, C: FnOnce(&String) -> Result<L, String>,
        R: FnOnce(L) -> Result<(), String>,
    requires status.requires(()), forall|id: &String| consume.requires((id,)),
        forall|lease: L| retire.requires((lease,)),
    ensures match sealed {
        Err(e) => out == Err::<(), String>(e),
        Ok(member) => if bound && terminal && member {
            exists|observed: Result<Option<String>, String>| #[trigger] status.ensures((), observed)
                && match observed {
                    Err(e) => out == Err::<(), String>(e),
                    Ok(None) => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original owner identity missing"@,
                    Ok(Some(id)) => exists|held: Result<L, String>| #[trigger] consume.ensures((&id,), held)
                        && match held {
                            Err(e) => out == Err::<(), String>(e),
                            Ok(lease) => if release { retire.ensures((lease,), out) }
                                else { out == Ok::<(), String>(()) },
                        },
                }
        } else { out matches Err(e) && e@ ==
            "E_CACHE_ATTEMPT: original plan publication differs or is unfinished"@ },
    },
{
    let sealed = sealed?;
    if !accept_original(bound, terminal, sealed) {
        return Err("E_CACHE_ATTEMPT: original plan publication differs or is unfinished".to_string());
    }
    let observed = status();
    assert(status.ensures((), observed));
    let id = match observed? {
        Some(id) => id,
        None => return Err("E_CACHE_ATTEMPT: original owner identity missing".to_string()),
    };
    let held = consume(&id);
    assert(consume.ensures((&id,), held));
    let lease = held?;
    if release_custody(bound, terminal, sealed, release) { retire(lease) } else { Ok(()) }
}

/// Only the first member of a run of identical attempt paths is consumed.
/// The host supplies all validated paths in the same byte order as BTreeSet.
pub open spec fn first_path(paths: &[&str], i: int) -> bool
    recommends 0 <= i < paths.len()
{
    i == 0 || paths@[i]@ != paths@[i-1]@
}

pub fn visit_attempts<F: Fn(&str, bool) -> Result<(), String>>(
    paths: &[&str], release: bool, visit: F,
) -> (out: Result<(), String>)
    requires forall|relative: &str| visit.requires((relative, release)),
    ensures match out {
        Ok(()) => forall|j: int| 0 <= j < paths.len() && #[trigger] first_path(paths, j) ==>
            exists|unit: ()| #[trigger] visit.ensures((paths@[j], release), Ok(unit)),
        Err(e) => exists|i: int| 0 <= i < paths.len() && first_path(paths, i)
            && #[trigger] visit.ensures((paths@[i], release), Err(e))
            && forall|j: int| 0 <= j < i && #[trigger] first_path(paths, j) ==>
                exists|unit: ()| #[trigger] visit.ensures((paths@[j], release), Ok(unit)),
    },
{
    let mut i = 0usize;
    while i < paths.len()
        invariant i <= paths.len(), forall|relative: &str| visit.requires((relative, release)),
            forall|j: int| 0 <= j < i && #[trigger] first_path(paths, j) ==>
                exists|unit: ()| #[trigger] visit.ensures((paths@[j], release), Ok(unit)),
        decreases paths.len() - i,
    {
        if i == 0 || !exec_same_text(paths[i], paths[i-1]) {
            let result = visit(paths[i], release);
            assert(visit.ensures((paths@[i as int], release), result));
            match result {
                Err(e) => {
                    assert(first_path(paths, i as int));
                    return Err(e);
                }
                Ok(_unit) => { assert(visit.ensures((paths@[i as int], release), Ok(_unit))); }
            }
        }
        i += 1;
    }
    Ok(())
}

/// Request digests and original addresses use complete text, including absence.
pub fn same_attempt(expected: &str, original: Option<&str>) -> (bound: bool)
    ensures bound == match original { Some(value) => expected@ == value@, None => false },
{
    match original { Some(value) => exec_same_text(expected, value), None => false }
}

pub fn accept_original(bound: bool, terminal: bool, sealed: bool) -> (accepted: bool)
    ensures accepted == (bound && terminal && sealed),
{ bound && terminal && sealed }

pub fn release_custody(bound: bool, terminal: bool, sealed: bool, consumer_finished: bool) -> (release: bool)
    ensures release == (bound && terminal && sealed && consumer_finished),
{ accept_original(bound, terminal, sealed) && consumer_finished }

/// A result can be replayed only for the exact request, after confirmed work.
pub fn replay_attempt(bound: bool, terminal: bool) -> (allowed: bool)
    ensures allowed == (bound && terminal),
{ bound && terminal }

/// A rooted address takes precedence. Only an enrolled, unrooted attempt needs a status lookup.
pub fn existing_attempt<T, E, A, R>(rooted: Result<Option<T>, E>, enrolled: A, status: R)
    -> (out: Result<Option<T>, E>)
    where A: FnOnce() -> Result<bool, E>, R: FnOnce() -> Result<Option<T>, E>,
    requires enrolled.requires(()), status.requires(()),
    ensures if rooted != Ok(None) { out == rooted } else {
        (out matches Err(e) && enrolled.ensures((), Err(e))) ||
        (enrolled.ensures((), Ok(false)) && out == Ok(None)) ||
        (enrolled.ensures((), Ok(true)) && status.ensures((), out))
    },
{
    match rooted? {
        Some(record) => Ok(Some(record)),
        None => if enrolled()? { status() } else { Ok(None) },
    }
}

/// The owner can wrap an earlier outcome. A present key, even a malformed one,
/// stops the lookup. At most eight original links belong to this protocol.
#[verifier::prophetic]
pub open spec fn request_node<'a, T, K, P>(node: &'a T, remaining: u8, key: K, parent: P, found: &'a T) -> bool
    where K: Fn(&'a T) -> bool, P: Fn(&'a T) -> Option<&'a T>,
    decreases remaining,
{
    if remaining == 0 {
        found == node
    } else {
        (key.ensures((node,), true) && found == node) ||
        (key.ensures((node,), false) && (
            (parent.ensures((node,), None) && found == node) ||
            exists|next: &'a T| #[trigger] parent.ensures((node,), Some(next)) &&
                request_node(next, (remaining - 1) as u8, key, parent, found)))
    }
}

fn request_declaration<'a, T, K, P>(node: &'a T, remaining: u8, key: &K, parent: &P)
    -> (found: &'a T)
    where K: Fn(&'a T) -> bool, P: Fn(&'a T) -> Option<&'a T>,
    requires forall|n: &'a T| key.requires((n,)), forall|n: &'a T| parent.requires((n,)),
    ensures request_node(node, remaining, *key, *parent, found),
    decreases remaining,
{
    proof { reveal_with_fuel(request_node, 1); }
    if remaining == 0 || key(node) { return node; }
    match parent(node) {
        None => node,
        Some(next) => request_declaration(next, remaining - 1, key, parent),
    }
}

/// Authenticate the retained address and request before reading the result.
/// Carry the same request digest into replay and any resumed publication.
pub fn read_attempt_result<T, D, R>(relative: &str, original: &str, declared: Option<&str>, digest: D, read: R)
    -> (out: Result<(String, T), String>)
    where D: FnOnce() -> Result<String, String>, R: FnOnce() -> Result<T, String>,
    requires digest.requires(()), read.requires(()),
    ensures if relative@ != original@ {
        out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original request differs; preserve "@ + relative@
    } else {
        exists|hash: Result<String, String>| #[trigger] digest.ensures((), hash) && match hash {
            Err(e) => out == Err::<(String, T), String>(e),
            Ok(key) => if declared.is_some() && declared.unwrap()@ == key@ {
                match out {
                    Ok((bound, value)) => bound == key && read.ensures((), Ok(value)),
                    Err(e) => read.ensures((), Err(e)),
                }
            } else {
                out matches Err(e) && e@ == "E_CACHE_ATTEMPT: original request differs; preserve "@ + relative@
            },
        }
    },
{
    if same_attempt(relative, Some(original)) {
        let hash = digest();
        assert(digest.ensures((), hash));
        let key = hash?;
        if same_attempt(key.as_str(), declared) {
            return Ok((key, read()?));
        }
    }
    Err("E_CACHE_ATTEMPT: original request differs; preserve ".to_owned().concat(relative))
}

/// When sealing, maintain once and decide whether to publish from the refreshed phase.
#[verifier::prophetic]
pub open spec fn replay_plan_result<S, M, R>(initial: S, phase: &str, relative: &str,
    maintain: M, status: R, out: (S, Result<bool, String>)) -> bool
    where M: FnOnce(S) -> (S, Result<(), String>),
          R: FnOnce(S) -> (S, Result<String, String>),
{
    if phase@ != "sealing"@ {
        out == (initial, Ok::<bool, String>(phase@ == "publishing"@))
    } else {
        exists|maintained: S, maintenance: Result<(), String>|
            #[trigger] maintain.ensures((initial,), (maintained, maintenance)) &&
            match maintenance {
                Err(e) => out == (maintained, Err::<bool, String>(e)),
                Ok(()) => exists|observed: S, observation: Result<String, String>|
                    #[trigger] status.ensures((maintained,), (observed, observation)) &&
                    out.0 == observed && match observation {
                        Err(e) => out.1 == Err::<bool, String>(e),
                        Ok(next) => if next@ == "sealing"@ {
                            out.1 matches Err(e) && e@ ==
                                "E_CACHE_ATTEMPT: original sealing unfinished; no redispatch; original "@ + relative@
                        } else { out.1 == Ok::<bool, String>(next@ == "publishing"@) },
                    },
            }
    }
}

fn replay_plan<S, M, R>(state: S, phase: &str, relative: &str, maintain: M, status: R)
    -> (out: (S, Result<bool, String>))
    where M: FnOnce(S) -> (S, Result<(), String>),
          R: FnOnce(S) -> (S, Result<String, String>),
    requires forall|s: S| maintain.requires((s,)), forall|s: S| status.requires((s,)),
    ensures replay_plan_result(state, phase, relative, maintain, status, out),
{
    let ghost initial = state;
    if !matches!(resume_phase(phase, false), ResumePhase::Maintain) {
        return (state, Ok(exec_same_text(phase, "publishing")));
    }
    let (state, result) = maintain(state);
    let ghost maintained = state;
    assert(maintain.ensures((initial,), (maintained, result)));
    if let Err(error) = result { return (state, Err(error)); }
    let (state, observation) = status(state);
    assert(status.ensures((maintained,), (state, observation)));
    match observation {
        Err(error) => (state, Err(error)),
        Ok(next) => match resume_phase(next.as_str(), true) {
            ResumePhase::Unfinished => (state, Err(
                "E_CACHE_ATTEMPT: original sealing unfinished; no redispatch; original ".to_owned().concat(relative))),
            ResumePhase::Publish => (state, Ok(true)),
            _ => (state, Ok(false)),
        },
    }
}

/// Publication and membership are different observations. Only a verified member
/// can be consumed. A failed probe has no plan reader and must release its root.
#[verifier::prophetic]
pub open spec fn replay_member_result<'a, S, T, V, C, L>(initial: S, relative: &str,
    plan: Option<&'a T>, null: bool, error: Option<&str>, verify: V, consume: C, release: L,
    out: (S, Result<&'a T, String>)) -> bool
    where V: FnOnce(S) -> (S, Result<bool, String>),
          C: FnOnce(S) -> (S, Result<(), String>),
          L: FnOnce(S) -> (S, Result<(), String>),
{
    exists|checked: S, valid: Result<bool, String>|
        #[trigger] verify.ensures((initial,), (checked, valid)) &&
        match valid {
            Err(e) => out == (checked, Err::<&T, String>(e)),
            Ok(false) => out.0 == checked && (out.1 matches Err(e) &&
                e@ == "E_CACHE_ATTEMPT: original publication unverified; preserve "@ + relative@),
            Ok(true) => exists|used: S, usage: Result<(), String>|
                #[trigger] consume.ensures((checked,), (used, usage)) &&
                match usage {
                    Err(e) => out == (used, Err::<&T, String>(e)),
                    Ok(()) => if error.is_none() {
                        out.0 == used && cache_result_replay(plan, null, error, out.1)
                    } else {
                        exists|released: S, result: Result<(), String>|
                            #[trigger] release.ensures((used,), (released, result)) &&
                            out.0 == released && match result {
                                Err(e) => out.1 == Err::<&T, String>(e),
                                Ok(()) => cache_result_replay(plan, null, error, out.1),
                            }
                    },
                },
        }
}

fn replay_member<'a, S, T, V, C, L>(state: S, relative: &str, plan: Option<&'a T>, null: bool,
    error: Option<&str>, verify: V, consume: C, release: L) -> (out: (S, Result<&'a T, String>))
    where V: FnOnce(S) -> (S, Result<bool, String>),
          C: FnOnce(S) -> (S, Result<(), String>),
          L: FnOnce(S) -> (S, Result<(), String>),
    requires forall|s: S| verify.requires((s,)), forall|s: S| consume.requires((s,)),
             forall|s: S| release.requires((s,)),
    ensures replay_member_result(state, relative, plan, null, error, verify, consume, release, out),
{
    let ghost initial = state;
    let (state, valid) = verify(state);
    let ghost checked = state;
    assert(verify.ensures((initial,), (checked, valid)));
    match valid {
        Err(e) => return (state, Err(e)),
        Ok(false) => return (state, Err(
            "E_CACHE_ATTEMPT: original publication unverified; preserve ".to_owned().concat(relative))),
        Ok(true) => (),
    }
    let (state, usage) = consume(state);
    let ghost used = state;
    assert(consume.ensures((checked,), (used, usage)));
    if let Err(e) = usage { return (state, Err(e)); }
    let state = if error.is_some() {
        let (state, result) = release(state);
        assert(release.ensures((used,), (state, result)));
        if let Err(e) = result { return (state, Err(e)); }
        state
    } else { state };
    (state, replay_cache_result(plan, null, error))
}

#[verifier::prophetic]
pub open spec fn replay_attempt_result<'a, S, T, M, R, P, V, C, L>(initial: S, relative: &str,
    bound: bool, terminal: bool, phase: &str, plan: Option<&'a T>, null: bool, error: Option<&str>,
    maintain: M, status: R, publish: P, verify: V, consume: C, release: L,
    out: (S, Result<&'a T, String>)) -> bool
    where M: FnOnce(S) -> (S, Result<(), String>),
          R: FnOnce(S) -> (S, Result<String, String>),
          P: FnOnce(S) -> (S, Result<bool, String>),
          V: FnOnce(S) -> (S, Result<bool, String>),
          C: FnOnce(S) -> (S, Result<(), String>),
          L: FnOnce(S) -> (S, Result<(), String>),
{
    if !bound || !terminal {
        out.0 == initial && (out.1 matches Err(e) &&
            e@ == "E_CACHE_ATTEMPT: original result unknown or unbound; no redispatch; original "@ + relative@)
    } else {
        exists|prepared: S, route: Result<bool, String>|
            #[trigger] replay_plan_result(initial, phase, relative, maintain, status, (prepared, route)) &&
            match route {
                Err(e) => out == (prepared, Err::<&T, String>(e)),
                Ok(false) => replay_member_result(prepared, relative, plan, null, error, verify, consume, release, out),
                Ok(true) => exists|published: S, result: Result<bool, String>|
                    #[trigger] publish.ensures((prepared,), (published, result)) &&
                    match result {
                        Err(e) => out == (published, Err::<&T, String>(e)),
                        Ok(false) => out.0 == published && (out.1 matches Err(e) &&
                            e@ == "E_CACHE_ATTEMPT: unfinished publication unavailable"@),
                        Ok(true) => replay_member_result(published, relative, plan, null, error, verify, consume, release, out),
                    },
            }
    }
}

/// Replay only the retained terminal result. No stage has a probe dispatch capability.
pub fn replay_cache_attempt<'a, S, T, M, R, P, V, C, L>(state: S, relative: &str,
    bound: bool, terminal: bool, phase: &str, plan: Option<&'a T>, null: bool, error: Option<&str>,
    maintain: M, status: R, publish: P, verify: V, consume: C, release: L)
    -> (out: (S, Result<&'a T, String>))
    where M: FnOnce(S) -> (S, Result<(), String>),
          R: FnOnce(S) -> (S, Result<String, String>),
          P: FnOnce(S) -> (S, Result<bool, String>),
          V: FnOnce(S) -> (S, Result<bool, String>),
          C: FnOnce(S) -> (S, Result<(), String>),
          L: FnOnce(S) -> (S, Result<(), String>),
    requires forall|s: S| maintain.requires((s,)), forall|s: S| status.requires((s,)),
             forall|s: S| publish.requires((s,)), forall|s: S| verify.requires((s,)),
             forall|s: S| consume.requires((s,)), forall|s: S| release.requires((s,)),
    ensures replay_attempt_result(state, relative, bound, terminal, phase, plan, null, error,
        maintain, status, publish, verify, consume, release, out),
{
    if !replay_attempt(bound, terminal) {
        return (state, Err(
            "E_CACHE_ATTEMPT: original result unknown or unbound; no redispatch; original ".to_owned().concat(relative)));
    }
    let ghost initial = state;
    let (state, route) = replay_plan(state, phase, relative, maintain, status);
    let ghost prepared = state;
    assert(replay_plan_result(initial, phase, relative, maintain, status, (prepared, route)));
    let state = match route {
        Err(e) => return (state, Err(e)),
        Ok(false) => state,
        Ok(true) => {
            let (state, result) = publish(state);
            assert(publish.ensures((prepared,), (state, result)));
            match result {
                Err(e) => return (state, Err(e)),
                Ok(false) => return (state, Err("E_CACHE_ATTEMPT: unfinished publication unavailable".to_string())),
                Ok(true) => state,
            }
        },
    };
    replay_member(state, relative, plan, null, error, verify, consume, release)
}

/// A process receipt alone does not establish joined, matched terminal work.
/// Engine errors do not erase an actually joined tree or establish a missing join.
pub fn confirmed_probe(launch_matches: bool, exit_code: i32, exit_signal: Option<i32>, owned_work_joined: bool) -> (terminal: bool)
    ensures terminal == (launch_matches && (exit_code >= 0 || exit_signal.is_some()) && owned_work_joined),
{ launch_matches && (exit_code >= 0 || exit_signal.is_some()) && owned_work_joined }

#[verifier::prophetic]
pub open spec fn attempt_inventory_result<S, I, P, C>(
    initial: S, adoption: Result<Option<I>, String>, probe: P, plan: C,
    out: (S, Result<I, String>),
) -> bool
    where P: FnOnce(S, &I) -> (S, bool),
        C: FnOnce(S, &I) -> (S, bool),
{
    match adoption {
        Err(error) => out == (initial, Err::<I, String>(error)),
        Ok(None) => out.0 == initial && match out.1 {
            Err(error) => error@ ==
                "E_CACHE_ATTEMPT: host must adopt retention/v2 for cache probe originals"@,
            _ => false,
        },
        Ok(Some(inventory)) => exists|probed: S, present: bool|
            #[trigger] probe.ensures((initial, &inventory), (probed, present))
            && if !present {
                out.0 == probed && match out.1 {
                    Err(error) => error@ ==
                        "E_CACHE_ATTEMPT: adopted policy requires cache-probe-attempt and cache-plan terminal_limits"@,
                    _ => false,
                }
            } else {
                exists|planned: S, present: bool|
                    #[trigger] plan.ensures((probed, &inventory), (planned, present))
                    && out.0 == planned && if present {
                        out.1 == Ok::<I, String>(inventory)
                    } else {
                        match out.1 {
                            Err(error) => error@ ==
                                "E_CACHE_ATTEMPT: adopted policy requires cache-probe-attempt and cache-plan terminal_limits"@,
                            _ => false,
                        }
                    }
            },
    }
}

/// 库存采用与两类终态额度按原短路顺序准入；成功交回同一库存。
pub fn admit_attempt_inventory<S, I, P, C>(
    state: S, adoption: Result<Option<I>, String>, probe: P, plan: C,
) -> (out: (S, Result<I, String>))
    where P: FnOnce(S, &I) -> (S, bool),
        C: FnOnce(S, &I) -> (S, bool),
    requires forall|state: S, inventory: &I| probe.requires((state, inventory)),
        forall|state: S, inventory: &I| plan.requires((state, inventory)),
    ensures attempt_inventory_result(state, adoption, probe, plan, out),
{
    let inventory = match adoption {
        Err(error) => return (state, Err(error)),
        Ok(None) => return (state, Err(
            "E_CACHE_ATTEMPT: host must adopt retention/v2 for cache probe originals".to_string())),
        Ok(Some(inventory)) => inventory,
    };
    let ghost initial = state;
    let (state, present) = probe(state, &inventory);
    let ghost probed = state;
    let ghost probe_present = present;
    assert(probe.ensures((initial, &inventory), (probed, probe_present)));
    if !present {
        return (state, Err(
            "E_CACHE_ATTEMPT: adopted policy requires cache-probe-attempt and cache-plan terminal_limits".to_string()));
    }
    let (state, present) = plan(state, &inventory);
    assert(plan.ensures((probed, &inventory), (state, present)));
    if !present {
        return (state, Err(
            "E_CACHE_ATTEMPT: adopted policy requires cache-probe-attempt and cache-plan terminal_limits".to_string()));
    }
    (state, Ok(inventory))
}

#[verifier::prophetic]
pub open spec fn cache_plan_release_result<S, I, L, A, C, O, U, R>(
    initial: S, has_originals: bool, adopt: A, confirm: C, owner: O,
    consume: U, release: R, out: (S, Result<(), String>),
) -> bool
    where A: FnOnce(S) -> (S, Result<I, String>),
        C: FnOnce(S, &I) -> (S, Result<bool, String>),
        O: FnOnce(S, &I) -> (S, Result<Option<String>, String>),
        U: FnOnce(S, &I, &String) -> (S, Result<L, String>),
        R: FnOnce(S, &I, &String, L) -> (S, Result<(), String>),
{
    if !has_originals {
        out == (initial, Ok::<(), String>(()))
    } else {
        exists|adopted: S, adoption: Result<I, String>|
            #[trigger] adopt.ensures((initial,), (adopted, adoption))
            && match adoption {
                Err(error) => out == (adopted, Err::<(), String>(error)),
                Ok(inventory) => exists|confirmed: S, confirmation: Result<bool, String>|
                    #[trigger] confirm.ensures((adopted, &inventory), (confirmed, confirmation))
                    && match confirmation {
                        Err(error) => out == (confirmed, Err::<(), String>(error)),
                        Ok(false) => out.0 == confirmed && match out.1 {
                            Err(error) => error@ ==
                                "E_CACHE_ATTEMPT: consumer plan publication not bound"@,
                            _ => false,
                        },
                        Ok(true) => exists|observed: S, observation: Result<Option<String>, String>|
                            #[trigger] owner.ensures((confirmed, &inventory), (observed, observation))
                            && match observation {
                                Err(error) => out == (observed, Err::<(), String>(error)),
                                Ok(None) => out.0 == observed && match out.1 {
                                    Err(error) => error@ == "E_CACHE_ATTEMPT: plan owner missing"@,
                                    _ => false,
                                },
                                Ok(Some(id)) => exists|consumed: S, consumption: Result<L, String>|
                                    #[trigger] consume.ensures((observed, &inventory, &id), (consumed, consumption))
                                    && match consumption {
                                        Err(error) => out == (consumed, Err::<(), String>(error)),
                                        Ok(lease) => release.ensures((consumed, &inventory, &id, lease), out),
                                    },
                            },
                    },
            }
    }
}

/// 只在确认同一原件、取得当前所有者及其读取租约后释放引用；首错不丢失。
pub fn release_cache_plan<S, I, L, A, C, O, U, R>(
    state: S, has_originals: bool, adopt: A, confirm: C, owner: O, consume: U, release: R,
) -> (out: (S, Result<(), String>))
    where A: FnOnce(S) -> (S, Result<I, String>),
        C: FnOnce(S, &I) -> (S, Result<bool, String>),
        O: FnOnce(S, &I) -> (S, Result<Option<String>, String>),
        U: FnOnce(S, &I, &String) -> (S, Result<L, String>),
        R: FnOnce(S, &I, &String, L) -> (S, Result<(), String>),
    requires forall|state: S| adopt.requires((state,)),
        forall|state: S, inventory: &I| confirm.requires((state, inventory)),
        forall|state: S, inventory: &I| owner.requires((state, inventory)),
        forall|state: S, inventory: &I, id: &String| consume.requires((state, inventory, id)),
        forall|state: S, inventory: &I, id: &String, lease: L|
            release.requires((state, inventory, id, lease)),
    ensures cache_plan_release_result(state, has_originals, adopt, confirm, owner,
        consume, release, out),
{
    if !has_originals { return (state, Ok(())); }
    let ghost initial = state;
    let (state, adoption) = adopt(state);
    let ghost adopted = state;
    let ghost adoption_result = adoption;
    assert(adopt.ensures((initial,), (adopted, adoption_result)));
    let inventory = match adoption {
        Err(error) => return (state, Err(error)), Ok(inventory) => inventory,
    };
    let (state, confirmation) = confirm(state, &inventory);
    let ghost confirmed = state;
    let ghost confirmation_result = confirmation;
    assert(confirm.ensures((adopted, &inventory), (confirmed, confirmation_result)));
    match confirmation {
        Err(error) => return (state, Err(error)),
        Ok(false) => return (state, Err(
            "E_CACHE_ATTEMPT: consumer plan publication not bound".to_string())),
        Ok(true) => (),
    }
    let (state, observation) = owner(state, &inventory);
    let ghost observed = state;
    let ghost owner_result = observation;
    assert(owner.ensures((confirmed, &inventory), (observed, owner_result)));
    let id = match observation {
        Err(error) => return (state, Err(error)),
        Ok(None) => return (state, Err("E_CACHE_ATTEMPT: plan owner missing".to_string())),
        Ok(Some(id)) => id,
    };
    let (state, consumption) = consume(state, &inventory, &id);
    let ghost consumed = state;
    let ghost consumption_result = consumption;
    assert(consume.ensures((observed, &inventory, &id), (consumed, consumption_result)));
    let lease = match consumption {
        Err(error) => return (state, Err(error)), Ok(lease) => lease,
    };
    let out = release(state, &inventory, &id, lease);
    assert(release.ensures((consumed, &inventory, &id, lease), out));
    out
}

#[verifier::prophetic]
pub open spec fn cache_plan_publication_result<S, T, I, V, E, P, A, C, B>(
    initial: S, has_originals: bool, validate: V, encode: E, publish: P,
    adopt: A, confirm: C, bind: B, out: (S, Result<bool, String>),
) -> bool
    where V: FnOnce(S) -> (S, Result<(), String>),
        E: FnOnce(S) -> (S, Result<T, String>),
        P: FnOnce(S, &T) -> (S, Result<bool, String>),
        A: FnOnce(S) -> (S, Result<I, String>),
        C: FnOnce(S, &I, &T) -> (S, Result<bool, String>),
        B: FnOnce(S, I) -> (S, Result<(), String>),
{
    if !has_originals {
        out == (initial, Ok::<bool, String>(false))
    } else {
        exists|validated: S, validation: Result<(), String>|
            #[trigger] validate.ensures((initial,), (validated, validation))
            && match validation {
                Err(error) => out == (validated, Err::<bool, String>(error)),
                Ok(()) => exists|encoded: S, encoding: Result<T, String>|
                    #[trigger] encode.ensures((validated,), (encoded, encoding))
                    && match encoding {
                        Err(error) => out == (encoded, Err::<bool, String>(error)),
                        Ok(raw) => exists|published: S, publication: Result<bool, String>|
                            #[trigger] publish.ensures((encoded, &raw), (published, publication))
                            && match publication {
                                Err(error) => out == (published, Err::<bool, String>(error)),
                                Ok(false) => out.0 == published && match out.1 {
                                    Err(error) => error@ ==
                                        "E_CACHE_ATTEMPT: cache-plan scope must be adopted"@,
                                    _ => false,
                                },
                                Ok(true) => exists|adopted: S, adoption: Result<I, String>|
                                    #[trigger] adopt.ensures((published,), (adopted, adoption))
                                    && match adoption {
                                        Err(error) => out == (adopted, Err::<bool, String>(error)),
                                        Ok(inventory) => exists|confirmed: S, confirmation: Result<bool, String>|
                                            #[trigger] confirm.ensures((adopted, &inventory, &raw),
                                                (confirmed, confirmation))
                                            && match confirmation {
                                                Err(error) => out == (confirmed, Err::<bool, String>(error)),
                                                Ok(false) => out.0 == confirmed && match out.1 {
                                                    Err(error) => error@ ==
                                                        "E_CACHE_ATTEMPT: plan publication unfinished; original attempt retained; no redispatch"@,
                                                    _ => false,
                                                },
                                                Ok(true) => exists|bound: S, binding: Result<(), String>|
                                                    #[trigger] bind.ensures((confirmed, inventory), (bound, binding))
                                                    && out.0 == bound && match binding {
                                                        Err(error) => out.1 == Err::<bool, String>(error),
                                                        Ok(()) => out.1 == Ok::<bool, String>(true),
                                                    },
                                            },
                                    },
                            },
                    },
            }
    }
}

/// 原件资格、编码、发布、采用、确认和依赖绑定按原顺序执行；首错保留原状态及全文。
pub fn publish_cache_plan<S, T, I, V, E, P, A, C, B>(
    state: S, has_originals: bool, validate: V, encode: E, publish: P,
    adopt: A, confirm: C, bind: B,
) -> (out: (S, Result<bool, String>))
    where V: FnOnce(S) -> (S, Result<(), String>),
        E: FnOnce(S) -> (S, Result<T, String>),
        P: FnOnce(S, &T) -> (S, Result<bool, String>),
        A: FnOnce(S) -> (S, Result<I, String>),
        C: FnOnce(S, &I, &T) -> (S, Result<bool, String>),
        B: FnOnce(S, I) -> (S, Result<(), String>),
    requires forall|state: S| validate.requires((state,)),
        forall|state: S| encode.requires((state,)),
        forall|state: S, raw: &T| publish.requires((state, raw)),
        forall|state: S| adopt.requires((state,)),
        forall|state: S, inventory: &I, raw: &T| confirm.requires((state, inventory, raw)),
        forall|state: S, inventory: I| bind.requires((state, inventory)),
    ensures cache_plan_publication_result(state, has_originals,
        validate, encode, publish, adopt, confirm, bind, out),
{
    if !has_originals { return (state, Ok(false)); }
    let ghost initial = state;
    let (state, validation) = validate(state);
    let ghost validated = state;
    let ghost validation_result = validation;
    assert(validate.ensures((initial,), (validated, validation_result)));
    match validation { Err(error) => return (state, Err(error)), Ok(()) => (), }
    let (state, encoding) = encode(state);
    let ghost encoded = state;
    let ghost encoding_result = encoding;
    assert(encode.ensures((validated,), (encoded, encoding_result)));
    let raw = match encoding { Err(error) => return (state, Err(error)), Ok(raw) => raw, };
    let (state, publication) = publish(state, &raw);
    let ghost published = state;
    let ghost publication_result = publication;
    assert(publish.ensures((encoded, &raw), (published, publication_result)));
    match publication {
        Err(error) => return (state, Err(error)),
        Ok(false) => return (state, Err("E_CACHE_ATTEMPT: cache-plan scope must be adopted".to_string())),
        Ok(true) => (),
    }
    let (state, adoption) = adopt(state);
    let ghost adopted = state;
    let ghost adoption_result = adoption;
    assert(adopt.ensures((published,), (adopted, adoption_result)));
    let inventory = match adoption {
        Err(error) => return (state, Err(error)), Ok(inventory) => inventory,
    };
    let (state, confirmation) = confirm(state, &inventory, &raw);
    let ghost confirmed = state;
    let ghost confirmation_result = confirmation;
    assert(confirm.ensures((adopted, &inventory, &raw), (confirmed, confirmation_result)));
    match confirmation {
        Err(error) => return (state, Err(error)),
        Ok(false) => return (state, Err(
            "E_CACHE_ATTEMPT: plan publication unfinished; original attempt retained; no redispatch".to_string())),
        Ok(true) => (),
    }
    let (state, binding) = bind(state, inventory);
    assert(bind.ensures((confirmed, inventory), (state, binding)));
    (state, match binding { Err(error) => Err(error), Ok(()) => Ok(true), })
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{Attempt, prepare, publish_plan, release_plan, validate};

// JSON, filesystem and retention capabilities are the explicit IO boundary.
// The strict root compiles and proves the same judgments used below; it does
// not claim a proof of the transaction's IO or process engine.
#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super as decision;
    use crate::{decode, digest, no_symlink_parents, sha256};

    use crate::retention::{Inventory, Publication, identity, unique_path};
    use serde_json::{Value, json};
    use std::{
        cell::Cell,
        fs,
        path::{Path, PathBuf},
        time::{SystemTime, UNIX_EPOCH},
    };

    const PRODUCER: &str = "cache-probe-attempt";
    const STORE: &str = ".chrono-harness/state/cache-probes";

    // verus-boundary 332cfa476e22e5e4056e1b2ef0785ce86349555be9289fab62cc8cfb15ff1369 Read adopted retention policies and producer limits for admit_attempt_inventory.
    fn inventory(root: &Path) -> Result<Inventory, String> {
        decision::admit_attempt_inventory(
            (),
            Inventory::adopted(root),
            |(), state: &Inventory| ((), state.has_terminal_limits(PRODUCER)),
            |(), state: &Inventory| ((), state.has_terminal_limits("cache-plan")),
        )
        .1
    }
    // verus-boundary c35d52248cbbe3d46fea989973ed7c3de254a76dea8343b1c05b5f3167f3d9cf Read the native clock and convert the Unix duration to the receipt's integer timestamp.
    fn timestamp() -> Result<u64, String> {
        Ok(SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs())
    }

    pub(crate) struct Attempt {
        pub directory: PathBuf,
        pub relative: String,
        pub publication: Publication,
        pub unknown: Cell<bool>,
    }
    impl Attempt {
        // verus-boundary d7e2f7d88caab7dc9671c0012d58ca4e41ac24ee222ac72b89a3bde125d16f5e Supply JSON, file writes, links and sync operations to record_cache_attempt.
        pub fn record(&self, path: &Path, value: &Value) -> Result<(), String> {
            decision::record_cache_attempt(
                (),
                |()| ((), serde_json::to_vec(value).map_err(|e| e.to_string())),
                |(), raw| {
                    let temporary = path.with_extension("json.writing");
                    // write_file already synchronizes the original bytes.
                    let written = self
                        .publication
                        .write_file(&temporary, raw)
                        .map(|()| temporary);
                    ((), written)
                },
                |(), temporary| {
                    (
                        (),
                        fs::hard_link(temporary, path).map_err(|e| e.to_string()),
                    )
                },
                |(), temporary| ((), fs::remove_file(temporary).map_err(|e| e.to_string())),
                |()| ((), path.parent()),
                |(), parent| ((), fs::File::open(parent).map_err(|e| e.to_string())),
                |(), file| {
                    let synced = file.sync_all();
                    drop(file);
                    ((), synced.map_err(|e| e.to_string()))
                },
            )
            .1
        }
    }

    /// An explicit plan-output names the exact attempt. Calls without an output
    /// allocate independent attempts, including callers of the public Rust API.
    // verus-boundary d2749e95fb38aeff9f01b89ef27ad3e3916a984f6e8930be0528c7ff1ce5a196 Enumerate caches for direct_plan and cache_requires_probe. Supply owner records and host IO to existing_attempt, attempt_route, read_attempt_result, replay, start_cache_attempt and finalize_cache_attempt.
    pub(crate) fn prepare(
        root: &Path,
        c: &crate::Config,
        consumer: &str,
        output: Option<&str>,
    ) -> Result<Value, String> {
        crate::validate(c)?;
        crate::name(consumer)?;
        if let Some(plan) = decision::direct_plan(
            &c.caches.values().collect::<Vec<_>>(),
            |cache| {
                decision::cache_requires_probe(
                    crate::for_consumer(&cache.consumers, consumer),
                    &cache.compatibility_inputs,
                    &cache.source_inputs,
                    |id| matches!(c.inputs[id], crate::Input::Command { .. }),
                )
            },
            || crate::prepare_inputs(root, c, consumer, None, None),
        ) {
            return plan;
        }
        let began = std::time::Instant::now();
        let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let store = no_symlink_parents(&root, STORE)?;
        fs::create_dir_all(&store).map_err(|e| e.to_string())?;
        let directory = decision::attempt_directory(
            output,
            |name| store.join(format!("plan-{}", sha256(name.as_bytes()))),
            || unique_path(&store),
        )?;
        let relative = directory
            .strip_prefix(&root)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("E_CACHE_ATTEMPT: UTF-8 path")?
            .to_owned();
        let span = tracing::debug_span!("cache_attempt", attempt = relative);
        let _entered = span.enter();
        let role = format!("cache-plan:{}", sha256(relative.as_bytes()));
        let request = json!({"host":root,"host_identity":identity(&root)?,"attempt":relative,
        "consumer":consumer,"registration":c,"plan_output":output});
        let state = inventory(&root)?;
        let existing = decision::existing_attempt(
            state.rooted_original(PRODUCER, &role),
            || state.enrolled(&relative),
            || {
                let status = state.producer_status(PRODUCER, &relative)?;
                Ok(status["records"]
                    .as_array()
                    .and_then(|rows| rows.first())
                    .map(|record| {
                        (
                            record["id"].as_str().unwrap_or_default().to_owned(),
                            relative.clone(),
                            record["phase"].as_str().unwrap_or_default().to_owned(),
                            record["outcome"].clone(),
                        )
                    }))
            },
        );
        let fresh = match decision::attempt_route(existing, || {
            decision::fresh_attempt(state.enrolled(&relative), || directory.exists())
        })? {
            decision::AttemptRoute::Fresh(fresh) => fresh,
            decision::AttemptRoute::Replay((id, original, phase, retained)) => {
                let declared = decision::request_declaration(
                    &retained,
                    8,
                    &|node: &Value| node.get("request_sha256").is_some(),
                    &|node: &Value| node.get("original"),
                );
                let (request_sha256, raw) = decision::read_attempt_result(
                    &relative,
                    &original,
                    declared["request_sha256"].as_str(),
                    || digest(&request),
                    || {
                        fs::read(directory.join("result.json")).map_err(|e| {
                            format!("E_CACHE_ATTEMPT: unknown original result ({e}); no redispatch; original {relative}")
                        })
                    },
                )?;
                let result: Value = decode(&raw)?;
                return replay(
                    &state,
                    &root,
                    &relative,
                    &role,
                    &id,
                    &phase,
                    &request_sha256,
                    &result,
                    &raw,
                );
            }
        };
        // Retired/unrooted addresses cannot be used to repeat the same attempt.
        let (attempt, request_sha256, terminal, result, updated) = decision::start_cache_attempt(
            &relative,
            fresh,
            || {
                tracing::debug!(
                    event_id = "cache.attempt.admitted",
                    elapsed_seconds = began.elapsed().as_secs_f64(),
                    "new probe attempt admission returned"
                );
                digest(&request)
            },
            timestamp,
            |hash| {
                let publication = state.plan_rooted(
                    PRODUCER,
                    &relative,
                    json!({"request_sha256":hash,"intent":"intent.json","completion":"not-established"}),
                    &role,
                )?;
                tracing::debug!(
                    event_id = "cache.attempt.materialized",
                    elapsed_seconds = began.elapsed().as_secs_f64(),
                    "new probe attempt materialization returned"
                );
                Ok(Attempt {
                    directory,
                    relative: relative.clone(),
                    publication,
                    unknown: Cell::new(false),
                })
            },
            |attempt, hash, time| {
                let intent = json!({"schema":"chrono-cache-attempt/v1","request":request,
                    "request_sha256":hash,"updated":time,
                    "task_identity":null,"result":null,"completion":"unknown",
                    "wait":"original process engine joins its owned work; missing result cannot be reacquired by redispatch",
                    "consumer_role":role});
                let written = attempt.record(&attempt.directory.join("intent.json"), &intent);
                (attempt, written)
            },
            |attempt| {
                let result = crate::prepare_inputs(&root, c, consumer, None, Some(&attempt));
                tracing::debug!(
                    event_id = "cache.attempt.inputs_returned",
                    elapsed_seconds = began.elapsed().as_secs_f64(),
                    succeeded = result.is_ok(),
                    "cache input preparation returned"
                );
                let unknown = attempt.unknown.get();
                (attempt, unknown, result)
            },
            timestamp,
        )?;
        let receipt = json!({"schema":"chrono-cache-attempt-result/v1","request_sha256":request_sha256,
            "updated":updated,"terminal":terminal,"plan":result.as_ref().ok(),"error":result.as_ref().err()});
        decision::finalize_cache_attempt(
            attempt,
            terminal,
            result,
            |attempt, _result| {
                let recorded = attempt
                    .record(&attempt.directory.join("result.json"), &receipt)
                    .inspect(|_| {
                        tracing::debug!(
                            event_id = "cache.attempt.result_recorded",
                            elapsed_seconds = began.elapsed().as_secs_f64(),
                            terminal,
                            "original attempt result was recorded"
                        );
                    });
                (attempt, recorded)
            },
            |attempt| (attempt, Ok(request_sha256)),
            |attempt, request_sha256| {
                (
                    (),
                    attempt
                        .publication
                        .complete_sealed(json!({"request_sha256":request_sha256,
                        "result":"result.json","completion":"confirmed"}))
                        .inspect(|_| {
                            tracing::debug!(
                                event_id = "cache.attempt.sealed",
                                elapsed_seconds = began.elapsed().as_secs_f64(),
                                "terminal attempt sealing returned"
                            );
                        }),
                )
            },
            |()| ((), inventory(&root).and_then(|state| state.release(&role))),
        )
        .1
        .map_err(|error| decision::cache_attempt_failure_fragments(&relative, &error).concat())
    }
    // verus-boundary 8ca4d7465e9171877f25e1afabacfb073978db81e94683df2553af027e69788c Render cache_publication_error_fragments for the host diagnostic.
    fn publication_error(relative: &str, publication: &str, original: Option<&str>) -> String {
        decision::cache_publication_error_fragments(relative, publication, original).concat()
    }
    // verus-boundary 74b1a0e2f7509dc515f5fc815d5e26edcd3b052ee31f1621b47557bb07a60fb4 Supply replay_cache_attempt with the exact request and result bytes, phase observations, retention operations and native diagnostics.
    fn replay(
        state: &Inventory,
        root: &Path,
        relative: &str,
        role: &str,
        id: &String,
        phase: &str,
        request_sha256: &str,
        result: &Value,
        raw: &[u8],
    ) -> Result<Value, String> {
        let error = result["error"].as_str();
        decision::replay_cache_attempt(
            state,
            relative,
            decision::same_attempt(request_sha256, result["request_sha256"].as_str()),
            result["terminal"] == true,
            phase,
            result.get("plan"),
            result["plan"].is_null(),
            error,
            |s| (s, s.maintain_originals(std::slice::from_ref(id)).map(|_| ())),
            |s| {
                let status = s.producer_status(PRODUCER, relative).map(|value| {
                    value["records"][0]["phase"].as_str().unwrap_or_default().to_owned()
                });
                (s, status)
            },
            |s| {
                let resumed = inventory(root).and_then(|owner| {
                    owner.resume(PRODUCER, relative, json!({
                        "request_sha256":request_sha256,"result":"result.json","completion":"confirmed"
                    })).map_err(|e| publication_error(relative, &e, error))
                });
                (s, resumed)
            },
            |s| {
                let verified = inventory(root).and_then(|owner| {
                    owner.published_tree_member(
                        PRODUCER, relative, &format!("{relative}/result.json"), &sha256(raw),
                        raw.len() as u64,
                    )
                });
                (s, verified)
            },
            |s| (s, s.consume(id)),
            |s| (s, inventory(root).and_then(|owner| owner.release(role))),
        )
        .1
        .cloned()
    }

    // verus-boundary c4905cde267281b35dd818f78ef8f18a52f93599db2836a85fdfa9429dac817c Project ordered JSON declarations and optional original fields for require_inputs, command_paths and has_originals.
    fn custody_inputs(plan: &Value) -> Result<Vec<decision::CustodyInput<'_>>, String> {
        let inputs = decision::require_inputs(plan["inputs"].as_object())?;
        Ok(inputs
            .values()
            .map(|input| decision::CustodyInput {
                kind: input["declaration"]["kind"].as_str(),
                path: input["original"]["path"].as_str(),
                digest: input["original"]["sha256"].as_str(),
                owner: input["original"]["attempt_id"].as_str(),
            })
            .collect())
    }

    /// Derive custody only from current command originals and verify the unchanged
    /// original plan. Recovery and seal never execute the command again.
    // verus-boundary 33b176d3890f7348a87fcf6218696a5222eff184d6b99d860bd009550594c535 Supply native paths, receipt bytes, status and owner calls to command_paths, original_directory, with_process_owner, check_process and check_attempt. Sort validated directories for visit_attempts.
    pub(crate) fn validate(root: &Path, plan: &Value, release: bool) -> Result<(), String> {
        let rows = custody_inputs(plan)?;
        let mut attempts = decision::command_paths(&rows, false, |input, original| {
            let parents = Path::new(original)
                .parent()
                .and_then(Path::parent)
                .map(|directory| {
                    directory
                        .to_str()
                        .map(|name| (name, name.starts_with(&format!("{STORE}/"))))
                });
            let relative = decision::original_directory(parents)?;
            let state = inventory(root)?;
            decision::with_process_owner(
                state
                    .producer_status(PRODUCER, relative)
                    .map(|status| status["records"][0]["id"].as_str().map(str::to_owned)),
                |id| state.consume(id),
                |id, _lease| {
                    let bytes = fs::read(no_symlink_parents(root, original)?)
                        .map(|raw| (sha256(&raw), raw.len() as u64))
                        .map_err(|e| e.to_string());
                    decision::check_process(
                        input,
                        id,
                        bytes,
                        |digest, length| {
                            state
                                .published_tree_member(PRODUCER, relative, original, digest, length)
                        },
                        |digest| state.session.launch(Path::new(original), digest),
                    )
                },
            )?;
            Ok(relative)
        })?;
        attempts.sort_unstable();
        decision::visit_attempts(&attempts, release, |relative, final_consumer| {
            let state = inventory(root)?;
            let result_path = format!("{relative}/result.json");
            let raw =
                fs::read(no_symlink_parents(root, &result_path)?).map_err(|e| e.to_string())?;
            let result: Value = decode(&raw)?;
            decision::check_attempt(
                result["plan"] == *plan,
                result["terminal"] == true,
                state.published_tree_member(
                    PRODUCER,
                    relative,
                    &result_path,
                    &sha256(&raw),
                    raw.len() as u64,
                ),
                final_consumer,
                || {
                    state
                        .producer_status(PRODUCER, relative)
                        .map(|status| status["records"][0]["id"].as_str().map(str::to_owned))
                },
                |id| state.consume(id),
                |_lease| state.release(&format!("cache-plan:{}", sha256(relative.as_bytes()))),
            )
        })
    }

    /// Publish the existing external plan slot through the same retention owner.
    /// Its pending handoff root protects the attempt dependency until seal returns.
    // verus-boundary da6d2f0b0441fa2fec16f814798a26a0f86916cc614439e513914aed2ae10d6c Supply command_paths in plan order, serialize the plan and submit the confirmed original and dependency requests for publish_cache_plan.
    pub(crate) fn publish_plan(root: &Path, path: &str, plan: &Value) -> Result<bool, String> {
        let rows = custody_inputs(plan)?;
        let originals = decision::command_paths(&rows, true, |_, path| Ok(path))?;
        let began = std::time::Instant::now();
        decision::publish_cache_plan(
            originals.as_slice(),
            !originals.is_empty(),
            |paths| {
                let result = validate(root, plan, false).inspect(|_| {
                    tracing::debug!(
                        event_id = "cache.plan.originals_validated",
                        elapsed_seconds = began.elapsed().as_secs_f64(),
                        "plan original qualification returned"
                    );
                });
                (paths, result)
            },
            |paths| (paths, serde_json::to_vec(plan).map_err(|e| e.to_string())),
            |paths, raw: &Vec<u8>| {
                (paths, crate::retention::publish_final(
                    root,
                    "cache-plan",
                    path,
                    raw,
                    json!({"kind":"cache-plan","completion":"confirmed","plan_sha256":sha256(raw)}),
                ))
            },
            |paths| {
                tracing::debug!(
                    event_id = "cache.plan.original_published",
                    elapsed_seconds = began.elapsed().as_secs_f64(),
                    "plan original publication returned"
                );
                (paths, inventory(root))
            },
            |paths, state: &Inventory, raw: &Vec<u8>| {
                (paths, state.published_original(path, &sha256(raw), raw.len() as u64))
            },
            |paths, state: Inventory| {
                let result = state.dependencies_paths(path, paths).inspect(|_| {
                    tracing::debug!(
                        event_id = "cache.plan.dependencies_bound",
                        elapsed_seconds = began.elapsed().as_secs_f64(),
                        "published plan dependencies were bound"
                    );
                });
                (paths, result)
            },
        ).1
    }

    // verus-boundary 2d271ea73894884c24a0fc2dd87571483fca5ef3e594866258cf35cffc29f9f1 Decode the retained plan for has_originals and supply membership, identity and session operations to release_cache_plan.
    pub(crate) fn release_plan(root: &Path, path: &str, raw: &[u8]) -> Result<(), String> {
        let plan: Value = decode(raw)?;
        let has_originals = decision::has_originals(&custody_inputs(&plan)?);
        decision::release_cache_plan(
            (),
            has_originals,
            |()| ((), inventory(root)),
            |(), state: &Inventory| {
                (
                    (),
                    state.published_original(path, &sha256(raw), raw.len() as u64),
                )
            },
            |(), state: &Inventory| {
                (
                    (),
                    state
                        .producer_status("cache-plan", path)
                        .map(|status| status["records"][0]["id"].as_str().map(str::to_owned)),
                )
            },
            |(), state: &Inventory, id: &String| ((), state.consume(id.as_str())),
            |(), state: &Inventory, id: &String, _lease| {
                (
                    (),
                    state.release(&format!("consumer:publication-recheck:{id}")),
                )
            },
        )
        .1
    }
}
