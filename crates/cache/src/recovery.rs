//! Recovery checks the saved output status before choosing whether to discard it.
//! Discard registered host outputs after unusable native restores, before producers run.
#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use super as planner;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner as planner;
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

pub open spec fn recovery_decision_parts<'a>(error: planner::RecoveryDecisionError,
    id: &'a str) -> [&'a str; 2]
{
    [match error {
        planner::RecoveryDecisionError::MalformedOutputs =>
            "E_CACHE_RECOVERY: malformed restore outputs for ",
        planner::RecoveryDecisionError::UnknownOutcome =>
            "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for ",
    }, id]
}

pub open spec fn recovery_cache_final_result<T>(outcome: Option<&str>, reason: &str,
    unconfirmed: bool, outputs_valid: bool, key_valid: bool,
    method: Option<&str>, status: Option<&str>, refresh: bool,
    verification: Option<T>, out: Result<(planner::RecoveryAction, Option<T>), String>) -> bool
{
    match planner::recovery_action_spec(outcome, reason, unconfirmed,
        outputs_valid, key_valid, method, status, refresh) {
        Ok(action) => out == Ok::<(planner::RecoveryAction, Option<T>), String>(
            (action, verification)),
        Err(_) => false,
    }
}

/// 从同一原生观察计算原因、按需核验及最终动作，保留原核验值和首错。
pub fn decide_recovery_cache<S, T, V, R, E>(state: S, outcome: Option<&str>,
    requested: Option<&str>, matched: Option<&str>, prefixes: &[Option<&str>],
    unconfirmed: bool, outputs_valid: bool, key_valid: bool,
    method: Option<&str>, refresh: bool, id: &str, verify: V, read_status: R, render_error: E,
) -> (out: (S, &'static str, Result<(planner::RecoveryAction, Option<T>), String>))
    where V: FnOnce(S, &str) -> (S, Result<T, String>),
        R: FnOnce(S, &T) -> (S, Option<&str>),
        E: FnOnce(S, [&str; 2]) -> (S, String),
    requires forall|state: S, key: &str| verify.requires((state, key)),
        forall|state: S, value: &T| read_status.requires((state, value)),
        forall|state: S, parts: [&str; 2]| render_error.requires((state, parts)),
    ensures out.1@ == planner::restore_status_spec(outcome, requested, matched, prefixes@),
        match planner::recovery_action_spec(outcome, out.1, unconfirmed,
            outputs_valid, key_valid, None, None, false) {
            Err(error) => match out.2 {
                Err(message) => render_error.ensures(
                    (state, recovery_decision_parts(error, id)), (out.0, message)),
                _ => false,
            },
            Ok(base) => if matches!(base, planner::RecoveryAction::Keep)
                && planner::content_verification_applies_spec(method, out.1) {
                match matched {
                    None => false,
                    Some(key) => (exists|verified: S, error: String|
                        #[trigger] verify.ensures((state, key),
                            (verified, Err::<T, String>(error)))
                        && (out.0, out.2) == (verified,
                            Err::<(planner::RecoveryAction, Option<T>), String>(error)))
                        || (exists|verified: S, value: T, status: Option<&str>|
                            verify.ensures((state, key), (verified, Ok::<T, String>(value)))
                            && #[trigger] read_status.ensures((verified, &value), (out.0, status))
                            && recovery_cache_final_result(outcome, out.1, unconfirmed,
                                outputs_valid, key_valid, method, status, refresh,
                                Some(value), out.2)),
                }
            } else {
                out.0 == state && recovery_cache_final_result(outcome, out.1, unconfirmed,
                    outputs_valid, key_valid, method, None, refresh, None::<T>, out.2)
            },
        },
{
    reveal(recovery_cache_final_result);
    let ghost initial_state = state;
    let reason = planner::restore_status(outcome, requested, matched, prefixes);
    let base = match planner::recovery_action(outcome, reason, unconfirmed,
        outputs_valid, key_valid, None, None, false) {
        Ok(action) => action,
        Err(error) => {
            let parts = recovery_decision_error(&error, id);
            let (state, message) = render_error(state, parts);
            return (state, reason, Err(message));
        },
    };
    if base.requires_content_verification(method, reason) {
        assert(reason@ == "exact"@ || reason@ == "compatible"@);
        proof { planner::restore_status_has_match(outcome, requested, matched, prefixes@); }
        assert(matched.is_some());
        let key = matched.unwrap();
        assert(matched == Some(key));
        assert(planner::recovery_action_spec(outcome, reason, unconfirmed,
            outputs_valid, key_valid, None, None, false)
            == Ok::<planner::RecoveryAction, planner::RecoveryDecisionError>(
                planner::RecoveryAction::Keep));
        let ghost initial = state;
        let (state, result) = verify(state, key);
        let ghost verified = state;
        let ghost original = result;
        assert(verify.ensures((initial, key), (verified, original)));
        let value = match result {
            Ok(value) => value,
            Err(error) => return (state, reason, Err(error)),
        };
        let ghost verified_value = value;
        assert(original == Ok::<T, String>(verified_value));
        assert(initial == initial_state);
        assert(verify.ensures((initial_state, key),
            (verified, Ok::<T, String>(verified_value))));
        let (state, status) = read_status(state, &value);
        assert(read_status.ensures((verified, &value), (state, status)));
        let action = planner::recovery_action(outcome, reason, unconfirmed,
            outputs_valid, key_valid, method, status, refresh);
        let result = match action {
            Ok(action) => Ok((action, Some(value))),
            Err(error) => {
                assert(false);
                let parts = recovery_decision_error(&error, id);
                let (state, message) = render_error(state, parts);
                return (state, reason, Err(message));
            },
        };
        assert(recovery_cache_final_result(outcome, reason, unconfirmed,
            outputs_valid, key_valid, method, status, refresh, Some(verified_value), result));
        assert(planner::content_verification_applies_spec(method, reason));
        let out = (state, reason, result);
        assert(out.0 == state && out.1 == reason && out.2 == result);
        assert(exists|observed_state: S, value: T, observed: Option<&str>|
            verify.ensures((initial_state, key),
                (observed_state, Ok::<T, String>(value)))
            && #[trigger] read_status.ensures((observed_state, &value), (out.0, observed))
            && recovery_cache_final_result(outcome, out.1, unconfirmed,
                outputs_valid, key_valid, method, observed, refresh, Some(value), out.2));
        out
    } else {
        let action = planner::recovery_action(outcome, reason, unconfirmed,
            outputs_valid, key_valid, method, None, refresh);
        let result = match action {
            Ok(action) => Ok((action, None)),
            Err(error) => {
                assert(false);
                let parts = recovery_decision_error(&error, id);
                let (state, message) = render_error(state, parts);
                return (state, reason, Err(message));
            },
        };
        (state, reason, result)
    }
}

#[verifier::prophetic]
pub open spec fn recovery_preflight_result<S, T, P, V, D, J>(
    initial: S, enabled: bool, consumer: Option<&str>,
    prepare: P, attempt: V, decode: D, is_object: J, out: (S, Result<T, String>),
) -> bool
    where P: FnOnce(S, &str) -> (S, Result<bool, String>),
        V: FnOnce(S) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Result<T, String>), J: FnOnce(S, &T) -> (S, bool),
{
    if !enabled {
        out.0 == initial && match out.1 {
            Err(error) => error@ == "E_CACHE_RECOVERY: recovery is not registered"@,
            _ => false,
        }
    } else { match consumer {
        None => out.0 == initial && match out.1 {
            Err(error) => error@ == "E_CACHE_RECOVERY: consumer missing"@,
            _ => false,
        },
        Some(consumer) => exists|prepared: S, preparation: Result<bool, String>|
            #[trigger] prepare.ensures((initial, consumer), (prepared, preparation))
            && match preparation {
                Err(error) => out == (prepared, Err::<T, String>(error)),
                Ok(true) => out.0 == prepared && match out.1 {
                    Err(error) => error@ ==
                        "E_CACHE_RECOVERY: original plan differs from current registration or host"@,
                    _ => false,
                },
                Ok(false) => exists|validated: S, validation: Result<(), String>|
                    #[trigger] attempt.ensures((prepared,), (validated, validation))
                    && match validation {
                        Err(error) => out == (validated, Err::<T, String>(error)),
                        Ok(()) => exists|decoded: S, result: Result<T, String>|
                            #[trigger] decode.ensures((validated,), (decoded, result))
                            && match result {
                                Err(error) => out == (decoded, Err::<T, String>(error)),
                                Ok(value) => exists|checked: S, object: bool|
                                    #[trigger] is_object.ensures((decoded, &value), (checked, object))
                                    && out.0 == checked && if object {
                                        out.1 == Ok::<T, String>(value)
                                    } else { match out.1 {
                                        Err(error) => error@ ==
                                            "E_CACHE_RECOVERY: native step observations missing"@,
                                        _ => false,
                                    } },
                            },
                    },
            },
    } }
}

/// 按现役恢复入口的顺序预检；首错直接返回，不再调用后续阶段。
pub fn preflight_recovery<S, T, P, V, D, J>(
    state: S, enabled: bool, consumer: Option<&str>,
    prepare: P, attempt: V, decode: D, is_object: J,
) -> (out: (S, Result<T, String>))
    where P: FnOnce(S, &str) -> (S, Result<bool, String>),
        V: FnOnce(S) -> (S, Result<(), String>),
        D: FnOnce(S) -> (S, Result<T, String>), J: FnOnce(S, &T) -> (S, bool),
    requires forall|state: S, consumer: &str| prepare.requires((state, consumer)),
        forall|state: S| attempt.requires((state,)),
        forall|state: S| decode.requires((state,)),
        forall|state: S, value: &T| is_object.requires((state, value)),
    ensures recovery_preflight_result(state, enabled, consumer,
        prepare, attempt, decode, is_object, out),
{
    if !enabled {
        return (state, Err("E_CACHE_RECOVERY: recovery is not registered".to_string()));
    }
    let consumer_text = match consumer {
        Some(consumer) => consumer,
        None => return (state, Err("E_CACHE_RECOVERY: consumer missing".to_string())),
    };
    let ghost initial = state;
    let (state, preparation) = prepare(state, consumer_text);
    let ghost prepared = state;
    let ghost prepared_result = preparation;
    assert(prepare.ensures((initial, consumer_text), (prepared, prepared_result)));
    match preparation {
        Err(error) => return (state, Err(error)),
        Ok(true) => return (state, Err(
            "E_CACHE_RECOVERY: original plan differs from current registration or host".to_string())),
        Ok(false) => (),
    }
    let (state, validation) = attempt(state);
    let ghost validated = state;
    let ghost validated_result = validation;
    assert(attempt.ensures((prepared,), (validated, validated_result)));
    match validation {
        Err(error) => return (state, Err(error)),
        Ok(()) => (),
    }
    let (state, result) = decode(state);
    let ghost decoded = state;
    let ghost decoded_result = result;
    assert(decode.ensures((validated,), (decoded, decoded_result)));
    let value = match result {
        Err(error) => return (state, Err(error)),
        Ok(value) => value,
    };
    let (state, object) = is_object(state, &value);
    assert(is_object.ensures((decoded, &value), (state, object)));
    (state, if object { Ok(value) }
        else { Err("E_CACHE_RECOVERY: native step observations missing".to_string()) })
}

/// 文件系统仅提供原 metadata、错误种类及原错误文本。
#[verifier::prophetic]
pub open spec fn recovery_removal_result<S, M, D, F>(
    initial: S, not_found: u32, metadata: M, directory: D, file: F,
    out: (S, Result<&'static str, String>),
) -> bool
    where M: FnOnce(S) -> (S, Result<(bool, bool), (u32, String)>),
        D: FnOnce(S) -> (S, Result<(), String>),
        F: FnOnce(S) -> (S, Result<(), String>),
{
    exists|observed: S, observation: Result<(bool, bool), (u32, String)>|
        #[trigger] metadata.ensures((initial,), (observed, observation))
        && match observation {
            Err((kind, error)) => out.0 == observed && if kind == not_found {
                out.1 == Ok::<&'static str, String>("absent")
            } else {
                out.1 == Err::<&'static str, String>(error)
            },
            Ok((is_directory, is_file)) => if !is_directory && !is_file {
                out.0 == observed && match out.1 {
                    Err(error) => error@ ==
                        "cache artifact is neither a regular file nor a directory"@,
                    Ok(_) => false,
                }
            } else {
                exists|removed: Result<(), String>|
                    (if is_directory {
                        directory.ensures((observed,), (out.0, removed))
                    } else {
                        file.ensures((observed,), (out.0, removed))
                    }) && match removed {
                        Ok(_) => out.1 == Ok::<&'static str, String>("removed"),
                        Err(error) => out.1 == Err::<&'static str, String>(error),
                    }
            },
        }
}

/// 先观察一次；仅删除真实目录或普通文件，完整保留首个原错误。
pub fn remove_recovery_output<S, M, D, F>(
    state: S, not_found: u32, metadata: M, directory: D, file: F,
) -> (out: (S, Result<&'static str, String>))
    where M: FnOnce(S) -> (S, Result<(bool, bool), (u32, String)>),
        D: FnOnce(S) -> (S, Result<(), String>),
        F: FnOnce(S) -> (S, Result<(), String>),
    requires metadata.requires((state,)),
        forall|state: S| directory.requires((state,)),
        forall|state: S| file.requires((state,)),
    ensures recovery_removal_result(state, not_found, metadata, directory, file, out),
{
    let ghost initial = state;
    let (state, observation) = metadata(state);
    let ghost observed = state;
    let ghost original = observation;
    let out = match observation {
        Err((kind, error)) => if kind == not_found {
            (state, Ok("absent"))
        } else {
            (state, Err(error))
        },
        Ok((is_directory, is_file)) => if !is_directory && !is_file {
            (state, Err("cache artifact is neither a regular file nor a directory".to_string()))
        } else {
            let (state, removed) = if is_directory { directory(state) } else { file(state) };
            let ghost removal_result = removed;
            let out = match removed {
                Ok(_) => (state, Ok("removed")),
                Err(error) => (state, Err(error)),
            };
            assert(if is_directory {
                directory.ensures((observed,), (out.0, removal_result))
            } else {
                file.ensures((observed,), (out.0, removal_result))
            });
            out
        },
    };
    assert(metadata.ensures((initial,), (observed, original)));
    out
}

/// 外层错误是路径读取失败；内层保留 metadata 的原种类和原文本。
pub type RecoveryProbe = Result<Result<(), (u32, String)>, String>;
pub type RecoveryEntryError = (&'static str, String, &'static str);

pub open spec fn recovery_probe_matches(
    observation: RecoveryProbe, not_found: u32, prefix: &str,
    out: Result<bool, RecoveryEntryError>,
) -> bool {
    match observation {
        Err(error) => match out {
            Err(parts) => parts.0@ == ""@ && parts.1 == error && parts.2@ == ""@,
            _ => false,
        },
        Ok(Ok(())) => out == Ok::<bool, RecoveryEntryError>(true),
        Ok(Err((kind, error))) => if kind == not_found {
            out == Ok::<bool, RecoveryEntryError>(false)
        } else { match out {
            Err(parts) => parts.0@ == prefix@ && parts.1 == error && parts.2@ == ""@,
            _ => false,
        } },
    }
}

fn classify_recovery_probe(observation: RecoveryProbe, not_found: u32,
    prefix: &'static str) -> (out: Result<bool, RecoveryEntryError>)
    ensures recovery_probe_matches(observation, not_found, prefix, out),
{
    match observation {
        Err(error) => Err(("", error, "")),
        Ok(Ok(())) => Ok(true),
        Ok(Err((kind, error))) => if kind == not_found { Ok(false) }
            else { Err((prefix, error, "")) },
    }
}

#[verifier::prophetic]
pub open spec fn recovery_entry_result<S, T, O, I, R>(
    initial: S, not_found: u32, intent_path: &str,
    output: O, intent: I, replay: R, out: (S, Result<Option<T>, RecoveryEntryError>),
) -> bool
    where O: FnOnce(S) -> (S, RecoveryProbe),
        I: FnOnce(S) -> (S, RecoveryProbe),
        R: FnOnce(S) -> (S, Result<T, String>),
{
    exists|observed: S, observation: RecoveryProbe, checked: Result<bool, RecoveryEntryError>|
        #[trigger] output.ensures((initial,), (observed, observation))
        && #[trigger] recovery_probe_matches(observation, not_found,
            "E_CACHE_RECOVERY: result metadata: ", checked)
        && match checked {
            Err(error) => out.0 == observed && out.1 == Err::<Option<T>, RecoveryEntryError>(error),
            Ok(true) => exists|result: Result<T, String>|
                #[trigger] replay.ensures((observed,), (out.0, result))
                && match result {
                    Ok(value) => out.1 == Ok::<Option<T>, RecoveryEntryError>(Some(value)),
                    Err(error) => out.1 == Err::<Option<T>, RecoveryEntryError>(("", error, "")),
                },
            Ok(false) => exists|probed: S, probe: RecoveryProbe,
                checked: Result<bool, RecoveryEntryError>|
                #[trigger] intent.ensures((observed,), (probed, probe))
                && out.0 == probed && #[trigger] recovery_probe_matches(probe, not_found,
                    "E_CACHE_RECOVERY: intent metadata: ", checked)
                && match checked {
                    Err(error) => out.1 == Err::<Option<T>, RecoveryEntryError>(error),
                    Ok(false) => out.1 == Ok::<Option<T>, RecoveryEntryError>(None),
                    Ok(true) => match out.1 {
                        Err(parts) => parts.0@ == "E_CACHE_RECOVERY: unfinished original intent "@
                            && parts.1@ == intent_path@
                            && parts.2@ == "; no automatic repeat"@,
                        _ => false,
                    },
                },
        }
}

/// 已有结果只复用；只有结果和意图均缺失才允许新的恢复操作。
pub fn select_recovery_entry<S, T, O, I, R>(
    state: S, not_found: u32, intent_path: &str, output: O, intent: I, replay: R,
) -> (out: (S, Result<Option<T>, RecoveryEntryError>))
    where O: FnOnce(S) -> (S, RecoveryProbe),
        I: FnOnce(S) -> (S, RecoveryProbe),
        R: FnOnce(S) -> (S, Result<T, String>),
    requires output.requires((state,)),
        forall|state: S| intent.requires((state,)),
        forall|state: S| replay.requires((state,)),
    ensures recovery_entry_result(state, not_found, intent_path, output, intent, replay, out),
{
    let ghost initial = state;
    let (state, observation) = output(state);
    let ghost observed = state;
    let ghost original = observation;
    let checked = classify_recovery_probe(observation, not_found,
        "E_CACHE_RECOVERY: result metadata: ");
    let ghost output_checked = checked;
    let out = match checked {
        Err(error) => (state, Err(error)),
        Ok(true) => {
            let (state, result) = replay(state);
            let ghost replayed = result;
            let out = (state, match result {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(("", error, "")),
            });
            assert(replay.ensures((observed,), (out.0, replayed)));
            out
        },
        Ok(false) => {
            let (state, observation) = intent(state);
            let ghost probed = state;
            let ghost original_intent = observation;
            let checked = classify_recovery_probe(observation, not_found,
                "E_CACHE_RECOVERY: intent metadata: ");
            let ghost intent_checked = checked;
            let out = (state, match checked {
                Err(error) => Err(error),
                Ok(false) => Ok(None),
                Ok(true) => Err(("E_CACHE_RECOVERY: unfinished original intent ",
                    intent_path.to_string(), "; no automatic repeat")),
            });
            assert(intent.ensures((observed,), (probed, original_intent)));
            assert(recovery_probe_matches(original_intent, not_found,
                "E_CACHE_RECOVERY: intent metadata: ", intent_checked));
            out
        },
    };
    assert(output.ensures((initial,), (observed, original)));
    assert(recovery_probe_matches(original, not_found,
        "E_CACHE_RECOVERY: result metadata: ", output_checked));
    out
}

#[verifier::prophetic]
pub open spec fn recovery_artifact_step<S, V, A>(initial: S, index: usize,
    path: Option<&str>, validate: &V, append: &A, out: (S, Result<(), String>)) -> bool
    where V: Fn(S, &str) -> (S, Result<bool, String>),
        A: Fn(S, usize, &str, &'static str) -> S,
{
    match path {
        None => out.0 == initial && match out.1 {
            Err(error) => error@ == "E_CACHE_RECOVERY: artifact path"@,
            _ => false,
        },
        Some(path) => exists|observed: S, result: Result<bool, String>|
            #[trigger] validate.ensures((initial, path), (observed, result))
            && match result {
                Err(error) => out == (observed, Err::<(), String>(error)),
                Ok(false) => out.0 == observed && match out.1 {
                    Err(error) => error@ ==
                        "E_CACHE_RECOVERY: only registered host artifacts may be discarded"@,
                    _ => false,
                },
                Ok(true) => append.ensures((observed, index, path, "pending"), out.0)
                    && out.1 == Ok::<(), String>(()),
            },
    }
}

fn collect_recovery_artifact<S, V, A>(state: S, index: usize, path: Option<&str>,
    validate: &V, append: &A) -> (out: (S, Result<(), String>))
    where V: Fn(S, &str) -> (S, Result<bool, String>),
        A: Fn(S, usize, &str, &'static str) -> S,
    requires forall|state: S, path: &str| validate.requires((state, path)),
        forall|state: S, index: usize, path: &str, status: &'static str|
            append.requires((state, index, path, status)),
    ensures recovery_artifact_step(state, index, path, validate, append, out),
{
    let path = match path {
        Some(path) => path,
        None => return (state, Err("E_CACHE_RECOVERY: artifact path".to_string())),
    };
    let ghost initial = state;
    let (state, result) = validate(state, path);
    let ghost observed = state;
    let ghost original = result;
    let out = match result {
        Err(error) => (state, Err(error)),
        Ok(false) => (state, Err(
            "E_CACHE_RECOVERY: only registered host artifacts may be discarded".to_string())),
        Ok(true) => (append(state, index, path, "pending"), Ok(())),
    };
    assert(validate.ensures((initial, path), (observed, original)));
    out
}

#[verifier::prophetic]
pub open spec fn recovery_artifact_prefix<S, V, A>(paths: Seq<Option<&str>>,
    states: Seq<S>, initial: S, validate: &V, append: &A) -> bool
    where V: Fn(S, &str) -> (S, Result<bool, String>),
        A: Fn(S, usize, &str, &'static str) -> S,
{
    0 < states.len() <= paths.len() + 1 && states[0] == initial
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] recovery_artifact_step(states[i], i as usize, paths[i],
                validate, append, (states[i + 1], Ok::<(), String>(())))
}

/// 顺序验证并登记完整路径；首错保留原状态和错误，不接触后续项。
pub fn collect_recovery_artifacts<S, V, A>(source: S, artifacts: Option<&[Option<&str>]>,
    validate: &V, append: &A) -> (out: (S, Result<(), String>))
    where V: Fn(S, &str) -> (S, Result<bool, String>),
        A: Fn(S, usize, &str, &'static str) -> S,
    requires forall|state: S, path: &str| validate.requires((state, path)),
        forall|state: S, index: usize, path: &str, status: &'static str|
            append.requires((state, index, path, status)),
    ensures match artifacts {
        None => out.0 == source && match out.1 {
            Err(error) => error@ == "E_CACHE_RECOVERY: artifacts missing"@,
            _ => false,
        },
        Some(paths) => exists|states: Seq<S>|
            #[trigger] recovery_artifact_prefix(paths@, states, source, validate, append)
            && match out.1 {
                Ok(()) => states.len() == paths.len() + 1 && out.0 == states.last(),
                Err(error) => states.len() <= paths.len()
                    && recovery_artifact_step(states.last(), (states.len() - 1) as usize,
                        paths@[states.len() - 1], validate, append,
                        (out.0, Err::<(), String>(error))),
            },
    },
{
    let paths = match artifacts {
        Some(paths) => paths,
        None => return (source, Err("E_CACHE_RECOVERY: artifacts missing".to_string())),
    };
    let mut state = source;
    let ghost states = seq![source];
    let mut i = 0;
    while i < paths.len()
        invariant i <= paths.len(), states.len() == i + 1, states.last() == state,
            artifacts == Some(paths),
            recovery_artifact_prefix(paths@, states, source, validate, append),
            forall|state: S, path: &str| validate.requires((state, path)),
            forall|state: S, index: usize, path: &str, status: &'static str|
                append.requires((state, index, path, status)),
        decreases paths.len() - i,
    {
        let (next, result) = collect_recovery_artifact(state, i, paths[i], validate, append);
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(out.1 == Err::<(), String>(error));
                assert(recovery_artifact_prefix(paths@, states, source, validate, append));
                assert(states.len() <= paths@.len());
                assert(recovery_artifact_step(states.last(), (states.len() - 1) as usize,
                    paths@[states.len() - 1], validate, append,
                    (out.0, Err::<(), String>(error))));
                assert(exists|history: Seq<S>|
                    #[trigger] recovery_artifact_prefix(paths@, history, source, validate, append)
                    && match out.1 {
                        Ok(()) => history.len() == paths.len() + 1 && out.0 == history.last(),
                        Err(error) => history.len() <= paths.len()
                            && recovery_artifact_step(history.last(), (history.len() - 1) as usize,
                                paths@[history.len() - 1], validate, append,
                                (out.0, Err::<(), String>(error))),
                    });
                assert(artifacts is Some);
                assert(artifacts->Some_0 == paths);
                assert(match artifacts {
                    None => false,
                    Some(input) => exists|history: Seq<S>|
                        #[trigger] recovery_artifact_prefix(input@, history, source, validate, append)
                        && match out.1 {
                            Ok(()) => history.len() == input.len() + 1 && out.0 == history.last(),
                            Err(error) => history.len() <= input.len()
                                && recovery_artifact_step(history.last(), (history.len() - 1) as usize,
                                    input@[history.len() - 1], validate, append,
                                    (out.0, Err::<(), String>(error))),
                        },
                });
                return out;
            },
            Ok(()) => {
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] recovery_artifact_step(states[j], j as usize, paths@[j],
                            validate, append, (states[j + 1], Ok::<(), String>(()))) by {
                        if j < previous.len() - 1 {
                            assert(recovery_artifact_step(previous[j], j as usize, paths@[j],
                                validate, append, (previous[j + 1], Ok::<(), String>(()))) );
                        }
                    }
                }
                state = next;
            },
        }
        i += 1;
    }
    let out = (state, Ok(()));
    assert(out.1 == Ok::<(), String>(()));
    assert(states.len() == paths@.len() + 1 && out.0 == states.last());
    assert(exists|history: Seq<S>|
        #[trigger] recovery_artifact_prefix(paths@, history, source, validate, append)
        && match out.1 {
            Ok(()) => history.len() == paths.len() + 1 && out.0 == history.last(),
            Err(error) => history.len() <= paths.len()
                && recovery_artifact_step(history.last(), (history.len() - 1) as usize,
                    paths@[history.len() - 1], validate, append,
                    (out.0, Err::<(), String>(error))),
        });
    out
}

#[verifier::prophetic]
pub open spec fn recovery_planning_branch<S, X, R, P, Q, C>(state: S, row: &X,
    action: planner::RecoveryAction, prepare: &P, queue: &Q, collect: &C,
    out: (S, Result<(), String>)) -> bool
    where P: Fn(S, &X) -> (S, Result<R, String>),
        Q: Fn(S, &X, R, &'static str) -> S,
        C: Fn(S, &X) -> (S, Result<(), String>),
{
    match action {
        planner::RecoveryAction::Keep => out == (state, Ok::<(), String>(())),
        planner::RecoveryAction::Discard => collect.ensures((state, row), out),
        planner::RecoveryAction::Refresh => exists|prepared: S, result: Result<R, String>|
            #[trigger] prepare.ensures((state, row), (prepared, result))
            && match result {
                Err(error) => out == (prepared, Err::<(), String>(error)),
                Ok(value) => queue.ensures((prepared, row, value, "pending"), out.0)
                    && out.1 == Ok::<(), String>(()),
            },
    }
}

#[verifier::prophetic]
pub open spec fn recovery_planning_step<S, X, V, R, D, I, A, P, Q, C>(
    source: S, index: usize, row: &X, decide: &D, initialize: &I, attach: &A,
    prepare: &P, queue: &Q, collect: &C, out: (S, Result<(), String>)) -> bool
    where D: Fn(S, usize, &X) -> (S, &'static str,
            Result<(planner::RecoveryAction, Option<V>), String>),
        I: Fn(S, usize, &X, &'static str, &'static str) -> S,
        A: Fn(S, &X, V) -> S,
        P: Fn(S, &X) -> (S, Result<R, String>),
        Q: Fn(S, &X, R, &'static str) -> S,
        C: Fn(S, &X) -> (S, Result<(), String>),
{
    exists|decided: S, reason: &'static str,
        decision: Result<(planner::RecoveryAction, Option<V>), String>|
        #[trigger] decide.ensures((source, index, row), (decided, reason, decision))
        && match decision {
            Err(error) => out == (decided, Err::<(), String>(error)),
            Ok((action, verification)) => exists|initialized: S, status: &'static str|
                status@ == match action {
                    planner::RecoveryAction::Discard => "pending"@,
                    _ => "not-required"@,
                }
                && #[trigger] initialize.ensures((decided, index, row, reason, status), initialized)
                && match verification {
                    None => recovery_planning_branch(initialized, row, action,
                        prepare, queue, collect, out),
                    Some(value) => exists|attached: S|
                        #[trigger] attach.ensures((initialized, row, value), attached)
                        && recovery_planning_branch(attached, row, action,
                            prepare, queue, collect, out),
                },
        }
}

/// 决策成功后才初始化报告；按原动作准备刷新或收集产物，保留首错状态。
pub fn plan_recovery_cache<S, X, V, R, D, I, A, P, Q, C>(
    source: S, index: usize, row: &X, decide: &D, initialize: &I, attach: &A,
    prepare: &P, queue: &Q, collect: &C) -> (out: (S, Result<(), String>))
    where D: Fn(S, usize, &X) -> (S, &'static str,
            Result<(planner::RecoveryAction, Option<V>), String>),
        I: Fn(S, usize, &X, &'static str, &'static str) -> S,
        A: Fn(S, &X, V) -> S,
        P: Fn(S, &X) -> (S, Result<R, String>),
        Q: Fn(S, &X, R, &'static str) -> S,
        C: Fn(S, &X) -> (S, Result<(), String>),
    requires forall|state: S, i: usize, row: &X| decide.requires((state, i, row)),
        forall|state: S, i: usize, row: &X, reason: &'static str, status: &'static str|
            initialize.requires((state, i, row, reason, status)),
        forall|state: S, row: &X, value: V| attach.requires((state, row, value)),
        forall|state: S, row: &X| prepare.requires((state, row)),
        forall|state: S, row: &X, value: R, status: &'static str|
            queue.requires((state, row, value, status)),
        forall|state: S, row: &X| collect.requires((state, row)),
    ensures recovery_planning_step(source, index, row, decide, initialize, attach,
        prepare, queue, collect, out),
{
    let (state, reason, decision) = decide(source, index, row);
    let ghost decided = state;
    let ghost original = decision;
    assert(decide.ensures((source, index, row), (decided, reason, original)));
    let (action, verification) = match decision {
        Err(error) => return (state, Err(error)),
        Ok(value) => value,
    };
    let status = action.initial_status();
    let state = initialize(state, index, row, reason, status);
    let ghost initialized = state;
    let state = match verification {
        Some(value) => attach(state, row, value),
        None => state,
    };
    let ghost branched = state;
    let out = match action {
        planner::RecoveryAction::Keep => (state, Ok(())),
        planner::RecoveryAction::Discard => collect(state, row),
        planner::RecoveryAction::Refresh => {
            let (state, result) = prepare(state, row);
            let ghost prepared = state;
            let ghost prepared_result = result;
            assert(prepare.ensures((branched, row), (prepared, prepared_result)));
            match result {
                Err(error) => (state, Err(error)),
                Ok(value) => (queue(state, row, value, "pending"), Ok(())),
            }
        },
    };
    assert(recovery_planning_branch(branched, row, action, prepare, queue, collect, out));
    out
}

#[verifier::prophetic]
pub open spec fn recovery_plan_prefix<S, X, P>(rows: Seq<X>, states: Seq<S>,
    source: S, prepare: &P) -> bool
    where P: Fn(S, usize, &X) -> (S, Result<(), String>),
{
    0 < states.len() <= rows.len() + 1 && states[0] == source
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] prepare.ensures((states[i], i as usize, &rows[i]),
                (states[i + 1], Ok::<(), String>(())))
}

/// 完整遍历准备项；首错保留原状态，只有全部成功才返回成功。
pub fn plan_recovery_caches<S, X, P>(source: S, rows: &[X], prepare: &P)
    -> (out: (S, Result<(), String>))
    where P: Fn(S, usize, &X) -> (S, Result<(), String>),
    requires forall|state: S, i: usize, row: &X| prepare.requires((state, i, row)),
    ensures exists|states: Seq<S>|
        #[trigger] recovery_plan_prefix(rows@, states, source, prepare)
        && match out.1 {
            Ok(()) => states.len() == rows.len() + 1 && out.0 == states.last(),
            Err(error) => states.len() <= rows.len()
                && prepare.ensures((states.last(), (states.len() - 1) as usize,
                    &rows@[states.len() - 1]), (out.0, Err::<(), String>(error))),
        },
{
    let mut state = source;
    let ghost states = seq![source];
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i + 1, states.last() == state,
            recovery_plan_prefix(rows@, states, source, prepare),
            forall|state: S, i: usize, row: &X| prepare.requires((state, i, row)),
        decreases rows.len() - i,
    {
        let ghost previous_state = state;
        let (next, result) = prepare(state, i, &rows[i]);
        let ghost original = result;
        assert(prepare.ensures((previous_state, i, &rows@[i as int]), (next, result)));
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(prepare.ensures((states.last(), (states.len() - 1) as usize,
                    &rows@[states.len() - 1]), (out.0, Err::<(), String>(error))));
                return out;
            },
            Ok(value) => {
                assert(value == ());
                assert(original == Ok::<(), String>(value));
                assert(original == Ok::<(), String>(()));
                assert(previous_state == states.last());
                assert(prepare.ensures((previous_state, i, &rows@[i as int]),
                    (next, original)));
                assert(prepare.ensures((states.last(), i, &rows@[i as int]),
                    (next, Ok::<(), String>(()))) );
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] prepare.ensures((states[j], j as usize, &rows@[j]),
                            (states[j + 1], Ok::<(), String>(()))) by {
                        if j < previous.len() - 1 {
                            assert(prepare.ensures((previous[j], j as usize, &rows@[j]),
                                (previous[j + 1], Ok::<(), String>(()))) );
                        }
                    }
                }
                state = next;
            },
        }
        i += 1;
    }
    (state, Ok(()))
}

#[verifier::prophetic]
pub open spec fn recovery_refresh_step<S, K, T, F, C>(source: S, row: (K, T),
    apply: &F, complete: &C, out: (S, Result<(), String>)) -> bool
    where F: Fn(S, &K, T) -> (S, Result<(), String>),
        C: Fn(S, &K, &'static str) -> S,
{
    exists|applied: S, result: Result<(), String>|
        #[trigger] apply.ensures((source, &row.0, row.1), (applied, result))
        && match result {
            Err(error) => out == (applied, Err::<(), String>(error)),
            Ok(()) => complete.ensures((applied, &row.0, "source-times-refreshed"), out.0)
                && out.1 == Ok::<(), String>(()),
        }
}

fn refresh_recovery_source<S, K, T, F, C>(source: S, row: (K, T), apply: &F, complete: &C)
    -> (out: (S, Result<(), String>))
    where F: Fn(S, &K, T) -> (S, Result<(), String>),
        C: Fn(S, &K, &'static str) -> S,
    requires forall|state: S, key: &K, value: T| apply.requires((state, key, value)),
        forall|state: S, key: &K, status: &'static str| complete.requires((state, key, status)),
    ensures recovery_refresh_step(source, row, apply, complete, out),
{
    let (key, value) = row;
    let ghost original = value;
    let (state, result) = apply(source, &key, value);
    let ghost applied = state;
    let ghost observed = result;
    let out = match result {
        Err(error) => (state, Err(error)),
        Ok(()) => (complete(state, &key, "source-times-refreshed"), Ok(())),
    };
    assert(apply.ensures((source, &key, original), (applied, observed)));
    out
}

#[verifier::prophetic]
pub open spec fn recovery_refresh_prefix<S, K, T, F, C>(rows: Seq<(K, T)>,
    states: Seq<S>, source: S, apply: &F, complete: &C) -> bool
    where F: Fn(S, &K, T) -> (S, Result<(), String>),
        C: Fn(S, &K, &'static str) -> S,
{
    0 < states.len() <= rows.len() + 1 && states[0] == source
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] recovery_refresh_step(states[i], rows[i], apply, complete,
                (states[i + 1], Ok::<(), String>(())))
}

/// 消费原准备项，成功后登记缓存终态；首错不登记成功或执行后续项。
pub fn run_recovery_refreshes<S, K, T, F, C>(source: S, rows: Vec<(K, T)>,
    apply: &F, complete: &C) -> (out: (S, Result<(), String>))
    where F: Fn(S, &K, T) -> (S, Result<(), String>),
        C: Fn(S, &K, &'static str) -> S,
    requires forall|state: S, key: &K, value: T| apply.requires((state, key, value)),
        forall|state: S, key: &K, status: &'static str| complete.requires((state, key, status)),
    ensures exists|states: Seq<S>|
        #[trigger] recovery_refresh_prefix(rows@, states, source, apply, complete)
        && match out.1 {
            Ok(()) => states.len() == rows.len() + 1 && out.0 == states.last(),
            Err(error) => states.len() <= rows.len()
                && recovery_refresh_step(states.last(), rows@[states.len() - 1], apply, complete,
                    (out.0, Err::<(), String>(error))),
        },
{
    let ghost entries = rows@;
    let count = rows.len();
    let mut remaining = rows.into_iter();
    let mut state = source;
    let ghost states = seq![source];
    let mut i = 0;
    while i < count
        invariant i <= count, count == entries.len(), entries == rows@,
            vstd::std_specs::iter::IteratorSpec::remaining(&remaining) == entries.skip(i as int),
            states.len() == i + 1, states.last() == state,
            recovery_refresh_prefix(entries, states, source, apply, complete),
            forall|state: S, key: &K, value: T| apply.requires((state, key, value)),
            forall|state: S, key: &K, status: &'static str| complete.requires((state, key, status)),
        decreases count - i,
    {
        proof { vstd::seq_lib::lemma_seq_skip_of_skip(entries, i as int, 1); }
        let row = remaining.next().unwrap();
        let (next, result) = refresh_recovery_source(state, row, apply, complete);
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(out.1 == Err::<(), String>(error));
                assert(recovery_refresh_prefix(rows@, states, source, apply, complete));
                assert(states.len() <= rows.len());
                assert(recovery_refresh_step(states.last(), entries[states.len() - 1],
                    apply, complete, (out.0, Err::<(), String>(error))));
                assert(exists|history: Seq<S>|
                    #[trigger] recovery_refresh_prefix(entries, history, source, apply, complete)
                    && match out.1 {
                        Ok(()) => history.len() == count + 1 && out.0 == history.last(),
                        Err(error) => history.len() <= count
                            && recovery_refresh_step(history.last(), entries[history.len() - 1],
                                apply, complete, (out.0, Err::<(), String>(error))),
                    });
                return out;
            },
            Ok(()) => {
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] recovery_refresh_step(states[j], entries[j], apply, complete,
                            (states[j + 1], Ok::<(), String>(()))) by {
                        if j < previous.len() - 1 {
                            assert(recovery_refresh_step(previous[j], entries[j], apply, complete,
                                (previous[j + 1], Ok::<(), String>(()))) );
                        }
                    }
                }
                state = next;
            },
        }
        i += 1;
    }
    let out = (state, Ok(()));
    assert(exists|history: Seq<S>|
        #[trigger] recovery_refresh_prefix(entries, history, source, apply, complete)
        && match out.1 {
            Ok(()) => history.len() == count + 1 && out.0 == history.last(),
            Err(error) => history.len() <= count
                && recovery_refresh_step(history.last(), entries[history.len() - 1],
                    apply, complete, (out.0, Err::<(), String>(error))),
        });
    out
}

pub type RecoveryRemovalError = (&'static str, String, &'static str, String);

#[verifier::prophetic]
pub open spec fn recovery_removal_step<S, R, C, F>(
    state: S, index: usize, path: &String, remove: &R, success: &C, failure: &F,
    out: (S, Result<(), RecoveryRemovalError>),
) -> bool
    where R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
{
    exists|observed: S, removed: Result<&'static str, String>|
        #[trigger] remove.ensures((state, index), (observed, removed))
        && match removed {
            Ok(status) => success.ensures((observed, index, status), out.0)
                && out.1 == Ok::<(), RecoveryRemovalError>(()),
            Err(error) => failure.ensures((observed, index, &error), out.0)
                && match out.1 {
                    Err(parts) => parts.0@ == "E_CACHE_RECOVERY: "@ && parts.1 == *path
                        && parts.2@ == ": "@ && parts.3 == error,
                    _ => false,
                },
        }
}

fn remove_recovery_row<S, R, C, F>(
    state: S, index: usize, path: &String, remove: &R, success: &C, failure: &F,
) -> (out: (S, Result<(), RecoveryRemovalError>))
    where R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
    requires remove.requires((state, index)),
        forall|state: S, index: usize, status: &'static str| success.requires((state, index, status)),
        forall|state: S, index: usize, error: &String| failure.requires((state, index, error)),
    ensures recovery_removal_step(state, index, path, remove, success, failure, out),
{
    let ghost initial = state;
    let (state, removed) = remove(state, index);
    let ghost observed = state;
    let ghost original = removed;
    let out = match removed {
        Ok(status) => (success(state, index, status), Ok(())),
        Err(error) => {
            let state = failure(state, index, &error);
            (state, Err(("E_CACHE_RECOVERY: ", path.clone(), ": ", error)))
        },
    };
    assert(remove.ensures((initial, index), (observed, original)));
    out
}

#[verifier::prophetic]
pub open spec fn recovery_removal_prefix<S, R, C, F>(
    paths: Seq<(String, usize, String)>, states: Seq<S>, initial: S,
    remove: &R, success: &C, failure: &F,
) -> bool
    where R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
{
    0 < states.len() <= paths.len() + 1 && states[0] == initial
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] recovery_removal_step(states[i], i as usize, &paths[i].2,
                remove, success, failure, (states[i + 1], Ok::<(), RecoveryRemovalError>(())))
}

#[verifier::prophetic]
pub open spec fn recovery_paths_result<S, R, C, F>(
    paths: Seq<(String, usize, String)>, initial: S,
    remove: &R, success: &C, failure: &F, out: (S, Result<(), RecoveryRemovalError>),
) -> bool
    where R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
{
    exists|states: Seq<S>| #[trigger] recovery_removal_prefix(paths, states, initial,
        remove, success, failure)
        && match out.1 {
            Ok(()) => states.len() == paths.len() + 1 && out.0 == states.last(),
            Err(error) => states.len() <= paths.len()
                && recovery_removal_step(states.last(), (states.len() - 1) as usize,
                    &paths[states.len() - 1].2, remove, success, failure,
                    (out.0, Err::<(), RecoveryRemovalError>(error))),
        }
}

#[verifier::prophetic]
pub open spec fn recovery_removals_result<S, P, R, C, F>(
    initial: S, paths: Seq<(String, usize, String)>, publish: P,
    remove: &R, success: &C, failure: &F, out: (S, Result<(), RecoveryRemovalError>),
) -> bool
    where P: FnOnce(S) -> (S, Result<(), String>),
        R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
{
    exists|published: S, result: Result<(), String>|
        #[trigger] publish.ensures((initial,), (published, result))
        && match result {
            Err(error) => out.0 == published && match out.1 {
                Err(parts) => parts.0@ == ""@ && parts.1 == error
                    && parts.2@ == ""@ && parts.3@ == ""@,
                _ => false,
            },
            Ok(()) => recovery_paths_result(paths, published, remove, success, failure, out),
        }
}

/// 先发布一次原意图，再按完整原顺序删除；首错记录后立即返回。
pub fn run_recovery_removals<S, P, R, C, F>(
    source: S, paths: &Vec<(String, usize, String)>, publish: P,
    remove: &R, success: &C, failure: &F,
) -> (out: (S, Result<(), RecoveryRemovalError>))
    where P: FnOnce(S) -> (S, Result<(), String>),
        R: Fn(S, usize) -> (S, Result<&'static str, String>),
        C: Fn(S, usize, &'static str) -> S, F: Fn(S, usize, &String) -> S,
    requires publish.requires((source,)),
        forall|state: S, index: usize| index < paths.len() ==> remove.requires((state, index)),
        forall|state: S, index: usize, status: &'static str| success.requires((state, index, status)),
        forall|state: S, index: usize, error: &String| failure.requires((state, index, error)),
    ensures recovery_removals_result(source, paths@, publish, remove, success, failure, out),
{
    let published_observation = publish(source);
    let (mut state, result) = published_observation;
    let ghost published = state;
    let ghost publication = result;
    assert(publish.ensures((source,), (published, publication)));
    match result { Err(error) => { return (state, Err(("", error, "", "".to_string()))); }, Ok(()) => {} }
    assert(publication is Ok);
    let ghost states = seq![published];
    let mut i = 0;
    while i < paths.len()
        invariant 0 <= i <= paths.len(), states.len() == i + 1, states.last() == state,
            recovery_removal_prefix(paths@, states, published, remove, success, failure),
            publish.ensures((source,), (published, publication)), publication is Ok,
            forall|state: S, index: usize| index < paths.len() ==> remove.requires((state, index)),
            forall|state: S, index: usize, status: &'static str| success.requires((state, index, status)),
            forall|state: S, index: usize, error: &String| failure.requires((state, index, error)),
        decreases paths.len() - i,
    {
        let (next, result) = remove_recovery_row(state, i, &paths[i].2, remove, success, failure);
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(recovery_paths_result(paths@, published, remove, success, failure, out));
                assert(recovery_removals_result(source, paths@, publish, remove, success, failure, out));
                return out;
            },
            Ok(()) => {
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] recovery_removal_step(states[j], j as usize, &paths@[j].2,
                            remove, success, failure, (states[j + 1], Ok::<(), RecoveryRemovalError>(()))) by {
                        if j < previous.len() - 1 {
                            assert(recovery_removal_step(previous[j], j as usize, &paths@[j].2,
                                remove, success, failure, (previous[j + 1], Ok::<(), RecoveryRemovalError>(()))) );
                        }
                    }
                }
                state = next;
            },
        }
        i += 1;
    }
    let out = (state, Ok(()));
    assert(recovery_paths_result(paths@, published, remove, success, failure, out));
    out
}

pub enum RecoveryOption {
    HostRoot,
    Config,
    Plan,
    StepsEnvironment,
}

impl RecoveryOption {
    pub open spec fn slot(&self) -> int {
        match self {
            Self::HostRoot => 0,
            Self::Config => 1,
            Self::Plan => 2,
            Self::StepsEnvironment => 3,
        }
    }

    pub open spec fn missing(&self) -> Seq<char> {
        match self {
            Self::HostRoot => "E_CACHE_RECOVERY: missing --host-root"@,
            Self::Config => "E_CACHE_RECOVERY: missing --config"@,
            Self::Plan => "E_CACHE_RECOVERY: missing --plan"@,
            Self::StepsEnvironment => "E_CACHE_RECOVERY: missing --steps-env"@,
        }
    }
}

pub open spec fn recovery_arg_slot(text: Seq<char>) -> int {
    if text == "--host-root"@ { 0 }
    else if text == "--config"@ { 1 }
    else if text == "--plan"@ { 2 }
    else if text == "--steps-env"@ { 3 }
    else { 4 }
}

fn recovery_option(text: &str) -> (out: Option<RecoveryOption>)
    ensures match out {
        Some(key) => key.slot() == recovery_arg_slot(text@),
        None => recovery_arg_slot(text@) == 4,
    },
{
    if exec_same_text(text, "--host-root") { Some(RecoveryOption::HostRoot) }
    else if exec_same_text(text, "--config") { Some(RecoveryOption::Config) }
    else if exec_same_text(text, "--plan") { Some(RecoveryOption::Plan) }
    else if exec_same_text(text, "--steps-env") { Some(RecoveryOption::StepsEnvironment) }
    else { None }
}

pub open spec fn recovery_text(value: Option<&str>) -> Option<Seq<char>> {
    match value { None => None, Some(text) => Some(text@) }
}

/// 恢复决策的错误分类与完整缓存身份；适配器只按顺序拼接两段原文。
pub fn recovery_decision_error<'a>(error: &planner::RecoveryDecisionError, id: &'a str)
    -> (parts: [&'a str; 2])
    ensures parts == recovery_decision_parts(*error, id), parts[1]@ == id@,
        parts[0]@ == match error {
            planner::RecoveryDecisionError::MalformedOutputs =>
                "E_CACHE_RECOVERY: malformed restore outputs for "@,
            planner::RecoveryDecisionError::UnknownOutcome =>
                "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for "@,
        },
{
    let prefix = match error {
        planner::RecoveryDecisionError::MalformedOutputs =>
            "E_CACHE_RECOVERY: malformed restore outputs for ",
        planner::RecoveryDecisionError::UnknownOutcome =>
            "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for ",
    };
    [prefix, id]
}

pub struct RecoveryOptions<'a> {
    host_root: Option<&'a str>,
    config: Option<&'a str>,
    plan: Option<&'a str>,
    steps_environment: Option<&'a str>,
}

impl<'a> RecoveryOptions<'a> {
    pub closed spec fn value(&self, slot: int) -> Option<Seq<char>> {
        if slot == 0 { recovery_text(self.host_root) }
        else if slot == 1 { recovery_text(self.config) }
        else if slot == 2 { recovery_text(self.plan) }
        else if slot == 3 { recovery_text(self.steps_environment) }
        else { None }
    }

    fn empty() -> (out: Self)
        ensures forall|slot: int| 0 <= slot < 4 ==> out.value(slot).is_none(),
    {
        Self { host_root: None, config: None, plan: None, steps_environment: None }
    }

    pub fn get(&self, key: &RecoveryOption) -> (out: Option<&'a str>)
        ensures recovery_text(out) == self.value(key.slot()),
    {
        match key {
            RecoveryOption::HostRoot => self.host_root,
            RecoveryOption::Config => self.config,
            RecoveryOption::Plan => self.plan,
            RecoveryOption::StepsEnvironment => self.steps_environment,
        }
    }

    /// 真实 CLI 在原有 IO 边界逐项读取必需值。
    pub fn required(&self, key: &RecoveryOption) -> (out: Result<&'a str, &'static str>)
        ensures match out {
            Ok(text) => self.value(key.slot()) == Some(text@),
            Err(error) => self.value(key.slot()).is_none() && error@ == key.missing(),
        },
    {
        match self.get(key) {
            Some(text) => Ok(text),
            None => Err(match key {
                RecoveryOption::HostRoot => "E_CACHE_RECOVERY: missing --host-root",
                RecoveryOption::Config => "E_CACHE_RECOVERY: missing --config",
                RecoveryOption::Plan => "E_CACHE_RECOVERY: missing --plan",
                RecoveryOption::StepsEnvironment => "E_CACHE_RECOVERY: missing --steps-env",
            }),
        }
    }

    fn insert(self, key: &RecoveryOption, text: &'a str)
        -> (out: Result<Self, &'static str>)
        ensures match out {
            Ok(next) => self.value(key.slot()).is_none()
                && forall|slot: int| 0 <= slot < 4 ==> next.value(slot)
                    == if slot == key.slot() { Some(text@) } else { self.value(slot) },
            Err(error) => self.value(key.slot()).is_some()
                && error@ == "E_CACHE_RECOVERY: invalid or duplicate recovery option"@,
        },
    {
        if self.get(key).is_some() {
            return Err("E_CACHE_RECOVERY: invalid or duplicate recovery option");
        }
        let mut next = self;
        match key {
            RecoveryOption::HostRoot => next.host_root = Some(text),
            RecoveryOption::Config => next.config = Some(text),
            RecoveryOption::Plan => next.plan = Some(text),
            RecoveryOption::StepsEnvironment => next.steps_environment = Some(text),
        }
        Ok(next)
    }
}

pub open spec fn recovery_pair_slot(args: Seq<String>, pair: int) -> int {
    recovery_arg_slot(args[2 * pair]@)
}

pub open spec fn recovery_prefix_valid(args: Seq<String>, pairs: int) -> bool {
    0 <= pairs && 2 * pairs <= args.len()
        && (forall|i: int| 0 <= i < pairs ==> recovery_pair_slot(args, i) < 4)
        && (forall|i: int, j: int| 0 <= i < j < pairs
            ==> recovery_pair_slot(args, i) != recovery_pair_slot(args, j))
}

pub open spec fn recovery_options_bound(args: Seq<String>, pairs: int,
    options: &RecoveryOptions) -> bool
{
    forall|slot: int| 0 <= slot < 4 ==> (
        (options.value(slot).is_some() <==> exists|i: int| 0 <= i < pairs
            && recovery_pair_slot(args, i) == slot)
        && (forall|i: int| 0 <= i < pairs && recovery_pair_slot(args, i) == slot
            ==> options.value(slot) == Some(args[2 * i + 1]@))
    )
}

pub open spec fn recovery_args_valid(args: Seq<String>) -> bool {
    args.len() % 2 == 0 && recovery_prefix_valid(args, (args.len() / 2) as int)
}

/// IO 前解析完整键值对，拒绝未知／重复键，原样借用每个值。
pub fn parse_recovery_options<'a>(args: &'a [String])
    -> (out: Result<RecoveryOptions<'a>, &'static str>)
    ensures match out {
        Ok(options) => recovery_args_valid(args@)
            && recovery_options_bound(args@, (args.len() / 2) as int, &options),
        Err(error) => !recovery_args_valid(args@)
            && error@ == "E_CACHE_RECOVERY: invalid or duplicate recovery option"@,
    },
{
    if args.len() % 2 != 0 {
        return Err("E_CACHE_RECOVERY: invalid or duplicate recovery option");
    }
    let pairs = args.len() / 2;
    let mut options = RecoveryOptions::empty();
    let mut i = 0usize;
    while i < pairs
        invariant i <= pairs, pairs == args.len() / 2, 2 * pairs == args.len(),
            recovery_prefix_valid(args@, i as int),
            recovery_options_bound(args@, i as int, &options),
        decreases pairs - i,
    {
        let key = match recovery_option(args[2 * i].as_str()) {
            Some(key) => key,
            None => {
                proof {
                    assert(recovery_pair_slot(args@, i as int) == 4);
                    assert(!recovery_args_valid(args@)) by {
                        if recovery_args_valid(args@) {
                            assert(recovery_prefix_valid(args@, pairs as int));
                            assert(recovery_pair_slot(args@, i as int) < 4);
                        }
                    }
                }
                return Err("E_CACHE_RECOVERY: invalid or duplicate recovery option");
            },
        };
        let ghost before = options;
        let ghost slot = key.slot();
        match options.insert(&key, args[2 * i + 1].as_str()) {
            Err(error) => {
                proof {
                    let prior = choose|j: int| 0 <= j < i
                        && recovery_pair_slot(args@, j) == slot;
                    assert(recovery_pair_slot(args@, prior)
                        == recovery_pair_slot(args@, i as int));
                    assert(!recovery_args_valid(args@));
                }
                return Err(error);
            },
            Ok(next) => {
                proof {
                    assert forall|p: int, q: int| 0 <= p < q < i + 1
                        implies recovery_pair_slot(args@, p)
                            != recovery_pair_slot(args@, q) by {
                        if q == i {
                            if recovery_pair_slot(args@, p) == slot {
                                assert(before.value(slot).is_some());
                            }
                        }
                    }
                    assert forall|s: int| 0 <= s < 4 implies (
                        (next.value(s).is_some() <==> exists|p: int| 0 <= p < i + 1
                            && recovery_pair_slot(args@, p) == s)
                        && (forall|p: int| 0 <= p < i + 1
                            && recovery_pair_slot(args@, p) == s
                            ==> next.value(s) == Some(args[2 * p + 1]@))
                    ) by {
                        if s == slot {
                            assert(exists|p: int| 0 <= p < i + 1
                                && recovery_pair_slot(args@, p) == s) by {
                                assert(recovery_pair_slot(args@, i as int) == s);
                            }
                        }
                    }
                }
                options = next;
            },
        }
        i += 1;
    }
    Ok(options)
}

pub fn admit_recovery_paths(config: &str, plan: &str) -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => planner::restore_prefix_matches(config, Some(".chrono-harness/"))
            && planner::restore_prefix_matches(plan, Some(".chrono-harness/state/")),
        Err(error) => !(planner::restore_prefix_matches(config, Some(".chrono-harness/"))
            && planner::restore_prefix_matches(plan, Some(".chrono-harness/state/")))
            && error@ == "E_CACHE_RECOVERY: expected host config and retained state plan"@,
    },
{
    if !planner::restore_prefix(config, Some(".chrono-harness/"))
        || !planner::restore_prefix(plan, Some(".chrono-harness/state/")) {
        return Err("E_CACHE_RECOVERY: expected host config and retained state plan");
    }
    Ok(())
}

/// 仅完成原 pending 状态，其余原 JSON 值由适配器保留。
pub fn complete_recovery_cache(status: Option<&str>) -> (out: Option<&'static str>)
    ensures match out {
        Some(next) => recovery_text(status) == Some("pending"@) && next@ == "discarded"@,
        None => recovery_text(status) != Some("pending"@),
    },
{
    if planner::same_attempt("pending", status) { Some("discarded") } else { None }
}

fn restore_shape(null: bool, object: bool, matched: Option<(bool,bool)>)
    -> (out:(bool,bool))
    ensures out.0 == (null || object),
        out.1 == match matched { None => true, Some((n,s)) => n || s },
{
    (null || object, match matched { None => true, Some((n,s)) => n || s })
}

fn discard_warning(status:Option<&str>) -> (out:Option<&'static str>)
    ensures out == if recovery_text(status) == Some("discarded"@) { Some("discarded") } else { None },
{
    if planner::same_attempt("discarded",status) { Some("discarded") } else { None }
}

/// Both passes keep the original order. An unmatched status must leave
/// the accumulated report untouched and must not emit a per-cache event.
fn report_rows<S,X,R,W>(initial:S, rows:&[X], read:&R, apply:&W) -> (out:S)
    where R:Fn(&S,&X)->Option<&'static str>, W:Fn(S,&X,&'static str)->S,
    requires forall|s:&S,x:&X| read.requires((s,x)),
        forall|s:S,x:&X,status:&'static str| apply.requires((s,x,status)),
    ensures exists|states:Seq<S>| states.len() == rows.len()+1 && states[0] == initial
        && #[trigger] states.last() == out
        && forall|i:int| 0 <= i < rows.len() ==> (
            (#[trigger] read.ensures((&states[i],&rows@[i]),None) && states[i+1] == states[i])
            || exists|status:&'static str| #[trigger] read.ensures((&states[i],&rows@[i]),Some(status))
                && apply.ensures((states[i],&rows@[i],status),states[i+1])),
{
    let mut state = initial;
    let ghost states = seq![initial];
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i+1, states[0] == initial, states.last() == state,
            forall|s:&S,x:&X| read.requires((s,x)),
            forall|s:S,x:&X,status:&'static str| apply.requires((s,x,status)),
            forall|j:int| 0 <= j < i ==> (
                (#[trigger] read.ensures((&states[j],&rows@[j]),None) && states[j+1] == states[j])
                || exists|status:&'static str| #[trigger] read.ensures((&states[j],&rows@[j]),Some(status))
                    && apply.ensures((states[j],&rows@[j],status),states[j+1])),
        decreases rows.len()-i,
    {
        let selected = read(&state,&rows[i]);
        assert(read.ensures((&state,&rows@[i as int]),selected));
        if let Some(status) = selected {
            state = apply(state,&rows[i],status);
            assert(apply.ensures((states[i as int],&rows@[i as int],status),state));
        }
        proof { states = states.push(state); }
        i += 1;
    }
    state
}

pub struct RecoverySummary {
    changed: bool,
    warning_effect: bool,
}

/// 只借用原报告的字段和产物，不复制 JSON 或产物列表。
pub struct RecoveryCacheObservation<'a, A> {
    pub status: Option<&'a str>,
    pub outcome: Option<&'a str>,
    pub artifacts: &'a [A],
}

pub open spec fn recovery_cache_changed<A>(cache: RecoveryCacheObservation<A>) -> bool {
    recovery_text(cache.status) == Some("discarded"@)
        || recovery_text(cache.status) == Some("source-times-refreshed"@)
}

pub open spec fn recovery_cache_warns<A>(cache: RecoveryCacheObservation<A>,
    model: spec_fn(A) -> Option<Seq<char>>) -> bool
{
    recovery_text(cache.outcome) == Some("failure"@)
        || exists|index: int| 0 <= index < cache.artifacts.len()
            && #[trigger] model(cache.artifacts@[index]) == Some("removed"@)
}

proof fn recovery_any_prefix_step<A>(items: Seq<A>, index: int, effect: spec_fn(A) -> bool)
    requires 0 <= index < items.len(),
    ensures (exists|prior: int| 0 <= prior < index + 1 && #[trigger] effect(items[prior]))
        == ((exists|prior: int| 0 <= prior < index && #[trigger] effect(items[prior]))
            || effect(items[index])),
{
    if effect(items[index]) {
        assert(exists|prior: int| 0 <= prior < index + 1 && #[trigger] effect(items[prior]));
    }
    if exists|prior: int| 0 <= prior < index && #[trigger] effect(items[prior]) {
        let prior = choose|prior: int| 0 <= prior < index && #[trigger] effect(items[prior]);
        assert(effect(items[prior]));
        assert(exists|prior: int| 0 <= prior < index + 1 && #[trigger] effect(items[prior]));
    }
    if exists|prior: int| 0 <= prior < index + 1 && #[trigger] effect(items[prior]) {
        let prior = choose|prior: int| 0 <= prior < index + 1 && #[trigger] effect(items[prior]);
        if prior < index {
            assert(exists|prior: int| 0 <= prior < index && #[trigger] effect(items[prior]));
        } else {
            assert(prior == index);
        }
    }
}

fn summarize_recovery_artifacts<'a, A, R>(
    summary: RecoverySummary, artifacts: &'a [A], read: &R,
    #[cfg(verus_keep_ghost)] Ghost(model): Ghost<spec_fn(A) -> Option<Seq<char>>>,
) -> (out: RecoverySummary)
    where R: Fn(&'a A) -> Option<&'a str>,
    requires forall|artifact: &'a A| read.requires((artifact,)),
        forall|artifact: &'a A, status: Option<&'a str>|
            read.ensures((artifact,), status) ==> recovery_text(status) == model(*artifact),
    ensures out.changed() == summary.changed(),
        out.warning_effect() == (summary.warning_effect()
            || exists|index: int| 0 <= index < artifacts.len()
                && #[trigger] model(artifacts@[index]) == Some("removed"@)),
{
    let mut out = summary;
    let mut index = 0usize;
    while index < artifacts.len()
        invariant index <= artifacts.len(), out.changed() == summary.changed(),
            out.warning_effect() == (summary.warning_effect()
                || exists|prior: int| 0 <= prior < index
                    && #[trigger] model(artifacts@[prior]) == Some("removed"@)),
            forall|artifact: &'a A| read.requires((artifact,)),
            forall|artifact: &'a A, status: Option<&'a str>|
                read.ensures((artifact,), status) ==> recovery_text(status) == model(*artifact),
        decreases artifacts.len() - index,
    {
        let status = read(&artifacts[index]);
        out = out.observe_artifact(status);
        index += 1;
    }
    out
}

/// 完整遍历缓存及其原产物；摘要恰好反映全部条目的恢复效果。
pub fn summarize_recovery<'a, A, R>(
    caches: &[RecoveryCacheObservation<'a, A>], read: R,
    #[cfg(verus_keep_ghost)] Ghost(model): Ghost<spec_fn(A) -> Option<Seq<char>>>,
) -> (out: RecoverySummary)
    where R: Fn(&'a A) -> Option<&'a str>,
    requires forall|artifact: &'a A| read.requires((artifact,)),
        forall|artifact: &'a A, status: Option<&'a str>|
            read.ensures((artifact,), status) ==> recovery_text(status) == model(*artifact),
    ensures out.changed() == (exists|index: int| 0 <= index < caches.len()
            && #[trigger] recovery_cache_changed(caches@[index])),
        out.warning_effect() == (exists|index: int| 0 <= index < caches.len()
            && #[trigger] recovery_cache_warns(caches@[index], model)),
{
    let mut summary = RecoverySummary::new();
    let mut index = 0usize;
    while index < caches.len()
        invariant index <= caches.len(),
            summary.changed() == (exists|prior: int| 0 <= prior < index
                && #[trigger] recovery_cache_changed(caches@[prior])),
            summary.warning_effect() == (exists|prior: int| 0 <= prior < index
                && #[trigger] recovery_cache_warns(caches@[prior], model)),
            forall|artifact: &'a A| read.requires((artifact,)),
            forall|artifact: &'a A, status: Option<&'a str>|
                read.ensures((artifact,), status) ==> recovery_text(status) == model(*artifact),
        decreases caches.len() - index,
    {
        let cache = &caches[index];
        let observed = summary.observe_cache(cache.status, cache.outcome);
        #[cfg(verus_keep_ghost)]
        let next = summarize_recovery_artifacts(observed, cache.artifacts, &read, Ghost(model));
        #[cfg(not(verus_keep_ghost))]
        let next = summarize_recovery_artifacts(observed, cache.artifacts, &read);
        summary = next;
        proof {
            recovery_any_prefix_step(caches@, index as int,
                |cache: RecoveryCacheObservation<A>| recovery_cache_changed(cache));
            recovery_any_prefix_step(caches@, index as int,
                |cache: RecoveryCacheObservation<A>| recovery_cache_warns(cache, model));
        }
        index += 1;
    }
    summary
}

impl RecoverySummary {
    pub closed spec fn changed(&self) -> bool { self.changed }
    pub closed spec fn warning_effect(&self) -> bool { self.warning_effect }

    pub fn new() -> (out: Self)
        ensures !out.changed(), !out.warning_effect(),
    { Self { changed: false, warning_effect: false } }

    pub fn observe_cache(self, status: Option<&str>, outcome: Option<&str>) -> (out: Self)
        ensures out.changed() == (self.changed()
            || recovery_text(status) == Some("discarded"@)
            || recovery_text(status) == Some("source-times-refreshed"@)),
            out.warning_effect() == (self.warning_effect()
                || recovery_text(outcome) == Some("failure"@)),
    {
        Self {
            changed: self.changed || planner::same_attempt("discarded", status)
                || planner::same_attempt("source-times-refreshed", status),
            warning_effect: self.warning_effect || planner::same_attempt("failure", outcome),
        }
    }

    pub fn observe_artifact(self, status: Option<&str>) -> (out: Self)
        ensures out.changed() == self.changed(),
            out.warning_effect() == (self.warning_effect()
                || recovery_text(status) == Some("removed"@)),
    {
        Self {
            changed: self.changed,
            warning_effect: self.warning_effect || planner::same_attempt("removed", status),
        }
    }

    pub fn status(&self, failed: bool) -> (out: &'static str)
        ensures out@ == if failed { "failed"@ }
            else if self.changed() { "recovered"@ } else { "not-required"@ },
    {
        if failed { "failed" } else if self.changed { "recovered" } else { "not-required" }
    }

    fn report<'a>(&self, result:&'a Result<(),String>)
        -> (out:(&'static str, Option<&'a String>, bool))
        ensures out.0@ == if result.is_err() { "failed"@ }
                else if self.changed() { "recovered"@ } else { "not-required"@ },
            out.1 == match result { Ok(()) => None, Err(e) => Some(e) },
            out.2 == (result.is_ok() && self.changed() && self.warning_effect()),
    {
        let status = self.status(result.is_err());
        let error = match result { Ok(()) => None, Err(e) => Some(e) };
        (status,error,self.warning(Some(status)))
    }

    pub fn warning(&self, status: Option<&str>) -> (out: bool)
        ensures out == (recovery_text(status) == Some("recovered"@) && self.warning_effect()),
    { planner::same_attempt("recovered", status) && self.warning_effect }
}

pub open spec fn recovery_failure(result: Result<(), String>) -> Option<String> {
    match result { Ok(()) => None, Err(error) => Some(error) }
}

fn original_recovery_failure(result: Result<(), String>) -> (out: Option<String>)
    ensures out == recovery_failure(result),
{
    match result { Ok(()) => None, Err(error) => Some(error) }
}

#[verifier::prophetic]
pub open spec fn published_recovery_result<S, O, T, E, W, J, G>(
    state: S, recovery: Result<(), String>, original: O, warn: bool,
    warning: W, encode: J, recovery_error: &G, out: (S, Result<T, E>),
) -> bool
    where W: FnOnce(S, &O) -> S,
        J: FnOnce(S, O) -> (S, Result<T, E>), G: Fn(String, O) -> E,
{
    match recovery {
        Err(error) => out.0 == state && exists|rendered: E|
            #[trigger] recovery_error.ensures((error, original), rendered)
                && out.1 == Err::<T, E>(rendered),
        Ok(()) => exists|ready: S|
            (if warn { warning.ensures((state, &original), ready) }
                else { ready == state })
            && #[trigger] encode.ensures((ready, original), out),
    }
}

fn finish_published_recovery<S, O, T, E, W, J, G>(
    state: S, recovery: Result<(), String>, original: O, warn: bool,
    warning: W, encode: J, recovery_error: &G,
) -> (out: (S, Result<T, E>))
    where W: FnOnce(S, &O) -> S,
        J: FnOnce(S, O) -> (S, Result<T, E>), G: Fn(String, O) -> E,
    requires forall|state: S, original: &O| warning.requires((state, original)),
        forall|state: S, original: O| encode.requires((state, original)),
        forall|error: String, original: O| recovery_error.requires((error, original)),
    ensures published_recovery_result(state, recovery, original, warn,
        warning, encode, recovery_error, out),
{
    match recovery {
        Err(error) => {
            let rendered = recovery_error(error, original);
            assert(recovery_error.ensures((error, original), rendered));
            let out = (state, Err(rendered));
            assert(published_recovery_result(state, recovery, original, warn,
                warning, encode, recovery_error, out));
            out
        },
        Ok(()) => {
            let ready = if warn { warning(state, &original) } else { state };
            assert(if warn { warning.ensures((state, &original), ready) } else { ready == state });
            let out = encode(ready, original);
            assert(encode.ensures((ready, original), out));
            assert(published_recovery_result(state, recovery, original, warn,
                warning, encode, recovery_error, out));
            out
        },
    }
}

#[verifier::prophetic]
pub open spec fn recovery_finalization_result<S, O, T, E, R, P, W, J, F, G>(
    source: S, recovery: Result<(), String>, warn: bool,
    retain: R, pointer: P, warning: W, encode: J,
    publication_error: &F, recovery_error: &G, out: (S, Result<T, E>),
) -> bool
    where R: FnOnce(S) -> (S, Result<O, String>),
        P: FnOnce(S, &O) -> (S, Result<(), String>), W: FnOnce(S, &O) -> S,
        J: FnOnce(S, O) -> (S, Result<T, E>),
        F: Fn(Option<String>, String) -> E, G: Fn(String, O) -> E,
{
    exists|retained: S, observed: Result<O, String>|
        #[trigger] retain.ensures((source,), (retained, observed))
        && match observed {
            Err(error) => out.0 == retained && exists|rendered: E|
                #[trigger] publication_error.ensures((recovery_failure(recovery), error), rendered)
                    && out.1 == Err::<T, E>(rendered),
            Ok(original) => exists|published: S, publication: Result<(), String>|
                #[trigger] pointer.ensures((retained, &original), (published, publication))
                && match publication {
                    Err(error) => out.0 == published && exists|rendered: E|
                        #[trigger] publication_error.ensures((recovery_failure(recovery), error), rendered)
                            && out.1 == Err::<T, E>(rendered),
                    Ok(()) => published_recovery_result(published, recovery, original,
                        warn, warning, encode, recovery_error, out),
                },
        }
}

/// 保留原报告后发布指针；原恢复失败不报警或编码成功结果。
pub fn finalize_recovery<S, O, T, E, R, P, W, J, F, G>(
    source: S, recovery: Result<(), String>, warn: bool,
    retain: R, pointer: P, warning: W, encode: J,
    publication_error: &F, recovery_error: &G,
) -> (out: (S, Result<T, E>))
    where R: FnOnce(S) -> (S, Result<O, String>),
        P: FnOnce(S, &O) -> (S, Result<(), String>), W: FnOnce(S, &O) -> S,
        J: FnOnce(S, O) -> (S, Result<T, E>),
        F: Fn(Option<String>, String) -> E, G: Fn(String, O) -> E,
    requires retain.requires((source,)),
        forall|state: S, original: &O| pointer.requires((state, original)),
        forall|state: S, original: &O| warning.requires((state, original)),
        forall|state: S, original: O| encode.requires((state, original)),
        forall|recovery: Option<String>, error: String| publication_error.requires((recovery, error)),
        forall|error: String, original: O| recovery_error.requires((error, original)),
    ensures recovery_finalization_result(source, recovery, warn, retain, pointer,
        warning, encode, publication_error, recovery_error, out),
{
    let (state, retained_result) = retain(source);
    let ghost retained = state;
    let ghost observed = retained_result;
    assert(retain.ensures((source,), (retained, observed)));
    let original = match retained_result {
        Err(error) => {
            let failed = original_recovery_failure(recovery);
            return (state, Err(publication_error(failed, error)));
        },
        Ok(original) => original,
    };
    let (state, publication) = pointer(state, &original);
    let ghost published = state;
    let ghost published_result = publication;
    assert(pointer.ensures((retained, &original), (published, published_result)));
    match publication {
        Err(error) => {
            let failed = original_recovery_failure(recovery);
            (state, Err(publication_error(failed, error)))
        },
        Ok(()) => finish_published_recovery(state, recovery, original,
            warn, warning, encode, recovery_error),
    }
}

pub struct RecoveryReplay<'a> {
    pub schema: Option<&'a str>,
    pub plan_fields: Option<usize>,
    pub plan_path: Option<&'a str>,
    pub plan_sha256: Option<&'a str>,
    pub steps_sha256: Option<&'a str>,
    pub status: Option<&'a str>,
}

pub open spec fn recovery_replay_bound(report: &RecoveryReplay, path: &str,
    plan_hash: &str, steps_hash: &str) -> bool
{
    recovery_text(report.schema) == Some("chrono-cache-recovery/v1"@)
        && report.plan_fields == Some(2usize)
        && recovery_text(report.plan_path) == Some(path@)
        && recovery_text(report.plan_sha256) == Some(plan_hash@)
        && recovery_text(report.steps_sha256) == Some(steps_hash@)
}

pub open spec fn recovery_replay_completed(report: &RecoveryReplay) -> bool {
    recovery_text(report.status) == Some("recovered"@)
        || recovery_text(report.status) == Some("not-required"@)
}

/// 先核完整输入绑定，再核原终态；错误保留原件地址全文。
pub fn admit_recovery_replay<'a>(report: &RecoveryReplay, path: &str,
    plan_hash: &str, steps_hash: &str, original_path: &'a str)
    -> (out: Result<(), [&'a str; 2]>)
    ensures match out {
        Ok(()) => recovery_replay_bound(report, path, plan_hash, steps_hash)
            && recovery_replay_completed(report),
        Err(error) => if !recovery_replay_bound(report, path, plan_hash, steps_hash) {
            error[0]@ == "E_CACHE_RECOVERY: previous recovery belongs to different inputs"@
                && error[1]@ == ""@
        } else {
            !recovery_replay_completed(report)
                && error[0]@ == "E_CACHE_RECOVERY: previous attempt failed; original "@
                && error[1]@ == original_path@
        },
    },
{
    if !planner::same_attempt("chrono-cache-recovery/v1", report.schema)
        || report.plan_fields != Some(2usize)
        || !planner::same_attempt(path, report.plan_path)
        || !planner::same_attempt(plan_hash, report.plan_sha256)
        || !planner::same_attempt(steps_hash, report.steps_sha256) {
        return Err(["E_CACHE_RECOVERY: previous recovery belongs to different inputs", ""]);
    }
    if !planner::same_attempt("recovered", report.status)
        && !planner::same_attempt("not-required", report.status) {
        return Err(["E_CACHE_RECOVERY: previous attempt failed; original ", original_path]);
    }
    Ok(())
}

/// The intent and the final pointer are write-once. Neither retries nor an
/// already-occupied target may substitute for writing the encoded document.
fn publish_once<A, F, P, O, W>(path: &str, encoded: Result<Vec<u8>, String>,
    prepare: P, open: O, write: W) -> (out: Result<(), String>)
    where P: FnOnce(&str) -> Result<A, String>, O: FnOnce(A) -> Result<F, String>,
        W: FnOnce(F, Vec<u8>) -> Result<(), String>,
    requires prepare.requires((path,)), forall|target: A| open.requires((target,)),
        forall|file: F, bytes: Vec<u8>| write.requires((file, bytes)),
    ensures match encoded {
        Err(e) => out == Err::<(), String>(e),
        Ok(bytes) => exists|target: Result<A, String>| #[trigger] prepare.ensures((path,), target)
            && match target {
                Err(e) => out == Err::<(), String>(e),
                Ok(address) => exists|opened: Result<F, String>|
                    #[trigger] open.ensures((address,), opened) && match opened {
                        Err(e) => out == Err::<(), String>(e),
                        Ok(file) => write.ensures((file, bytes), out),
                    },
            },
    },
{
    let bytes = encoded?;
    let target = prepare(path)?;
    let file = open(target)?;
    write(file, bytes)
}

/// Decode the exact pointer first. Only the owner can supply its report bytes.
/// Return that pointer with the decoded report, preserving the first error.
fn retained<P, T, D, R, J>(pointer: Result<Vec<u8>, String>, decode_pointer: D,
    read: R, decode_report: J) -> (out: Result<(P, T), String>)
    where D: FnOnce(Vec<u8>) -> Result<P, String>, R: FnOnce(&P) -> Result<Vec<u8>, String>,
        J: FnOnce(Vec<u8>) -> Result<T, String>,
    requires forall|bytes: Vec<u8>| decode_pointer.requires((bytes,)),
        forall|p: &P| read.requires((p,)), forall|bytes: Vec<u8>| decode_report.requires((bytes,)),
    ensures match pointer {
        Err(e) => out == Err::<(P, T), String>(e),
        Ok(bytes) => exists|decoded: Result<P, String>| #[trigger] decode_pointer.ensures((bytes,), decoded)
            && match decoded {
                Err(e) => out == Err::<(P, T), String>(e),
                Ok(p) => exists|raw: Result<Vec<u8>, String>| #[trigger] read.ensures((&p,), raw)
                    && match raw {
                        Err(e) => out == Err::<(P, T), String>(e),
                        Ok(data) => match out {
                            Err(e) => decode_report.ensures((data,), Err::<T, String>(e)),
                            Ok((original, report)) => original == p
                                && decode_report.ensures((data,), Ok::<T, String>(report)),
                        },
                    },
            },
    },
{
    let bytes = pointer?;
    let original = decode_pointer(bytes)?;
    let raw = read(&original);
    assert(read.ensures((&original,), raw));
    let report = decode_report(raw?)?;
    Ok((original, report))
}

/// A completed, input-bound report is the only document that may be replayed.
fn replay_report<E>(report: &RecoveryReplay, path: &str, plan_hash: &str, steps_hash: &str,
    original_path: &str, encode: E) -> (out: Result<String, String>)
    where E: FnOnce(bool) -> Result<String, String>,
    requires encode.requires((true,)),
    ensures if !recovery_replay_bound(report, path, plan_hash, steps_hash) {
        out matches Err(e) && e@ == "E_CACHE_RECOVERY: previous recovery belongs to different inputs"@
    } else if !recovery_replay_completed(report) {
        out matches Err(e) && e@ == "E_CACHE_RECOVERY: previous attempt failed; original "@ + original_path@
    } else { encode.ensures((true,), out) },
{
    match admit_recovery_replay(report, path, plan_hash, steps_hash, original_path) {
        Err(parts) => {
            proof {
                if !recovery_replay_bound(report, path, plan_hash, steps_hash) {
                    reveal_strlit("");
                    assert(parts[0]@ + parts[1]@ =~= parts[0]@);
                }
            }
            Err(parts[0].to_string().concat(parts[1]))
        },
        Ok(()) => encode(true),
    }
}

enum RecoveryStart<T> {
    Replayed(String),
    Fresh(T),
}

/// A replay or entry failure cannot supply the receipt needed for a fresh
/// report. Only the confirmed absence of both paths admits step retention.
fn begin_recovery<S, T, K>(state: S, entry: Result<Option<String>, RecoveryEntryError>,
    steps: &[u8], keep: K) -> (out: (S, Result<RecoveryStart<T>, String>))
    where K: FnOnce(S, &[u8]) -> (S, Result<T, String>),
    requires keep.requires((state, steps)),
    ensures match entry {
        Err((prefix, original, suffix)) => out.0 == state && match out.1 {
            Err(e) => e@ == prefix@ + original@ + suffix@,
            _ => false,
        },
        Ok(Some(previous)) => out == (state, Ok::<RecoveryStart<T>, String>(RecoveryStart::Replayed(previous))),
        Ok(None) => match out.1 {
            Err(e) => keep.ensures((state, steps), (out.0, Err::<T, String>(e))),
            Ok(RecoveryStart::Fresh(receipt)) => keep.ensures((state, steps), (out.0, Ok::<T, String>(receipt))),
            _ => false,
        },
    },
{
    match entry {
        Err((prefix, original, suffix)) =>
            (state, Err(prefix.to_string().concat(original.as_str()).concat(suffix))),
        Ok(Some(previous)) => (state, Ok(RecoveryStart::Replayed(previous))),
        Ok(None) => {
            let (ready, result) = keep(state, steps);
            assert(keep.ensures((state, steps), (ready, result)));
            (ready, match result {
                Ok(receipt) => Ok(RecoveryStart::Fresh(receipt)),
                Err(e) => Err(e),
            })
        },
    }
}

/// Preserve the actual timestamp decision and the original error in each row.
/// Even an error must be reported before the ordered walk stops.
pub fn record_refresh<S, F>(state: S, name: &str,
    observed: Result<planner::FreshnessDecision, String>, append: F)
    -> (out: (S, Result<(), String>))
    where F: FnOnce(S, &'static str, Option<&String>) -> S,
    requires forall|status: &'static str, error: Option<&String>|
        append.requires((state, status, error)),
    ensures match out.1 {
        Ok(()) => match observed {
            Ok(planner::FreshnessDecision::AlreadyNewer) =>
                append.ensures((state, "already-newer", None::<&String>), out.0),
            Ok(planner::FreshnessDecision::Updated) =>
                append.ensures((state, "updated", None::<&String>), out.0),
            _ => false,
        },
        Err(e) => append.ensures((state, "failed", Some(&e)), out.0)
            && match observed {
                Err(original) => e == original,
                Ok(planner::FreshnessDecision::Failed) => e@ ==
                    "E_CACHE_FRESHNESS: input timestamp did not advance past restored outputs: "@ + name@,
                Ok(planner::FreshnessDecision::Retry) => e@ ==
                    "E_CACHE_FRESHNESS: invalid freshness transition: "@ + name@,
                _ => false,
            },
    },
{
    let error = match observed {
        Ok(planner::FreshnessDecision::AlreadyNewer) =>
            return (append(state, "already-newer", None), Ok(())),
        Ok(planner::FreshnessDecision::Updated) =>
            return (append(state, "updated", None), Ok(())),
        Ok(planner::FreshnessDecision::Failed) =>
            "E_CACHE_FRESHNESS: input timestamp did not advance past restored outputs: ".to_string().concat(name),
        Ok(planner::FreshnessDecision::Retry) =>
            "E_CACHE_FRESHNESS: invalid freshness transition: ".to_string().concat(name),
        Err(error) => error,
    };
    (append(state, "failed", Some(&error)), Err(error))
}

/// A failed file leaves precisely the recorded prefix including that failure.
/// Only a complete walk can publish the refreshed status.
pub fn refresh_files<S, X, B, P, E>(state: S, names: &[X], begin: B,
    visit: &P, end: E) -> (out: (S, Result<(), String>))
    where B: FnOnce(S, &'static str, usize) -> S,
        P: Fn(S, usize, &X) -> (S, Result<(), String>),
        E: FnOnce(S, &'static str) -> S,
    requires begin.requires((state, "started", names.len())),
        forall|s: S, i: usize, x: &X| visit.requires((s, i, x)),
        forall|s: S, status: &'static str| end.requires((s, status)),
    ensures exists|start: S, states: Seq<S>|
        #[trigger] begin.ensures((state, "started", names.len()), start)
        && #[trigger] recovery_plan_prefix(names@, states, start, visit)
        && match out.1 {
            Ok(()) => states.len() == names.len() + 1
                && end.ensures((states.last(), "refreshed"), out.0),
            Err(e) => states.len() <= names.len() && exists|failed: S|
                #[trigger] visit.ensures((states.last(), (states.len() - 1) as usize,
                    &names@[states.len() - 1]), (failed, Err::<(), _>(e)))
                && end.ensures((failed, "failed"), out.0),
        },
{
    let start = begin(state, "started", names.len());
    let (report, result) = plan_recovery_caches(start, names, visit);
    match result {
        Ok(()) => (end(report, "refreshed"), Ok(())),
        Err(e) => (end(report, "failed"), Err(e)),
    }
}

/// Do not mark pending rows as discarded or refresh any source after a
/// publication or removal failure. The report then contains the exact prefix.
fn after_removals<S, K, T, C, F, A>(state: S, removed: Result<(), RecoveryRemovalError>,
    refreshes: Vec<(K, T)>, complete: C, apply: &F, mark: &A) -> (out: (S, Result<(), String>))
    where C: FnOnce(S) -> S, F: Fn(S, &K, T) -> (S, Result<(), String>),
        A: Fn(S, &K, &'static str) -> S,
    requires complete.requires((state,)),
        forall|s: S, key: &K, value: T| apply.requires((s, key, value)),
        forall|s: S, key: &K, status: &'static str| mark.requires((s, key, status)),
    ensures match removed {
        Err((prefix, path, separator, error)) => out.0 == state && match out.1 {
            Err(e) => e@ == prefix@ + path@ + separator@ + error@,
            _ => false,
        },
        Ok(()) => exists|ready: S, states: Seq<S>|
            #[trigger] complete.ensures((state,), ready)
            && #[trigger] recovery_refresh_prefix(refreshes@, states, ready, apply, mark)
            && match out.1 {
                Ok(()) => states.len() == refreshes.len() + 1 && out.0 == states.last(),
                Err(error) => states.len() <= refreshes.len()
                    && recovery_refresh_step(states.last(), refreshes@[states.len() - 1],
                        apply, mark, (out.0, Err::<(), String>(error))),
            },
    },
{
    match removed {
        Err((prefix, path, separator, error)) =>
            (state, Err(prefix.to_string().concat(path.as_str()).concat(separator).concat(error.as_str()))),
        Ok(()) => {
            let ready = complete(state);
            assert(complete.ensures((state,), ready));
            run_recovery_refreshes(ready, refreshes, apply, mark)
        },
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::retention as prepared;
#[cfg(not(verus_keep_ghost))]
use crate::{decode, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, io::Write, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2206bf1b0e9475e1af85306a1e7df87e810b294f199eba554ec602e0ae4dfa7f Borrow restore key strings from the deserialized cache entry.
fn restore_prefixes(cache: &Value) -> Vec<Option<&str>> {
    cache["restore_keys"]
        .as_array()
        .into_iter()
        .flatten()
        .map(Value::as_str)
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c6da19067c74fbc0045e11bbf90621cace066905790417e4c50fae6aff67fe2 Supply JSON, owner and file IO to replay and recovery planning. Apply report_rows and RecoverySummary after removals and refreshes, then publish through finalize_recovery.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let options = parse_recovery_options(args)?;
    let root = fs::canonicalize(options.required(&RecoveryOption::HostRoot)?)
        .map_err(|e| e.to_string())?;
    let _activity = crate::retention::Session::scope(&root)?;
    let config_path = options.required(&RecoveryOption::Config)?;
    let plan_path = options.required(&RecoveryOption::Plan)?;
    admit_recovery_paths(config_path, plan_path)?;
    let plan_raw = fs::read(no_symlink_parents(&root, plan_path)?).map_err(|e| e.to_string())?;
    let plan: Value = decode(&plan_raw)?;
    let steps_raw = std::env::var(options.required(&RecoveryOption::StepsEnvironment)?)
        .map_err(|e| e.to_string())?;
    let directory = plan_path
        .rsplit_once('/')
        .ok_or("E_CACHE_RECOVERY: plan directory")?
        .0
        .to_owned()
        + "/";
    let output = format!("{directory}recovery.json");
    let intent_path = format!("{directory}recovery-intent.json");
    let plan_hash = sha256(&plan_raw);
    let binding = json!({"path":plan_path,"sha256":&plan_hash});
    let steps_hash = sha256(steps_raw.as_bytes());
    let output_file = no_symlink_parents(&root, &output)?;
    let previous = select_recovery_entry(
        (),
        std::io::ErrorKind::NotFound as u32,
        &intent_path,
        |()| {
            let observation = fs::symlink_metadata(&output_file)
                .map(|_| ())
                .map_err(|error| (error.kind() as u32, error.to_string()));
            ((), Ok(observation))
        },
        |()| {
            let observation = no_symlink_parents(&root, &intent_path).map(|path| {
                fs::symlink_metadata(path)
                    .map(|_| ())
                    .map_err(|error| (error.kind() as u32, error.to_string()))
            });
            ((), observation)
        },
        |()| {
            let result = (|| {
                let pointer = fs::read(no_symlink_parents(&root, &output)?)
                    .map_err(|e| format!("E_CACHE_RECOVERY: missing recovery result: {e}"));
                let (original, report): (prepared::Original, Value) = retained(
                    pointer,
                    |bytes| decode(&bytes),
                    |reference| prepared::read_original(&root, reference),
                    |bytes| decode(&bytes),
                )?;
                replay_report(
                    &RecoveryReplay {
                        schema: report["schema"].as_str(),
                        plan_fields: report["plan"].as_object().map(serde_json::Map::len),
                        plan_path: report["plan"]["path"].as_str(),
                        plan_sha256: report["plan"]["sha256"].as_str(),
                        steps_sha256: report["native_steps"]["sha256"].as_str(),
                        status: report["status"].as_str(),
                    },
                    plan_path,
                    &plan_hash,
                    &steps_hash,
                    &original.path,
                    |replayed| {
                        serde_json::to_string(
                            &json!({"report":original,"observation":report,"replayed":replayed}),
                        )
                        .map(|text| text + "\n")
                        .map_err(|e| e.to_string())
                    },
                )
            })();
            ((), result)
        },
    )
    .1;
    let (directory, start) =
        begin_recovery(directory, previous, steps_raw.as_bytes(), |dir, bytes| {
            let kept = super::retain_original(&root, &dir, "restore-steps", bytes);
            (dir, kept)
        });
    let steps_original = match start? {
        RecoveryStart::Replayed(text) => return Ok(text),
        RecoveryStart::Fresh(original) => original,
    };
    let publish = |path: &str, encoded: serde_json::Result<Vec<u8>>| {
        let failure = |e| format!("E_CACHE_RECOVERY: {path}: {e}");
        publish_once(
            path,
            encoded.map_err(|e| e.to_string()),
            |relative| crate::files::prepare_publication(&root, relative),
            |target| {
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(target)
                    .map_err(failure)
            },
            |mut file, bytes| file.write_all(&bytes).map_err(failure),
        )
    };
    let mut report = json!({"schema":"chrono-cache-recovery/v1","plan":binding,"native_steps":steps_original,
        "status":RecoverySummary::new().status(false),"caches":{},"error":null,
        "limits":["isolated provider restore phase, before producers", "restore classification uses provider observations, configured producer manifests check restored contents, and the native command determines build and test outcomes", "missing matched keys do not distinguish miss from backend or extraction failure", "linked worktree recovery unsupported"]});
    let result = (|| -> Result<(), String> {
        let config: super::Config =
            decode(&fs::read(no_symlink_parents(&root, config_path)?).map_err(|e| e.to_string())?)?;
        let steps: Value = preflight_recovery(
            (),
            config.recover_failed_restores,
            plan["consumer"].as_str(),
            |(), consumer| {
                let prepared =
                    super::content::matches_registered_plan(&root, &config, consumer, &plan)
                        .map(|matched| !matched);
                ((), prepared)
            },
            |()| ((), super::attempt::validate(&root, &plan, false)),
            |()| ((), decode(steps_raw.as_bytes())),
            |(), steps: &Value| ((), steps.is_object()),
        )
        .1?;
        let caches = super::ordered_caches(
            plan["caches"]
                .as_object()
                .ok_or("E_CACHE_RECOVERY: caches missing")?,
        );
        type PlanningState = (
            Value,
            Vec<(String, usize, String)>,
            Vec<(String, super::freshness::Prepared)>,
        );
        let ((updated, paths, refreshes), planned) = plan_recovery_caches(
            (std::mem::take(&mut report), vec![], vec![]),
            &caches,
            &|state, index, row: &(&String, &Value)| {
                let restore = &steps[format!("cache_{index}_restore")];
                plan_recovery_cache(
                    state,
                    index,
                    row,
                    &|state, _, &(id, cache): &(&String, &Value)| {
                        let prefixes = restore_prefixes(cache);
                        let outputs = &restore["outputs"];
                        let (outputs_is_null_or_object, matched_key_is_null_or_string) =
                            restore_shape(
                                outputs.is_null(),
                                outputs.is_object(),
                                outputs
                                    .get("cache-matched-key")
                                    .map(|key| (key.is_null(), key.is_string())),
                            );
                        let (_, reason, decision) = decide_recovery_cache(
                            (),
                            restore["outcome"].as_str(),
                            cache["key"].as_str(),
                            outputs["cache-matched-key"].as_str(),
                            &prefixes,
                            config.recover_unconfirmed_restores,
                            outputs_is_null_or_object,
                            matched_key_is_null_or_string,
                            cache["content_verification"].as_str(),
                            config.caches[id].refresh_sources,
                            id,
                            |(), key| {
                                (
                                    (),
                                    super::content::verify(&root, &directory, id, cache, key),
                                )
                            },
                            |(), value: &Value| ((), value["status"].as_str()),
                            |(), parts| ((), parts.concat()),
                        );
                        (state, reason, decision)
                    },
                    &|(mut report, paths, refreshes): PlanningState,
                      _,
                      &(id, _): &(&String, &Value),
                      reason,
                      status| {
                        report["caches"][id] = json!({
                            "restore":restore,
                            "reason":reason,"status":status,"artifacts":[]});
                        (report, paths, refreshes)
                    },
                    &|(mut report, paths, refreshes): PlanningState,
                      &(id, _): &(&String, &Value),
                      verification: Value| {
                        report["caches"][id]["verification"] = verification;
                        (report, paths, refreshes)
                    },
                    &|state, &(id, cache): &(&String, &Value)| {
                        (
                            state,
                            super::freshness::prepare(
                                &root,
                                &config.caches[id],
                                cache,
                                &plan["inputs"],
                            ),
                        )
                    },
                    &|(mut report, paths, mut refreshes): PlanningState,
                      &(id, _): &(&String, &Value),
                      refresh,
                      status| {
                        report["caches"][id]["source_freshness"] =
                            json!({"method":super::freshness::METHOD,"status":status});
                        refreshes.push((id.clone(), refresh));
                        (report, paths, refreshes)
                    },
                    &|(report, paths, refreshes): PlanningState,
                      &(id, cache): &(&String, &Value)| {
                        let artifacts: Option<Vec<_>> =
                            cache["artifacts"].as_object().map(|artifacts| {
                                artifacts
                                    .values()
                                    .map(|artifact| artifact["path"].as_str())
                                    .collect()
                            });
                        let ((report, paths), collected) = collect_recovery_artifacts(
                            (report, paths),
                            artifacts.as_deref(),
                            &|state, path| {
                                let valid = super::path(&root, path)
                                    .map(|target| target.starts_with(&root));
                                (state, valid)
                            },
                            &|(mut report, mut paths): (Value, Vec<(String, usize, String)>),
                              position,
                              path,
                              status| {
                                report["caches"][id]["artifacts"]
                                    .as_array_mut()
                                    .unwrap()
                                    .push(json!({"path":path,"status":status}));
                                paths.push((id.clone(), position, path.to_owned()));
                                (report, paths)
                            },
                        );
                        ((report, paths, refreshes), collected)
                    },
                )
            },
        );
        report = updated;
        planned?;
        // Validate the complete selected set before the first removal, and
        // publish the original plan/restore binding before touching any output.
        let (updated, removed) = run_recovery_removals(
            std::mem::take(&mut report),
            &paths,
            |report| {
                let published = publish(&intent_path, serde_json::to_vec(&report));
                (report, published)
            },
            &|report, index| {
                let removed = super::path(&root, &paths[index].2).map(|target| {
                    remove_recovery_output(
                        target,
                        std::io::ErrorKind::NotFound as u32,
                        |target| {
                            let result = fs::symlink_metadata(&target)
                                .map(|metadata| (metadata.is_dir(), metadata.is_file()))
                                .map_err(|error| (error.kind() as u32, error.to_string()));
                            (target, result)
                        },
                        |target| {
                            let result =
                                fs::remove_dir_all(&target).map_err(|error| error.to_string());
                            (target, result)
                        },
                        |target| {
                            let result =
                                fs::remove_file(&target).map_err(|error| error.to_string());
                            (target, result)
                        },
                    )
                    .1
                });
                (report, removed.and_then(std::convert::identity))
            },
            &|mut report, index, status| {
                let (id, position, _) = &paths[index];
                report["caches"][id]["artifacts"][*position]["status"] = json!(status);
                report
            },
            &|mut report, index, error| {
                let (id, position, _) = &paths[index];
                let row = &mut report["caches"][id]["artifacts"][*position];
                row["status"] = json!("failed");
                row["error"] = json!(error);
                report
            },
        );
        let (updated, refreshed) = after_removals(
            updated,
            removed,
            refreshes,
            |report| {
                report_rows(
                    report,
                    &caches,
                    &|report: &Value, &(id, _)| {
                        complete_recovery_cache(report["caches"][id]["status"].as_str())
                    },
                    &|mut report: Value, &(id, _), status| {
                        report["caches"][id]["status"] = json!(status);
                        report
                    },
                )
            },
            &|mut report: Value, id: &String, refresh| {
                let refreshed = super::freshness::apply(
                    &root,
                    refresh,
                    &mut report["caches"][id]["source_freshness"],
                );
                (report, refreshed)
            },
            &|mut report: Value, id: &String, status| {
                report["caches"][id]["status"] = json!(status);
                report
            },
        );
        report = updated;
        refreshed
    })();
    let caches: Vec<_> = report["caches"]
        .as_object()
        .unwrap()
        .values()
        .map(|cache| RecoveryCacheObservation {
            status: cache["status"].as_str(),
            outcome: cache["restore"]["outcome"].as_str(),
            artifacts: cache["artifacts"].as_array().unwrap().as_slice(),
        })
        .collect();
    let summary = summarize_recovery(&caches, |artifact| artifact["status"].as_str());
    let (status, error, warn) = summary.report(&result);
    report["status"] = json!(status);
    report["error"] = json!(error);
    let raw = serde_json::to_vec(&report).map_err(|e| e.to_string())?;
    finalize_recovery(
        report,
        result,
        warn,
        |report| {
            let original = super::retain_original(&root, &directory, "cache-recovery", &raw);
            (report, original)
        },
        |report, original| {
            let published = publish(&output, serde_json::to_vec(original));
            (report, published)
        },
        |report, original| {
            let rows = super::ordered_caches(report["caches"].as_object().unwrap());
            report_rows(
                (), &rows,
                &|_,&(_,cache)| discard_warning(cache["status"].as_str()),
                &|(),&(id,cache),status| {
                    tracing::warn!(
                        event_id = "cache.restore.recovered",
                        cache_id = id.as_str(),
                        restore_outcome = cache["restore"]["outcome"].as_str(),
                        reason = cache["reason"].as_str(),
                        verification = cache["verification"]["status"].as_str(),
                        action = status,
                        report_path = original.path.as_str(),
                        report_sha256 = original.sha256.as_str(),
                        "discarded unusable cache before registered build"
                    );
                },
            );
            eprintln!(
                "W_CACHE_RESTORE_RECOVERED: unusable restore outputs cleared before registered build; original {}",
                original.path
            );
            report
        },
        |report, original| {
            let encoded = serde_json::to_string(
                &json!({"report":original,"observation":report,"replayed":false}),
            )
            .map(|text| text + "\n")
            .map_err(|error| error.to_string());
            (report, encoded)
        },
        &|recovery, publication| {
            format!("E_CACHE_RECOVERY: recovery {recovery:?}; publication {publication}")
        },
        &|error, original: prepared::Original| format!("{error}; original {}", original.path),
    )
    .1
}
