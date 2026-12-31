//! 当前缓存格式及报告和封存共用的 planner 身份判断。
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
#[path = "archive.rs"]
mod archive;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
mod binary;
#[cfg(verus_keep_ghost)]
#[path = "files.rs"]
mod files;
#[cfg(verus_keep_ghost)]
#[path = "../examples/prepare-cargo.rs"]
mod prepare_binary;
#[cfg(verus_keep_ghost)]
#[path = "record_stage.rs"]
mod record_stage;
#[cfg(verus_keep_ghost)]
#[path = "zip_records.rs"]
mod zip_records;
#[cfg(not(verus_keep_ghost))]
pub use crate::files::{accepts_relative, read_regular};
#[cfg(verus_keep_ghost)]
pub use files::{accepts_relative, host_relative, invalid_relative_byte, read_regular};

#[cfg(verus_keep_ghost)]
#[path = "cli.rs"]
pub mod diagnostics_service;
#[cfg(verus_keep_ghost)]
#[path = "retention.rs"]
pub mod retention_service;
#[cfg(not(verus_keep_ghost))]
pub mod retention_service {
    pub use crate::retention::{
        ProgramPath, command_field, command_limits, complete_response, limits_adopted,
        program_path, retain_session, write_reserved,
    };
}

#[path = "verified_cli.rs"]
pub mod cli;
#[path = "prepare_cargo.rs"]
pub mod prepare_cargo;

#[path = "verified_content.rs"]
pub mod content_preflight;

#[cfg(verus_keep_ghost)]
#[path = "attempt.rs"]
mod attempt;
#[cfg(verus_keep_ghost)]
#[path = "recovery.rs"]
mod recovery_source;
#[cfg(not(verus_keep_ghost))]
pub use crate::attempt::{
    CacheAttemptFailure, CacheAttemptStage, accept_original, admit_attempt_inventory,
    cache_attempt_failure_fragments, cache_publication_error_fragments, check_attempt,
    confirmed_probe, existing_attempt, finalize_cache_attempt, publish_cache_plan,
    read_attempt_result, record_cache_attempt, release_cache_plan, release_custody, replay_attempt,
    replay_cache_attempt, replay_cache_result, same_attempt, start_cache_attempt, visit_attempts,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::recovery::{
    RecoveryCacheObservation, RecoveryEntryError, RecoveryOption, RecoveryOptions, RecoveryProbe,
    RecoveryRemovalError, RecoveryReplay, RecoverySummary, admit_recovery_paths,
    admit_recovery_replay, collect_recovery_artifacts, complete_recovery_cache,
    decide_recovery_cache, finalize_recovery, parse_recovery_options, plan_recovery_cache,
    plan_recovery_caches, preflight_recovery, record_refresh, recovery_decision_error,
    refresh_files, remove_recovery_output, run_recovery_refreshes, run_recovery_removals,
    select_recovery_entry, summarize_recovery,
};
#[cfg(verus_keep_ghost)]
pub use attempt::{
    CacheAttemptFailure, CacheAttemptStage, accept_original, admit_attempt_inventory,
    cache_attempt_failure_fragments, cache_publication_error_fragments, check_attempt,
    confirmed_probe, existing_attempt, finalize_cache_attempt, publish_cache_plan,
    read_attempt_result, record_cache_attempt, release_cache_plan, release_custody, replay_attempt,
    replay_cache_attempt, replay_cache_result, same_attempt, start_cache_attempt, visit_attempts,
};
#[cfg(verus_keep_ghost)]
pub use attempt::{
    attempt_inventory_result, attempt_original_error, attempt_result_forwarded,
    cache_attempt_failure_parts, cache_attempt_finalization_result, cache_plan_publication_result,
    cache_plan_release_result, cache_record_publication_result, cache_result_replay,
};
#[cfg(verus_keep_ghost)]
pub use recovery_source::*;

#[cfg(verus_keep_ghost)]
#[path = "probe.rs"]
mod probe_source;
#[cfg(not(verus_keep_ghost))]
pub use crate::probe::{ProbeError, admit_probe, dispatch_probe};
#[cfg(verus_keep_ghost)]
pub(crate) use probe_source::reobserve_fields;
#[cfg(verus_keep_ghost)]
pub use probe_source::{ProbeError, admit_probe, dispatch_probe};

#[path = "verified_text.rs"]
pub mod text;
use text::exec_same_text;

#[cfg(verus_keep_ghost)]
#[path = "document.rs"]
mod document;
#[cfg(verus_keep_ghost)]
#[path = "content.rs"]
mod native_content;
#[cfg(verus_keep_ghost)]
pub(crate) use native_content::seal_after_revalidation;
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
mod plan_source;
#[cfg(not(verus_keep_ghost))]
pub use crate::{
    ConsumerContractError, OperationError, OperationValues, RegistrationError,
    admit_artifact_binding, admit_operation_ids, check_cache_inputs, check_cache_recovery,
    check_consumer_contract, check_registration, conflicting_paths,
    content::{
        ContentEntry, InventoryError, InventoryRow, compare_rebuilt_plan, content_entry,
        content_name, include_content_child, inventory_row, publish_seal_outputs, walk_inventory,
    },
    document::{decode_document, duplicate_diagnostic},
    includes_producer, operation_values, registered_name, retain_original_bytes, select_plan_input,
    unique_known_input, use_primary_checkout, valid_operation_source,
};
#[cfg(verus_keep_ghost)]
pub(crate) use plan_source::{InputDeclaration, key_observation};
#[cfg(verus_keep_ghost)]
pub use {
    document::{decode_document, duplicate_diagnostic},
    native_content::{
        ContentEntry, InventoryError, InventoryRow, compare_rebuilt_plan, content_entry,
        content_name, include_content_child, inventory_row, publish_seal_outputs, walk_inventory,
    },
    plan_source::{
        ConsumerContractError, OperationError, OperationValues, RegistrationError,
        admit_artifact_binding, admit_operation_ids, check_cache_inputs, check_cache_recovery,
        check_consumer_contract, check_registration, conflicting_paths, includes_producer,
        operation_values, registered_name, retain_original_bytes, select_plan_input,
        unique_known_input, use_primary_checkout, valid_operation_source,
    },
};

verus! {

pub open spec fn valid_pointer_escape(raw: Seq<u8>, pos: int) -> bool
    recommends 0 <= pos < raw.len(),
{
    raw[pos] != 126 || (pos + 1 < raw.len() && (raw[pos + 1] == 48 || raw[pos + 1] == 49))
}

/// Input::JsonValue uses the string form of RFC 6901, including the empty root pointer.
pub fn json_pointer(raw: &[u8]) -> (valid: bool)
    ensures valid == ((raw@.len() == 0 || raw@[0] == 47)
        && forall|pos: int| 0 <= pos < raw@.len() ==> valid_pointer_escape(raw@, pos)),
{
    if raw.len() == 0 { return true; }
    if raw[0] != 47 { return false; }
    let mut pos = 0;
    while pos < raw.len()
        invariant raw.len() > 0, raw@[0] == 47, pos <= raw.len(),
            forall|n: int| 0 <= n < pos ==> valid_pointer_escape(raw@, n),
        decreases raw.len() - pos,
    {
        if raw[pos] == 126
            && (pos + 1 == raw.len() || (raw[pos + 1] != 48 && raw[pos + 1] != 49)) {
            assert(!valid_pointer_escape(raw@, pos as int));
            return false;
        }
        pos += 1;
    }
    true
}

pub enum ComponentError<E> {
    Link,
    Parent,
    Destination,
    Observation(E),
}

pub open spec fn component_result<E>(
    observation: Result<(bool, bool, bool), (u32, E)>, missing: u32,
    publication: bool, intermediate: bool, out: Result<(), ComponentError<E>>,
) -> bool {
    match observation {
        Ok((link, directory, file)) =>
            if link { out == Err::<(), ComponentError<E>>(ComponentError::Link) }
            else if publication && intermediate && !directory { out == Err::<(), ComponentError<E>>(ComponentError::Parent) }
            else if publication && !intermediate && !file { out == Err::<(), ComponentError<E>>(ComponentError::Destination) }
            else { out == Ok::<(), ComponentError<E>>(()) },
        Err((kind, original)) =>
            if kind == missing { out == Ok::<(), ComponentError<E>>(()) }
            else { out == Err::<(), ComponentError<E>>(ComponentError::Observation(original)) },
    }
}

/// Resolve precedence using the raw filesystem observation and preserve the original IO error.
pub fn admit_component<E>(
    observation: Result<(bool, bool, bool), (u32, E)>,
    missing: u32,
    publication: bool,
    intermediate: bool,
) -> (out: Result<(), ComponentError<E>>)
    ensures component_result(observation, missing, publication, intermediate, out),
{
    match observation {
        Ok((true, _, _)) => Err(ComponentError::Link),
        Ok((_, directory, file)) => {
            if publication && intermediate && !directory { Err(ComponentError::Parent) }
            else if publication && !intermediate && !file { Err(ComponentError::Destination) }
            else { Ok(()) }
        },
        Err((kind, error)) => if kind == missing { Ok(()) } else { Err(ComponentError::Observation(error)) },
    }
}

/// Create the parent only after the publication check and return the post-creation observation.
pub fn publication_target<S, P, E, C, M>(state: S, check: C, make_parent: M)
    -> (out: (S, Result<P, E>))
    where C: Fn(S, bool) -> (S, Result<P, E>),
          M: Fn(S, P) -> (S, Result<(), E>),
    requires forall|s:S, publication:bool| check.requires((s, publication)),
        forall|s:S, path:P| make_parent.requires((s, path)),
    ensures exists|first:(S,Result<P,E>)| #[trigger] check.ensures((state, true), first)
        && match first.1 {
            Err(error) => out == (first.0, Err::<P,E>(error)),
            Ok(path) => exists|made:(S,Result<(),E>)| #[trigger] make_parent.ensures((first.0, path), made)
                && match made.1 {
                    Err(error) => out == (made.0, Err::<P,E>(error)),
                    Ok(()) => check.ensures((made.0, false), out),
                },
        },
{
    let first = check(state, true);
    let ghost observed = first;
    assert(check.ensures((state, true), observed));
    let (state, path) = first;
    let path = match path { Ok(path) => path, Err(error) => return (state, Err(error)) };
    let made = make_parent(state, path);
    let ghost completed = made;
    assert(make_parent.ensures((state, path), completed));
    let (state, prepared) = made;
    match prepared { Err(error) => (state, Err(error)), Ok(()) => check(state, false) }
}

pub open spec fn path_line_break(byte: u8) -> bool {
    byte == 10 || byte == 13
}

pub open spec fn single_absolute_path(raw: Seq<u8>, end: int) -> bool {
    0 < end <= raw.len() && raw[0] == 47
    && (forall|i:int| 0 <= i < end ==> !path_line_break(raw[i]) && raw[i] != 0)
    && (forall|i:int| end <= i < raw.len() ==> path_line_break(raw[i]))
}

/// File-path probes run on POSIX hosts. Keep every byte except trailing CR/LF.
pub fn probe_path_end(raw: &[u8]) -> (result: Option<usize>)
    ensures
        result.is_some() ==> single_absolute_path(raw@, result.unwrap() as int),
        result.is_none() ==> forall|end:int| !single_absolute_path(raw@, end),
{
    if raw.len() == 0 || raw[0] != 47 { return None; }
    let mut end = raw.len();
    while end > 0 && (raw[end - 1] == 10 || raw[end - 1] == 13)
        invariant end <= raw.len(), raw.len() > 0, raw@[0] == 47,
            forall|i:int| end <= i < raw.len() ==> path_line_break(raw@[i]),
        decreases end,
    { end -= 1; }
    assert(end > 0);
    let mut i = 0;
    while i < end
        invariant 0 < end <= raw.len(), raw@[0] == 47, i <= end,
            !path_line_break(raw@[end - 1]),
            forall|j:int| 0 <= j < i ==> !path_line_break(raw@[j]) && raw@[j] != 0,
            forall|j:int| end <= j < raw.len() ==> path_line_break(raw@[j]),
        decreases end - i,
    {
        if raw[i] == 0 || raw[i] == 10 || raw[i] == 13 {
            assert forall|k:int| !single_absolute_path(raw@, k) by {
                if k <= i { assert(k <= end - 1 < raw.len()); }
            }
            return None;
        }
        i += 1;
    }
    Some(end)
}

pub open spec fn restore_prefix_matches(key: &str, prefix: Option<&str>) -> bool {
    match prefix {
        Some(prefix) => prefix.spec_bytes().len() > 0
            && prefix.spec_bytes().len() <= key.spec_bytes().len()
            && forall|i: int| 0 <= i < prefix.spec_bytes().len()
                ==> key.spec_bytes()[i] == prefix.spec_bytes()[i],
        None => false,
    }
}

pub fn restore_prefix(key: &str, prefix: Option<&str>) -> (matched: bool)
    ensures matched == restore_prefix_matches(key, prefix),
{
    let prefix_text = match prefix {
        Some(prefix_text) => prefix_text,
        None => return false,
    };
    let key_bytes = key.as_bytes();
    let prefix_bytes = prefix_text.as_bytes();
    if prefix_bytes.len() == 0 || prefix_bytes.len() > key_bytes.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix_bytes.len()
        invariant i <= prefix_bytes.len(), prefix_bytes.len() <= key_bytes.len(),
            prefix_bytes.len() > 0,
            prefix == Some(prefix_text),
            key_bytes@ == key.spec_bytes(), prefix_bytes@ == prefix_text.spec_bytes(),
            forall|j: int| 0 <= j < i ==> key_bytes[j] == prefix_bytes[j],
        decreases prefix_bytes.len() - i,
    {
        if key_bytes[i] != prefix_bytes[i] {
            proof {
                assert(key.spec_bytes()[i as int] != prefix_text.spec_bytes()[i as int]);
                assert(!restore_prefix_matches(key, prefix));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn compatible_restore_key(key: &str, prefixes: Seq<Option<&str>>) -> bool {
    exists|i: int| 0 <= i < prefixes.len()
        && restore_prefix_matches(key, #[trigger] prefixes[i])
}

fn compatible_restore(key: &str, prefixes: &[Option<&str>]) -> (matched: bool)
    ensures matched == compatible_restore_key(key, prefixes@),
{
    let mut i = 0;
    while i < prefixes.len()
        invariant i <= prefixes.len(),
            forall|j: int| 0 <= j < i
                ==> !restore_prefix_matches(key, #[trigger] prefixes[j]),
        decreases prefixes.len() - i,
    {
        if restore_prefix(key, prefixes[i]) {
            return true;
        }
        i += 1;
    }
    false
}

pub open spec fn restore_status_spec(
    outcome: Option<&str>, requested: Option<&str>, matched: Option<&str>,
    prefixes: Seq<Option<&str>>,
) -> Seq<char> {
    match outcome {
        Some(outcome) => if outcome@ == "success"@ {
            match matched {
                Some(key) => if key.spec_bytes().len() == 0 {
                    "miss-or-unavailable"@
                } else if match requested { Some(requested) => requested@ == key@, None => false } {
                    "exact"@
                } else if compatible_restore_key(key, prefixes) {
                    "compatible"@
                } else {
                    "incompatible"@
                },
                None => "miss-or-unavailable"@,
            }
        } else if outcome@ == "failure"@ || outcome@ == "cancelled"@ {
            "error"@
        } else if outcome@ == "skipped"@ {
            "not-attempted"@
        } else {
            "unavailable"@
        },
        None => "unavailable"@,
    }
}

pub proof fn restore_status_has_match(
    outcome: Option<&str>, requested: Option<&str>, matched: Option<&str>,
    prefixes: Seq<Option<&str>>,
)
    requires restore_status_spec(outcome, requested, matched, prefixes) == "exact"@
        || restore_status_spec(outcome, requested, matched, prefixes) == "compatible"@,
    ensures matched is Some,
{
    reveal_strlit("exact"); reveal_strlit("compatible");
    reveal_strlit("miss-or-unavailable"); reveal_strlit("error");
    reveal_strlit("not-attempted"); reveal_strlit("unavailable");
    reveal(restore_status_spec);
    assert("exact"@.len() == 5);
    assert("compatible"@.len() == 10);
    assert("unavailable"@.len() == 11);
    assert("miss-or-unavailable"@.len() == 19);
    assert("error"@.len() == 5);
    assert("not-attempted"@.len() == 13);
    assert("unavailable"@ != "exact"@ && "unavailable"@ != "compatible"@);
    assert("miss-or-unavailable"@ != "exact"@
        && "miss-or-unavailable"@ != "compatible"@);
    assert("error"@[1] != "exact"@[1]);
    assert("error"@ != "exact"@ && "error"@ != "compatible"@);
    assert("not-attempted"@ != "exact"@ && "not-attempted"@ != "compatible"@);
    if matched is None {
        match outcome {
            None => {
                assert(restore_status_spec(outcome, requested, matched, prefixes) == "unavailable"@);
                assert(false);
            },
            Some(value) => {
                if value@ == "success"@ {
                    assert(restore_status_spec(outcome, requested, matched, prefixes)
                        == "miss-or-unavailable"@);
                    assert(false);
                } else if value@ == "failure"@ || value@ == "cancelled"@ {
                    assert(false);
                } else if value@ == "skipped"@ {
                    assert(false);
                } else {
                    assert(false);
                }
            },
        }
    }
}

/// 原生恢复结果的完整文本和全部前缀共同决定原因；空／非文本前缀从不授权恢复。
pub fn restore_status(
    outcome: Option<&str>, requested: Option<&str>, matched: Option<&str>,
    prefixes: &[Option<&str>],
) -> (status: &'static str)
    ensures status@ == restore_status_spec(outcome, requested, matched, prefixes@),
{
    let outcome = match outcome {
        Some(outcome) => outcome,
        None => return "unavailable",
    };
    if exec_same_text(outcome, "success") {
        let key = match matched {
            Some(key) => key,
            None => return "miss-or-unavailable",
        };
        if key.as_bytes().len() == 0 { return "miss-or-unavailable"; }
        if let Some(requested) = requested {
            if exec_same_text(requested, key) { return "exact"; }
        }
        if compatible_restore(key, prefixes) { "compatible" } else { "incompatible" }
    } else if exec_same_text(outcome, "failure")
        || exec_same_text(outcome, "cancelled") {
        "error"
    } else if exec_same_text(outcome, "skipped") {
        "not-attempted"
    } else {
        "unavailable"
    }
}

pub fn producer_can_seal(save_on_failure: bool, outcome: Option<&str>) -> (allowed: bool)
    ensures allowed <==> match outcome {
        Some(value) => value@ == "success"@ || (save_on_failure && value@ == "failure"@),
        None => false,
    },
{
    match outcome {
        Some(value) => exec_same_text(value, "success")
            || (save_on_failure && exec_same_text(value, "failure")),
        None => false,
    }
}

pub fn refresh_sources(enabled: bool, reason: &str) -> (refresh: bool)
    ensures refresh <==> (enabled && reason@ == "compatible"@),
{
    enabled && exec_same_text(reason, "compatible")
}

/// The filesystem adapter reports observations; this function owns the
/// freshness state transition after each observation. It does not interpret
/// timestamps or filesystem errors.
pub enum FreshnessDecision { AlreadyNewer, Updated, Retry, Failed }

pub open spec fn freshness_decision_spec(
    current_newer: bool, first_newer: bool, second_newer: bool,
    second_attempted: bool,
) -> FreshnessDecision {
    if current_newer {
        FreshnessDecision::AlreadyNewer
    } else if first_newer {
        FreshnessDecision::Updated
    } else if second_attempted {
        if second_newer {
            FreshnessDecision::Updated
        } else {
            FreshnessDecision::Failed
        }
    } else {
        FreshnessDecision::Retry
    }
}

pub fn freshness_decision(
    current_newer: bool, first_newer: bool, second_newer: bool,
    second_attempted: bool,
) -> (decision: FreshnessDecision)
    ensures decision == freshness_decision_spec(
        current_newer, first_newer, second_newer, second_attempted),
{
    if current_newer {
        FreshnessDecision::AlreadyNewer
    } else if first_newer {
        FreshnessDecision::Updated
    } else if second_attempted {
        if second_newer { FreshnessDecision::Updated } else { FreshnessDecision::Failed }
    } else {
        FreshnessDecision::Retry
    }
}

/// The filesystem supplies writes and observations. The final read decides the
/// outcome even if the first read already reported a newer timestamp.
pub fn refresh_timestamp<E, W: Fn(bool) -> Result<(), E>, R: Fn(bool) -> Result<bool, E>>(
    current_newer: bool, write: W, read: R,
) -> (result: Result<FreshnessDecision, E>)
    requires forall|retry: bool| write.requires((retry,)), forall|final_read: bool| read.requires((final_read,)),
    ensures match result {
        Ok(FreshnessDecision::AlreadyNewer) => current_newer,
        Ok(FreshnessDecision::Retry) => false,
        Ok(decision) => !current_newer && write.ensures((false,), Ok(()))
            && (read.ensures((false,), Ok(true)) || (read.ensures((false,), Ok(false)) && write.ensures((true,), Ok(()))))
            && read.ensures((true,), Ok(decision == FreshnessDecision::Updated)),
        Err(e) => !current_newer && (write.ensures((false,), Err(e))
            || (write.ensures((false,), Ok(())) && (read.ensures((false,), Err(e))
                || (read.ensures((false,), Ok(false)) && write.ensures((true,), Err(e)))
                || ((read.ensures((false,), Ok(true)) || (read.ensures((false,), Ok(false)) && write.ensures((true,), Ok(()))))
                    && read.ensures((true,), Err(e)))))),
    },
{
    if current_newer { return Ok(FreshnessDecision::AlreadyNewer); }
    write(false)?;
    let first_newer = read(false)?;
    if let FreshnessDecision::Retry = freshness_decision(false, first_newer, false, false) {
        write(true)?;
    }
    let final_newer = read(true)?;
    Ok(freshness_decision(false, false, final_newer, true))
}

pub enum RecoveryAction { Keep, Discard, Refresh }

pub open spec fn content_verification_applies_spec(method: Option<&str>, reason: &str) -> bool {
    match method {
        Some(method) => method@ == "producer-manifest/v1"@
            && (reason@ == "exact"@ || reason@ == "compatible"@),
        None => false,
    }
}

impl RecoveryAction {
    pub fn discards_outputs(&self) -> (discard: bool)
        ensures discard == matches!(self, Self::Discard),
    {
        matches!(self, Self::Discard)
    }

    pub fn refreshes_sources(&self) -> (refresh: bool)
        ensures refresh == matches!(self, Self::Refresh),
    {
        matches!(self, Self::Refresh)
    }

    pub fn initial_status(&self) -> (status: &'static str)
        ensures status@ == match self {
            Self::Discard => "pending"@,
            Self::Keep | Self::Refresh => "not-required"@,
        },
    {
        if self.discards_outputs() { "pending" } else { "not-required" }
    }

    pub fn requires_content_verification(&self, method: Option<&str>, reason: &str)
        -> (required: bool)
        ensures required <==> matches!(self, Self::Keep)
            && content_verification_applies_spec(method, reason),
    {
        matches!(self, Self::Keep) && content_verification_applies(method, reason)
    }
}

pub enum RecoveryDecisionError { UnknownOutcome, MalformedOutputs }

pub open spec fn recovery_action_spec(
    outcome: Option<&str>, reason: &str, unconfirmed: bool,
    outputs_is_null_or_object: bool, matched_key_is_null_or_string: bool,
    content_method: Option<&str>, content_status: Option<&str>, refresh_enabled: bool,
) -> Result<RecoveryAction, RecoveryDecisionError> {
    let base = match outcome {
        Some(value) => if value@ == "failure"@ {
            Ok(true)
        } else if value@ == "success"@ {
            if unconfirmed {
                if !outputs_is_null_or_object || !matched_key_is_null_or_string {
                    Err(RecoveryDecisionError::MalformedOutputs)
                } else {
                    Ok(reason@ == "miss-or-unavailable"@ || reason@ == "incompatible"@)
                }
            } else {
                Ok(false)
            }
        } else if value@ == "skipped"@ {
            Ok(false)
        } else {
            Err(RecoveryDecisionError::UnknownOutcome)
        },
        None => Err(RecoveryDecisionError::UnknownOutcome),
    };
    match base {
        Err(error) => Err(error),
        Ok(true) => Ok(RecoveryAction::Discard),
        Ok(false) => {
            let verify_content = content_verification_applies_spec(content_method, reason);
            let content_matched = match content_status {
                Some(status) => status@ == "matched"@,
                None => false,
            };
            if verify_content && !content_matched {
                Ok(RecoveryAction::Discard)
            } else if refresh_enabled && reason@ == "compatible"@ {
                Ok(RecoveryAction::Refresh)
            } else {
                Ok(RecoveryAction::Keep)
            }
        }
    }
}

pub fn recovery_action(
    outcome: Option<&str>, reason: &str, unconfirmed: bool,
    outputs_is_null_or_object: bool, matched_key_is_null_or_string: bool,
    content_method: Option<&str>, content_status: Option<&str>, refresh_enabled: bool,
) -> (out: Result<RecoveryAction, RecoveryDecisionError>)
    ensures out == recovery_action_spec(
        outcome, reason, unconfirmed, outputs_is_null_or_object,
        matched_key_is_null_or_string, content_method, content_status, refresh_enabled),
{
    let discard = match outcome {
        Some(value) if exec_same_text(value, "failure") => true,
        Some(value) if exec_same_text(value, "success") => {
            if unconfirmed {
                if !outputs_is_null_or_object || !matched_key_is_null_or_string {
                    return Err(RecoveryDecisionError::MalformedOutputs);
                }
                exec_same_text(reason, "miss-or-unavailable")
                    || exec_same_text(reason, "incompatible")
            } else {
                false
            }
        }
        Some(value) if exec_same_text(value, "skipped") => false,
        Some(_) | None => return Err(RecoveryDecisionError::UnknownOutcome),
    };
    if discard {
        return Ok(RecoveryAction::Discard);
    }
    let verify_content = content_verification_applies(content_method, reason);
    if verify_content && !matches!(content_status, Some(status) if exec_same_text(status, "matched")) {
        return Ok(RecoveryAction::Discard);
    }
    if refresh_enabled && exec_same_text(reason, "compatible") {
        Ok(RecoveryAction::Refresh)
    } else {
        Ok(RecoveryAction::Keep)
    }
}

pub fn content_verification_applies(method: Option<&str>, reason: &str) -> (applies: bool)
    ensures applies == content_verification_applies_spec(method, reason),
{
    match method {
        Some(method) => exec_same_text(method, "producer-manifest/v1")
            && (exec_same_text(reason, "exact")
                || exec_same_text(reason, "compatible")),
        None => false,
    }
}

pub fn current_registration(schema: &str) -> (valid: bool)
    ensures valid <==> schema@ == "chrono-cache/v2"@,
{
    exec_same_text(schema, "chrono-cache/v2")
}

pub open spec fn current_plan_schema(schema: Option<&str>) -> bool {
    match schema {
        Some(schema) => schema@ == "chrono-cache-plan/v2"@,
        None => false,
    }
}

pub fn current_plan(schema: Option<&str>) -> (valid: bool)
    ensures valid <==> current_plan_schema(schema),
{
    match schema {
        Some(schema) => exec_same_text(schema, "chrono-cache-plan/v2"),
        None => false,
    }
}

pub open spec fn planner_identity_matches(
    declared_sha256: Option<&str>, declared_version: Option<&str>,
    observed_sha256: Option<&str>, observed_version: Option<&str>,
) -> bool {
    match (declared_sha256, declared_version, observed_sha256, observed_version) {
        (Some(ds), Some(dv), Some(os), Some(ov)) => ds@ == os@ && dv@ == ov@,
        _ => false,
    }
}

pub fn matches_planner_identity(
    declared_sha256: Option<&str>, declared_version: Option<&str>,
    observed_sha256: Option<&str>, observed_version: Option<&str>,
) -> (matched: bool)
    ensures matched <==> planner_identity_matches(
        declared_sha256, declared_version, observed_sha256, observed_version),
{
    match (declared_sha256, declared_version, observed_sha256, observed_version) {
        (Some(ds), Some(dv), Some(os), Some(ov)) =>
            exec_same_text(ds, os) && exec_same_text(dv, ov),
        _ => false,
    }
}

}
