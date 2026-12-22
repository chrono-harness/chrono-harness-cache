//! 当前缓存格式与 planner 身份的独立成功、拒绝与完整文本边界预期。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../cache/src/verified_planner.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_cache::verified_planner as policy;
use policy::content_preflight as content;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
#[path = "continuity.rs"]
mod continuity;

#[cfg(verus_keep_ghost)]
#[path = "keys.rs"]
mod keys;

#[cfg(verus_keep_ghost)]
#[path = "support/probe.rs"]
mod probe;

#[cfg(verus_keep_ghost)]
#[path = "recovery.rs"]
mod recovery_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "custody.rs"]
mod custody;

#[cfg(verus_keep_ghost)]
#[path = "support/cache_host.rs"]
mod cache_host;

#[cfg(verus_keep_ghost)]
#[path = "support/mock_owner.rs"]
mod mock_owner;

#[cfg(not(verus_keep_ghost))]
#[test]
fn preparation_stops_at_the_first_failed_host_action() {
    use policy::cli::{CargoPreparation::*, run_preparation};
    let steps = [
        Directory,
        CacheCheck,
        CacheLink,
        RunnerCheck,
        RunnerLink,
        Environment,
        Rustup,
    ];
    for stop in 0..=steps.len() {
        let seen = std::cell::RefCell::new(Vec::new());
        let exit = run_preparation(|stage| {
            let mut visits = seen.borrow_mut();
            visits.push(stage);
            if visits.len() == stop + 1 { 127 } else { 0 }
        });
        assert_eq!(exit, if stop == steps.len() { 0 } else { 127 });
        assert_eq!(*seen.borrow(), &steps[..(stop + 1).min(steps.len())]);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_connection_reuse_does_not_relaunch_or_swallow_launch_errors() {
    use policy::retention_service::retain_session;
    assert_eq!(
        retain_session::<_, (), _>(Some(9), || panic!("relaunched")),
        Ok(9)
    );
    assert_eq!(
        retain_session::<u8, _, _>(None, || Err("spawn")),
        Err("spawn")
    );
    assert_eq!(retain_session::<_, (), _>(None, || Ok(4)), Ok(4));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cargo_entry_requires_the_script_and_propagates_its_exit() {
    use policy::cli::prepare_entry;
    assert_eq!(prepare_entry(None::<u8>, |_| panic!("started")), 2);
    assert_eq!(prepare_entry(Some(7), |script| script + 1), 8);
}

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_commands_enforce_program_and_environment_fields_and_limits() {
    use policy::retention_service::{command_limits, command_field, program_path, ProgramPath};
    expect_cache_true(command_limits(&[97u8],1,67_108_864));
    expect_cache_true(!command_limits(&[],1,1));
    expect_cache_true(!command_limits(&[0u8],1,1));
    expect_cache_true(!command_limits(&[97u8],0,1));
    expect_cache_true(!command_limits(&[97u8],1,0));
    expect_cache_true(!command_limits(&[97u8],1,67_108_865));
    expect_cache_true(!command_field(&[],true));
    expect_cache_true(command_field(&[],false));
    expect_cache_true(command_field(&[61u8],false));
    expect_cache_true(!command_field(&[97u8,61u8],true));
    expect_cache_true(!command_field(&[97u8,0u8],false));
    expect_cache_true(matches!(program_path(false,false),ProgramPath::Search));
    expect_cache_true(matches!(program_path(false,true),ProgramPath::Relative));
    expect_cache_true(matches!(program_path(true,true),ProgramPath::Absolute));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_dispatch_and_retention_frame_boundaries() {
    use policy::cli::{CacheCommand, cache_command};
    use policy::retention_service::{complete_response, limits_adopted};
    expect_cache_true(matches!(cache_command(None), CacheCommand::Unknown));
    expect_cache_true(matches!(cache_command(Some("plan ")), CacheCommand::Unknown));
    expect_cache_true(matches!(cache_command(Some("plan")), CacheCommand::Plan));
    expect_cache_true(matches!(cache_command(Some("recover")), CacheCommand::Recover));
    expect_cache_true(matches!(cache_command(Some("seal")), CacheCommand::Seal));
    expect_cache_true(!complete_response(&[]));
    expect_cache_true(!complete_response(&[123u8,125u8]));
    expect_cache_true(complete_response(&[123u8,125u8,10u8]));
    expect_cache_true(!limits_adopted(None));
    expect_cache_true(!limits_adopted(Some(&false)));
    expect_cache_true(limits_adopted(Some(&true)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_checks_choose_the_first_declared_error() {
    use policy::RegistrationError::*;
    expect_cache_true(matches!(policy::check_registration(false, true, false, true, true), Some(Empty)));
    expect_cache_true(matches!(policy::check_registration(true, true, false, true, true), Some(FailedRestore)));
    expect_cache_true(matches!(policy::check_registration(true, true, true, false, true), Some(UnconfirmedRestore)));
    expect_cache_true(policy::check_registration(true, true, true, true, true).is_none());
    expect_cache_true(matches!(policy::check_cache_recovery(true, false, true, false, false), Some(SaveOnFailure)));
    expect_cache_true(matches!(policy::check_cache_recovery(false, true, true, false, false), Some(RefreshSources)));
    expect_cache_true(matches!(policy::check_cache_recovery(false, true, true, true, false), Some(VerifyContents)));
    expect_cache_true(policy::check_cache_recovery(true, true, true, true, true).is_none());
    expect_cache_true(matches!(policy::check_cache_inputs(true, true, true, false), Some(MissingCacheInputs)));
    expect_cache_true(policy::check_cache_inputs(true, true, true, true).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_relations_distinguish_missing_unused_ambiguous_and_valid_bindings() {
    use policy::ConsumerContractError::*;
    expect_cache_true(matches!(policy::check_consumer_contract(true, None), Some(Missing)));
    expect_cache_true(matches!(policy::check_consumer_contract(false, Some(1)), Some(UnusedOrEmpty)));
    expect_cache_true(matches!(policy::check_consumer_contract(true, Some(0)), Some(UnusedOrEmpty)));
    expect_cache_true(policy::check_consumer_contract(true, Some(2)).is_none());
    expect_cache_true(policy::valid_operation_source(true, true, true));
    expect_cache_true(!policy::valid_operation_source(true, true, false));
    expect_cache_true(!policy::valid_operation_source(true, false, true));
    expect_cache_true(!policy::includes_producer(true, false));
    expect_cache_true(policy::includes_producer(false, false));
    expect_cache_true(!policy::unique_known_input(true, false));
    expect_cache_true(!policy::unique_known_input(false, true));
    expect_cache_true(policy::unique_known_input(true, true));
    expect_cache_true(!policy::admit_artifact_binding(None));
    expect_cache_true(!policy::admit_artifact_binding(Some((true, true, true))));
    expect_cache_true(!policy::admit_artifact_binding(Some((false, true, false))));
    expect_cache_true(policy::admit_artifact_binding(Some((true, true, false))));
    expect_cache_true(policy::conflicting_paths(true, false) && policy::conflicting_paths(false, true));
    expect_cache_true(!policy::use_primary_checkout(true, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn operation_sources_require_text_for_each_operation() {
    broadcast use vstd::array::group_array_axioms;
    use policy::OperationError;
    let empty = policy::admit_operation_ids(&[]);
    expect_cache_true(matches!(empty, Err(OperationError::Empty)));
    let malformed = [None, Some("build.project")];
    let operations = policy::admit_operation_ids(&malformed);
    expect_cache_true(matches!(operations, Err(OperationError::NotText)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_rows_preserve_content_and_reject_unsupported_entries_before_reading() {
    use policy::{InventoryError, InventoryRow};
    let path = 7u8;
    let file = || -> (out: Result<(u8,u64,u32),u8>)
        ensures out == Ok::<(u8,u64,u32),u8>((9, 18, 0o6754)),
        { Ok((9, 18, 0o6754)) };
    let link = || -> (out: Result<u8,u8>) ensures out == Ok::<u8,u8>(13), { Ok(13) };
    let unused_file = || -> (out: Result<(u8,u64,u32),u8>) requires false, { panic!() };
    let unused_link = || -> (out: Result<u8,u8>) requires false, { panic!() };
    assert(0o6754u32 & 0o111u32 == 0o110u32) by(bit_vector);
    let file_row = policy::inventory_row(&path, (true,false,false), file, unused_link);
    expect_cache_true(matches!(file_row, Ok(InventoryRow::File { sha256: 9, bytes: 18, executable: 0o110 })));
    let link_row = policy::inventory_row(&path, (false,true,false), unused_file, link);
    expect_cache_true(matches!(link_row, Ok(InventoryRow::Symlink { target: 13 })));
    let directory = policy::inventory_row(&path, (false,false,true), unused_file, unused_link);
    expect_cache_true(matches!(directory, Ok(InventoryRow::Directory)));
    let unsupported = policy::inventory_row(&path, (false,false,false), unused_file, unused_link);
    expect_cache_true(matches!(unsupported, Err(InventoryError::Unsupported(v)) if *v == 7));
    let failed = || -> (out: Result<u8,u8>) ensures out == Err::<u8,u8>(17), { Err(17) };
    let failure = policy::inventory_row(&path, (false,true,false), unused_file, failed);
    expect_cache_true(matches!(failure, Err(InventoryError::Observation(17))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_root_rejection_and_metadata_error_precede_the_walk() {
    use policy::{InventoryError, InventoryRow};
    let observe = |_path: &u8| -> Result<(u8,InventoryRow<u8,u8>),u8> { Err(98) };
    let open = |_path: &u8| -> Result<u8,u8> { Err(97) };
    let next = |_directory: u8| -> (u8,Result<Option<(u8,bool)>,u8>) { (0,Err(96)) };
    let bad_root = policy::walk_inventory(0,Ok(false),observe,open,next);
    expect_cache_true(matches!(bad_root,Err(InventoryError::RootType)));
    let failed_root = policy::walk_inventory(0,Err(21),observe,open,next);
    expect_cache_true(matches!(failed_root,Err(InventoryError::Observation(21))));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_uses_the_observed_entry_and_excludes_only_its_own_marker() {
    expect_cache_true(matches!(policy::content_entry(true, false, false), policy::ContentEntry::File));
    expect_cache_true(matches!(policy::content_entry(false, true, false), policy::ContentEntry::Symlink));
    expect_cache_true(matches!(policy::content_entry(false, false, true), policy::ContentEntry::Directory));
    expect_cache_true(matches!(policy::content_entry(false, false, false), policy::ContentEntry::Unsupported));
    expect_cache_true(!policy::include_content_child(true, true));
    expect_cache_true(policy::include_content_child(false, true));
    expect_cache_true(policy::include_content_child(true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retaining_an_original_preserves_the_actual_write_read_and_open_errors() {
    let write_failure = |_file: u8| -> (out: Result<(), String>)
        ensures match out { Err(e) => e@ == "write error"@, _ => false },
        { Err("write error".to_string()) };
    let unused_read = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(true),
        { Ok(true) };
    let render = |_error: u8| -> (out: String)
        ensures out@ == "E_CACHE_ORIGINAL: open error"@,
        { "E_CACHE_ORIGINAL: open error".to_string() };
    let write = policy::retain_original_bytes(Ok(7u8), 1, write_failure, unused_read, render);
    expect_cache_true(matches!(write, Err(e) if policy::same_attempt(&e, Some("write error"))));

    let no_file = |_file: u8| -> (out: Result<(), String>) ensures out == Ok::<(), String>(()), { Ok(()) };
    let opened = Err((1u32, 3u8));
    let matched = policy::retain_original_bytes(opened, 1, no_file, unused_read, render);
    expect_cache_true(matches!(matched, Ok(())));
    let differs = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(false),
        { Ok(false) };
    let mismatched = policy::retain_original_bytes(opened, 1, no_file, differs, render);
    expect_cache_true(matches!(mismatched, Err(e) if policy::same_attempt(&e,
        Some("E_CACHE_ORIGINAL: retained original differs"))));

    let read_failure = || -> (out: Result<bool, String>)
        ensures match out { Err(e) => e@ == "read error"@, _ => false },
        { Err("read error".to_string()) };
    let unreadable = policy::retain_original_bytes(opened, 1, no_file, read_failure, render);
    expect_cache_true(matches!(unreadable, Err(e) if policy::same_attempt(&e, Some("read error"))));
    let denied = policy::retain_original_bytes(Err((2, 3u8)), 1, no_file, unused_read, render);
    expect_cache_true(matches!(denied, Err(e) if policy::same_attempt(&e,
        Some("E_CACHE_ORIGINAL: open error"))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn new_observations_and_saved_inputs_have_distinct_sources() {
    let check = |value: &u8| -> (r: Result<bool,String>) ensures r == Ok::<bool,String>(*value == 17), { Ok(*value == 17) };
    let adopt = |value: u8| -> (v: u8) ensures v == value, { value };
    let observe = || -> (r: Result<u8,String>) ensures r == Ok::<u8,String>(41), { Ok(41) };
    let unused = || -> (r: Result<u8,String>) requires false, { panic!() };
    expect_cache_true(matches!(policy::select_plan_input(None,check,adopt,observe),Ok(41u8)));
    expect_cache_true(matches!(policy::select_plan_input(Some(Some(17u8)),check,adopt,unused),Ok(17u8)));
    let missing = policy::select_plan_input(Some(None::<u8>),check,adopt,unused);
    expect_cache_true(matches!(missing,Err(e) if policy::same_attempt(&e,Some("E_CACHE_RECOVERY: missing original input"))));
    let changed = policy::select_plan_input(Some(Some(9u8)),check,adopt,unused);
    expect_cache_true(matches!(changed,Err(e) if policy::same_attempt(&e,Some("E_CACHE_RECOVERY: original input declaration differs"))));
    let failed = |_v: &u8| -> (r: Result<bool,String>) ensures match r {Err(e)=>e@=="encode"@,_=>false}, { Err("encode".to_string()) };
    expect_cache_true(matches!(policy::select_plan_input(Some(Some(9u8)),failed,adopt,unused),Err(e) if policy::same_attempt(&e,Some("encode"))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn document_decode_preserves_each_error_and_only_reformats_decodable_duplicate_keys() {
    let convert = |v:u8| -> (r: Result<u8,u8>) ensures r == (if v==2 { Err::<u8,u8>(12) } else { Ok::<u8,u8>(v) }), { if v==2 {Err(12)} else {Ok(v)} };
    let decode = |v:u8| -> (r: Result<u8,u8>) ensures r == (if v==3 { Err::<u8,u8>(13) } else { Ok::<u8,u8>(v) }), { if v==3 {Err(13)} else {Ok(v)} };
    expect_cache_true(matches!(policy::decode_document(Err(11u8),convert,decode),Err(11u8)));
    expect_cache_true(matches!(policy::decode_document(Ok(2u8),convert,decode),Err(12u8)));
    expect_cache_true(matches!(policy::decode_document(Ok(3u8),convert,decode),Err(13u8)));
    expect_cache_true(matches!(policy::decode_document(Ok(7u8),convert,decode),Ok(7u8)));
    let key = |v:u8| -> (r: Option<u8>) ensures r == (if v==5 {Some(9u8)}else{None}), {if v==5 {Some(9)}else{None}};
    let format = |v:u8,l:u8| -> (r:(u8,u8)) ensures r==(v,l), {(v,l)};
    expect_cache_true(policy::duplicate_diagnostic(None,key,format).is_none());
    expect_cache_true(policy::duplicate_diagnostic(Some((6u8,2u8)),key,format).is_none());
    expect_cache_true(matches!(policy::duplicate_diagnostic(Some((5u8,2u8)),key,format),Some((9u8,2u8))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn compare_rebuilt_plan_uses_recorded_planner_and_current_plan_fields() {
    let bind=|plan:(u8,u8), original:u8| -> (r:(u8,u8)) ensures r==(plan.0,original), {(plan.0,original)};
    let compare=|plan:(u8,u8)| -> (r:bool) ensures r==(plan==(7u8,9u8)), {plan.0==7 && plan.1==9};
    expect_cache_true(matches!(policy::compare_rebuilt_plan(Ok::<_,u8>((7u8,2u8)),9u8,bind,compare),Ok(true)));
    expect_cache_true(matches!(policy::compare_rebuilt_plan(Ok::<_,u8>((6u8,2u8)),9u8,bind,compare),Ok(false)));
    expect_cache_true(matches!(policy::compare_rebuilt_plan(Err(13u8),9u8,bind,compare),Err(13u8)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_confirmed_success_forwards_the_selected_probe_input() {
    use policy::{admit_probe, ProbeError};
    let (terminal, result) = admit_probe(Err(17u8), 23, Some(9), true, true, 41u8);
    expect_cache_true(!terminal && matches!(result, Err(ProbeError::Launch(17u8))));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), 23, None, false, true, 41u8);
    expect_cache_true(!terminal && matches!(result, Err(ProbeError::Unknown)));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), -1, None, true, false, 41u8);
    expect_cache_true(!terminal && matches!(result, Err(ProbeError::Unknown)));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), -1, Some(9), true, false, 41u8);
    expect_cache_true(terminal && matches!(result, Err(ProbeError::Failed)));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), 23, None, true, false, 41u8);
    expect_cache_true(terminal && matches!(result, Err(ProbeError::Failed)));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), 0, None, true, true, 41u8);
    expect_cache_true(terminal && matches!(result, Err(ProbeError::Failed)));
    let (terminal, result) = admit_probe(Ok::<(), u8>(()), 0, None, true, false, 41u8);
    expect_cache_true(terminal && matches!(result, Ok(41u8)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn refresh_uses_the_last_timestamp_and_propagates_the_actual_write_error() {
    let ok = |_stage: bool| -> (r: Result<(), u8>) ensures r == Ok::<(), u8>(()), { Ok(()) };
    let reverted = |final_read: bool| -> (r: Result<bool, u8>) ensures r == Ok::<bool, u8>(!final_read), { Ok(!final_read) };
    let result = policy::refresh_timestamp(false, ok, reverted);
    expect_cache_true(matches!(result, Ok(policy::FreshnessDecision::Failed)));
    let coarse = |retry: bool| -> (r: Result<(), u8>) ensures r == (if retry { Err::<(), u8>(9u8) } else { Ok::<(), u8>(()) }), { if retry { Err(9) } else { Ok(()) } };
    let stale = |_stage: bool| -> (r: Result<bool, u8>) ensures r == Ok::<bool, u8>(false), { Ok(false) };
    let retry_failure = policy::refresh_timestamp(false, coarse, stale);
    expect_cache_true(matches!(retry_failure, Err(9u8)));
    let unneeded = |_stage: bool| -> (r: Result<(), u8>) ensures r == Err::<(), u8>(3u8), { Err(3) };
    let unchanged = policy::refresh_timestamp(true, unneeded, stale);
    expect_cache_true(matches!(unchanged, Ok(policy::FreshnessDecision::AlreadyNewer)));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn cli_preserves_program_argument_coordinates_and_original_bytes() {
    broadcast use vstd::array::group_array_axioms;
    let raw = [0xffu8, 0xa0];
    let program = policy::cli::argument(0, Some("cache"), &[99u8, 97, 99, 104, 101]);
    expect_cache_true(matches!(program, Ok(None)));
    let value = "α\n";
    let argument = policy::cli::argument(1, Some(value), &[0xceu8, 0xb1, 10]);
    expect_cache_true(matches!(argument, Ok(Some(s)) if policy::same_attempt(value, Some(s))));
    let program = policy::cli::argument(0, None, &raw);
    expect_cache_true(matches!(program, Err((0, None, b)) if b.len() == 2 && b[0] == 0xff && b[1] == 0xa0));
    let argument = policy::cli::argument(4, None, &raw);
    expect_cache_true(matches!(argument, Err((4, Some(3), b)) if b.len() == 2 && b[0] == 0xff && b[1] == 0xa0));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cli_writes_the_original_to_the_selected_stream_and_observes_diagnostic_errors() {
    let stdout = |_state: (u8, u8), b: &u8| -> (v: (u8, u8)) ensures v == (1u8, *b), { (1, *b) };
    let stderr = |_state: (u8, u8), b: &u8| -> (v: (u8, u8)) ensures v == (2u8, *b), { (2, *b) };
    let (stream, ok) = policy::cli::output((0, 0), Ok::<u8, u8>(42), stdout, stderr);
    expect_cache_true(stream.0 == 1 && stream.1 == 42 && matches!(ok, Ok(0)));
    let sink_failure = |e: u8| -> (r: Result<(), u8>) ensures r == Err::<(), u8>(e), { Err(e) };
    expect_cache_true(matches!(policy::cli::finish_business(ok, sink_failure), Ok(0)));
    let (stream, failed) = policy::cli::output((0, 0), Err::<u8, u8>(17), stdout, stderr);
    expect_cache_true(stream.0 == 2 && stream.1 == 17 && matches!(failed, Err(17)));
    let written = |_error: u8| -> (r: Result<(), u8>) ensures r == Ok::<(), u8>(()), { Ok(()) };
    expect_cache_true(matches!(policy::cli::finish_business(failed, written), Ok(2)));
    expect_cache_true(matches!(policy::cli::finish_business(failed, sink_failure), Err(17)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cli_sink_status_preserves_failure_overrides_and_unexpected_originals() {
    expect_cache_true(matches!(policy::cli::diagnostics_exit(0, Some(0)), Ok(0)));
    expect_cache_true(matches!(policy::cli::diagnostics_exit(0, Some(2)), Ok(2)));
    expect_cache_true(matches!(policy::cli::diagnostics_exit(2, Some(2)), Ok(2)));
    expect_cache_true(matches!(policy::cli::diagnostics_exit(2, Some(0)), Err(Some(0))));
    expect_cache_true(matches!(policy::cli::diagnostics_exit(0, Some(73)), Err(Some(73))));
    expect_cache_true(matches!(policy::cli::diagnostics_exit(0, None), Err(None)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn content_rows_preserve_each_result_and_every_prior_failure() {
    let same = |a: u64, b: u64| -> (answer: bool) ensures answer == (a == b), { a == b };
    let mut all = true;
    let first = content::observe_manifest(&mut all, Some(2u64), Some(2u64), same);
    if !(first && all) { panic!(); }
    let missing = content::observe_manifest(&mut all, None, Some(2u64), same);
    if !(!missing && !all) { panic!(); }
    let later = content::observe_manifest(&mut all, Some(4u64), Some(4u64), same);
    if !(later && !all) { panic!(); }
    let mut fresh = true;
    let absent_marker = content::observe_manifest(&mut fresh, Some(2u64), None, same);
    if !(!absent_marker && !fresh) { panic!(); }
    let mut changed = true;
    let mismatch = content::observe_manifest(&mut changed, Some(2u64), Some(3u64), same);
    if !(!mismatch && !changed) { panic!(); }
}


fn admitted_json_pointers_bind_every_escape(raw: &[u8], i: usize)
    requires i < raw.len(),
{
    let accepted = policy::json_pointer(raw);
    if accepted {
        assert(raw[0] == 47);
        assert(policy::valid_pointer_escape(raw@, i as int));
        if raw[i] == 126 {
            assert(i + 1 < raw.len() && (raw[i + 1] == 48 || raw[i + 1] == 49));
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn planner_accepts_root_and_escaped_members_but_rejects_a_late_bad_escape() {
    expect_cache_true(policy::json_pointer(&[]));
    expect_cache_true(policy::json_pointer(&[47, 126, 49, 47, 126, 48, 195, 169]));
    let bad = [47, 126, 48, 47, 126, 50];
    let short = [47, 126];
    assert(!policy::valid_pointer_escape(bad@, 4));
    assert(!policy::valid_pointer_escape(short@, 1));
    expect_cache_true(!policy::json_pointer(&bad));
    expect_cache_true(!policy::json_pointer(&short));
}

fn record_publication_case(failure: u8, identity: usize, raw: &str,
    temporary: &str, parent_path: &str, stage_error: &str)
    requires failure <= 7,
{
    let encode = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<String, String>))
        ensures publication_event.ensures((trace, 1, identity, raw), out.0),
            match out.1 {
                Err(error) => failure == 1 && error@ == stage_error@,
                Ok(value) => failure != 1 && value@ == raw@,
            },
    {
        (publication_event(trace, 1, identity, raw),
            if failure == 1 { Err(stage_error.to_string()) } else { Ok(raw.to_string()) })
    };
    let write = |trace: PublicationTrace, bytes: &String|
        -> (out: (PublicationTrace, Result<String, String>))
        ensures out.0@.len() == trace@.len() + 1 && out.0@.drop_last() == trace@
            && out.0@.last().0 == 2 && out.0@.last().1 == identity && out.0@.last().2@ == bytes@,
            match out.1 {
                Err(error) => failure == 2 && error@ == stage_error@,
                Ok(value) => failure != 2 && value@ == temporary@,
            },
    {
        (publication_event(trace, 2, identity, bytes.as_str()),
            if failure == 2 { Err(stage_error.to_string()) } else { Ok(temporary.to_string()) })
    };
    let link = |trace: PublicationTrace, path: &String|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures out.0@.len() == trace@.len() + 1 && out.0@.drop_last() == trace@
            && out.0@.last().0 == 3 && out.0@.last().1 == identity && out.0@.last().2@ == path@,
            match out.1 {
                Err(error) => failure == 3 && error@ == stage_error@,
                Ok(()) => failure != 3,
            },
    {
        (publication_event(trace, 3, identity, path.as_str()),
            if failure == 3 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let remove = |trace: PublicationTrace, path: &String|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures out.0@.len() == trace@.len() + 1 && out.0@.drop_last() == trace@
            && out.0@.last().0 == 4 && out.0@.last().1 == identity && out.0@.last().2@ == path@,
            match out.1 {
                Err(error) => failure == 4 && error@ == stage_error@,
                Ok(()) => failure != 4,
            },
    {
        (publication_event(trace, 4, identity, path.as_str()),
            if failure == 4 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let parent = |trace: PublicationTrace| -> (out: (PublicationTrace, Option<String>))
        ensures publication_event.ensures((trace, 5, identity, parent_path), out.0),
            match out.1 {
                None => failure == 5,
                Some(value) => failure != 5 && value@ == parent_path@,
            },
    {
        (publication_event(trace, 5, identity, parent_path),
            if failure == 5 { None } else { Some(parent_path.to_string()) })
    };
    let open = |trace: PublicationTrace, path: String|
        -> (out: (PublicationTrace, Result<usize, String>))
        ensures out.0@.len() == trace@.len() + 1 && out.0@.drop_last() == trace@
            && out.0@.last().0 == 6 && out.0@.last().1 == identity && out.0@.last().2@ == path@,
            match out.1 {
                Err(error) => failure == 6 && error@ == stage_error@,
                Ok(file) => failure != 6 && file == identity,
            },
    {
        (publication_event(trace, 6, identity, path.as_str()),
            if failure == 6 { Err(stage_error.to_string()) } else { Ok(identity) })
    };
    let sync = |trace: PublicationTrace, file: usize|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures publication_event.ensures((trace, 7, file, raw), out.0),
            match out.1 {
                Err(error) => failure == 7 && error@ == stage_error@,
                Ok(()) => failure != 7,
            },
    {
        (publication_event(trace, 7, file, raw),
            if failure == 7 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let initial = publication_event(Vec::new(), 99, identity, stage_error);
    let (trace, result) = policy::record_cache_attempt(initial,
        encode, write, link, remove, parent, open, sync);
    let calls = if failure == 0 { 7usize } else { failure as usize };
    expect_cache_true(trace.len() == calls + 1);
    expect_cache_true(trace[0].0 == 99 && trace[0].1 == identity);
    expect_restore_text(trace[0].2.as_str(), stage_error);
    expect_cache_true(trace[1].0 == 1 && trace[1].1 == identity);
    expect_restore_text(trace[1].2.as_str(), raw);
    if calls >= 2 {
        expect_cache_true(trace[2].0 == 2 && trace[2].1 == identity);
        expect_restore_text(trace[2].2.as_str(), raw);
    }
    if calls >= 3 {
        expect_cache_true(trace[3].0 == 3 && trace[3].1 == identity);
        expect_restore_text(trace[3].2.as_str(), temporary);
    }
    if calls >= 4 {
        expect_cache_true(trace[4].0 == 4 && trace[4].1 == identity);
        expect_restore_text(trace[4].2.as_str(), temporary);
    }
    if calls >= 5 {
        expect_cache_true(trace[5].0 == 5 && trace[5].1 == identity);
        expect_restore_text(trace[5].2.as_str(), parent_path);
    }
    if calls >= 6 {
        expect_cache_true(trace[6].0 == 6 && trace[6].1 == identity);
        expect_restore_text(trace[6].2.as_str(), parent_path);
    }
    if calls >= 7 {
        expect_cache_true(trace[7].0 == 7 && trace[7].1 == identity);
        expect_restore_text(trace[7].2.as_str(), raw);
    }
    match result {
        Ok(()) => expect_cache_true(failure == 0),
        Err(error) => {
            expect_cache_true(failure != 0);
            expect_restore_text(error.as_str(), if failure == 5 {
                "E_CACHE_ATTEMPT: record parent"
            } else { stage_error });
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn record_publication_keeps_every_stage_prefix_and_payload() {
    let mut failure = 0u8;
    while failure <= 7
        invariant failure <= 8,
        decreases 8 - failure,
    {
        record_publication_case(failure, 0, "", "", "", "");
        record_publication_case(failure, usize::MAX, "raw/λ\0\n", "writing/λ\0\n",
            "parent/λ\0\n", "stage; error/λ\0\n");
        record_publication_case(failure, 0, "raw", "different temporary", "different parent", "error");
        failure += 1;
    }
}

fn attempt_finalization_case(terminal: bool, original_failure: bool, failure: u8,
    identity: usize, original_error: &str, stage_error: &str)
    requires failure <= 4,
{
    let record = |trace: PublicationTrace, actual: &Result<usize, String>|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 1,
            match actual {
                Ok(value) => out.0@.last().1 == *value && out.0@.last().2@ == ""@,
                Err(error) => out.0@.last().1 == 0 && out.0@.last().2@ == error@,
            },
            match out.1 {
                Err(error) => failure == 1 && error@ == stage_error@,
                Ok(()) => failure != 1,
            },
    {
        let (value, text) = match actual {
            Ok(value) => (*value, ""), Err(error) => (0, error.as_str()),
        };
        (publication_event(trace, 1, value, text),
            if failure == 1 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let digest = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<usize, String>))
        ensures publication_event.ensures((trace, 2, identity, stage_error), out.0),
            match out.1 {
                Err(error) => failure == 2 && error@ == stage_error@,
                Ok(value) => failure != 2 && value == identity,
            },
    {
        (publication_event(trace, 2, identity, stage_error),
            if failure == 2 { Err(stage_error.to_string()) } else { Ok(identity) })
    };
    let seal = |trace: PublicationTrace, hash: &usize|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures publication_event.ensures((trace, 3, *hash, stage_error), out.0),
            match out.1 {
                Err(error) => failure == 3 && error@ == stage_error@,
                Ok(()) => failure != 3,
            },
    {
        (publication_event(trace, 3, *hash, stage_error),
            if failure == 3 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let release = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<(), String>))
        ensures publication_event.ensures((trace, 4, identity, original_error), out.0),
            match out.1 {
                Err(error) => failure == 4 && error@ == stage_error@,
                Ok(()) => failure != 4,
            },
    {
        (publication_event(trace, 4, identity, original_error),
            if failure == 4 { Err(stage_error.to_string()) } else { Ok(()) })
    };
    let result = if original_failure { Err(original_error.to_string()) } else { Ok(identity) };
    let initial = publication_event(Vec::new(), 99, identity, original_error);
    let (state, result) = policy::finalize_cache_attempt(initial, terminal, result, record, digest, seal, release);
    let trace = match state {
        policy::CacheAttemptStage::BeforeSeal(trace) => {
            expect_cache_true(failure == 1 || !terminal || failure == 2);
            trace
        },
        policy::CacheAttemptStage::AfterSeal(trace) => {
            expect_cache_true(terminal && failure != 1 && failure != 2);
            trace
        },
    };
    let calls = if failure == 1 || !terminal { 1usize }
        else if failure == 2 { 2usize }
        else if failure == 3 || !original_failure { 3usize } else { 4usize };
    expect_cache_true(trace.len() == calls + 1);
    expect_cache_true(trace[0].0 == 99 && trace[0].1 == identity);
    expect_restore_text(trace[0].2.as_str(), original_error);
    expect_cache_true(trace[1].0 == 1);
    expect_cache_true(trace[1].1 == if original_failure { 0 } else { identity });
    expect_restore_text(trace[1].2.as_str(), if original_failure { original_error } else { "" });
    if calls > 1 {
        expect_cache_true(trace[2].0 == 2 && trace[2].1 == identity);
        expect_restore_text(trace[2].2.as_str(), stage_error);
    }
    if calls > 2 {
        expect_cache_true(trace[3].0 == 3 && trace[3].1 == identity);
        expect_restore_text(trace[3].2.as_str(), stage_error);
    }
    if calls > 3 {
        expect_cache_true(trace[4].0 == 4 && trace[4].1 == identity);
        expect_restore_text(trace[4].2.as_str(), original_error);
    }
    match result {
        Ok(actual) => {
            expect_cache_true(!original_failure && failure != 1
                && (!terminal || (failure != 2 && failure != 3)));
            expect_cache_true(actual == identity);
        },
        Err(policy::CacheAttemptFailure::Recording(actual, original)) => {
            expect_cache_true(failure == 1);
            expect_restore_text(actual.as_str(), stage_error);
            match original {
                Some(error) => {
                    expect_cache_true(original_failure);
                    expect_restore_text(error.as_str(), original_error);
                },
                None => expect_cache_true(!original_failure),
            }
        },
        Err(policy::CacheAttemptFailure::Sealing(actual, original)) => {
            expect_cache_true(terminal && failure == 3);
            expect_restore_text(actual.as_str(), stage_error);
            match original {
                Some(error) => {
                    expect_cache_true(original_failure);
                    expect_restore_text(error.as_str(), original_error);
                },
                None => expect_cache_true(!original_failure),
            }
        },
        Err(policy::CacheAttemptFailure::Original(actual)) => {
            expect_cache_true((terminal && failure == 2)
                || (original_failure && failure != 1 && (!terminal || failure != 3)));
            let expected = if terminal && (failure == 2 || failure == 4) { stage_error } else { original_error };
            expect_restore_text(actual.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn attempt_finalization_keeps_results_and_stops_after_the_first_failed_stage() {
    let mut failure = 0u8;
    while failure <= 4
        invariant failure <= 5,
        decreases 5 - failure,
    {
        attempt_finalization_case(false, false, failure, usize::MAX, "original/λ\0\n", "stage/λ\0\n");
        attempt_finalization_case(false, true, failure, usize::MAX, "original/λ\0\n", "stage/λ\0\n");
        attempt_finalization_case(true, false, failure, 0, "", "");
        attempt_finalization_case(true, true, failure, 0, "original/λ\0\n", "stage/λ\0\n");
        attempt_finalization_case(false, true, failure, 0, "", "");
        attempt_finalization_case(true, true, failure, usize::MAX, "", "");
        failure += 1;
    }
}

fn attempt_finalization_diagnostic_case(kind: u8, relative: &str, original: &str, publication: &str)
    requires kind <= 4,
{
    let error = if kind == 0 { policy::CacheAttemptFailure::Original(original.to_string()) }
        else if kind == 1 { policy::CacheAttemptFailure::Recording(publication.to_string(), None) }
        else if kind == 2 { policy::CacheAttemptFailure::Recording(publication.to_string(), Some(original.to_string())) }
        else if kind == 3 { policy::CacheAttemptFailure::Sealing(publication.to_string(), None) }
        else { policy::CacheAttemptFailure::Sealing(publication.to_string(), Some(original.to_string())) };
    let parts = policy::cache_attempt_failure_fragments(relative, &error);
    let expected = if kind == 0 { [original, "", "", "", "", "", ""] }
        else if kind == 1 { ["E_CACHE_ATTEMPT: result publication: ", publication, "; original ", relative, "", "", ""] }
        else if kind == 2 { [original, "; result publication: ", publication, "; attempt ", relative, "", ""] }
        else if kind == 3 { ["", "", "E_CACHE_ATTEMPT: terminal publication: ", publication, "; original ", relative, "/result.json"] }
        else { [original, "; ", "E_CACHE_ATTEMPT: terminal publication: ", publication, "; original ", relative, "/result.json"] };
    expect_restore_text(parts[0], expected[0]);
    expect_restore_text(parts[1], expected[1]);
    expect_restore_text(parts[2], expected[2]);
    expect_restore_text(parts[3], expected[3]);
    expect_restore_text(parts[4], expected[4]);
    expect_restore_text(parts[5], expected[5]);
    expect_restore_text(parts[6], expected[6]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn attempt_finalization_diagnostics_keep_every_fragment_and_empty_error_presence() {
    let mut kind = 0u8;
    while kind <= 4
        invariant kind <= 5,
        decreases 5 - kind,
    {
        attempt_finalization_diagnostic_case(kind, "attempt/λ\0\n", "original; error\0\n", "publication; error\0\n");
        attempt_finalization_diagnostic_case(kind, "", "", "");
        kind += 1;
    }
}

fn original_result_case(present: bool, null: bool, has_error: bool,
    payload: &String, raw_error: &str)
{
    let plan = if present { Some(payload) } else { None };
    let error = if has_error { Some(raw_error) } else { None };
    match policy::replay_cache_result(plan, null, error) {
        Ok(actual) => {
            expect_cache_true(present && !null && !has_error);
            expect_restore_text(actual.as_str(), payload.as_str());
        },
        Err(actual) => {
            expect_cache_true(!present || null || has_error);
            let expected = if (!present || null) && has_error { raw_error }
                else { "E_CACHE_ATTEMPT: invalid original result; no redispatch" };
            expect_restore_text(actual.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_result_requires_exactly_one_plan_or_original_error() {
    let payload = "plan/λ\0\n".to_string();
    let empty = "".to_string();
    let mut choice = 0u8;
    while choice < 8
        invariant choice <= 8,
        decreases 8 - choice,
    {
        original_result_case(choice >= 4, choice % 4 >= 2, choice % 2 == 1,
            &payload, "original/λ\0\n");
        original_result_case(choice >= 4, choice % 4 >= 2, choice % 2 == 1,
            &empty, "");
        choice += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_diagnostic_keeps_full_original_failure_and_address_in_order() {
    let parts = policy::cache_publication_error_fragments(
        "attempt/λ\0\n", "publication; failed\0\n", Some("original; error/λ\0\n"));
    expect_restore_text(parts[0], "original; error/λ\0\n");
    expect_restore_text(parts[1], "; ");
    expect_restore_text(parts[2], "E_CACHE_ATTEMPT: terminal publication: ");
    expect_restore_text(parts[3], "publication; failed\0\n");
    expect_restore_text(parts[4], "; original ");
    expect_restore_text(parts[5], "attempt/λ\0\n");
    expect_restore_text(parts[6], "/result.json");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_diagnostic_distinguishes_no_original_error_from_an_empty_one() {
    let absent = policy::cache_publication_error_fragments("", "", None);
    let empty = policy::cache_publication_error_fragments("", "", Some(""));
    expect_restore_text(absent[0], "");
    expect_restore_text(absent[1], "");
    expect_restore_text(empty[0], "");
    expect_restore_text(empty[1], "; ");
    expect_restore_text(absent[2], "E_CACHE_ATTEMPT: terminal publication: ");
    expect_restore_text(empty[2], "E_CACHE_ATTEMPT: terminal publication: ");
    expect_restore_text(absent[3], "");
    expect_restore_text(empty[3], "");
    expect_restore_text(absent[4], "; original ");
    expect_restore_text(empty[4], "; original ");
    expect_restore_text(absent[5], "");
    expect_restore_text(empty[5], "");
    expect_restore_text(absent[6], "/result.json");
    expect_restore_text(empty[6], "/result.json");
}

fn inventory_case(failure: u8, identity: usize, raw_error: &str)
    requires failure <= 4,
{
    let adoption = if failure == 1 { Err(raw_error.to_string()) }
        else if failure == 2 { Ok(None) } else { Ok(Some(identity)) };
    let probe = |trace: PublicationTrace, inventory: &usize|
        -> (out: (PublicationTrace, bool))
        ensures publication_event.ensures((trace, 10, *inventory, ""), out.0),
            out.1 == (failure != 3),
    {
        (publication_event(trace, 10, *inventory, ""), failure != 3)
    };
    let plan = |trace: PublicationTrace, inventory: &usize|
        -> (out: (PublicationTrace, bool))
        ensures publication_event.ensures((trace, 11, *inventory, ""), out.0),
            out.1 == (failure != 3 && failure != 4),
    {
        (publication_event(trace, 11, *inventory, ""), failure != 3 && failure != 4)
    };
    let initial = publication_event(Vec::new(), 99, identity, raw_error);
    let (trace, result) = policy::admit_attempt_inventory(initial, adoption, probe, plan);
    let calls = if failure == 1 || failure == 2 { 0usize }
        else if failure == 3 { 1usize } else { 2usize };
    expect_cache_true(trace.len() == calls + 1);
    expect_cache_true(trace[0].0 == 99 && trace[0].1 == identity);
    expect_restore_text(trace[0].2.as_str(), raw_error);
    if calls > 0 { expect_cache_true(trace[1].0 == 10 && trace[1].1 == identity); }
    if calls > 1 { expect_cache_true(trace[2].0 == 11 && trace[2].1 == identity); }
    match result {
        Ok(actual) => { expect_cache_true(failure == 0 && actual == identity); },
        Err(error) => {
            expect_cache_true(failure > 0);
            let expected = if failure == 1 { raw_error }
                else if failure == 2 {
                    "E_CACHE_ATTEMPT: host must adopt retention/v2 for cache probe originals"
                } else {
                    "E_CACHE_ATTEMPT: adopted policy requires cache-probe-attempt and cache-plan terminal_limits"
                };
            expect_restore_text(error.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_preserves_the_original_identity_errors_and_limit_lookup_order() {
    let mut failure = 0u8;
    while failure <= 4
        invariant failure <= 5,
        decreases 5 - failure,
    {
        inventory_case(failure, usize::MAX, "original/λ\0\n");
        inventory_case(failure, 0, "");
        failure += 1;
    }
}

type ReleaseTrace = Vec<(u8, usize, usize, String)>;

fn release_event(mut trace: ReleaseTrace, event: u8, inventory: usize, lease: usize, owner: &str)
    -> (out: ReleaseTrace)
    ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
        out@.last().0 == event, out@.last().1 == inventory,
        out@.last().2 == lease, out@.last().3@ == owner@,
{
    let ghost previous = trace@;
    trace.push((event, inventory, lease, owner.to_string()));
    assert(trace@.drop_last() =~= previous);
    trace
}

fn release_case(has_originals: bool, failure: u8, inventory: usize, lease: usize,
    owner_id: &str, raw_error: &str)
    requires failure <= 7,
{
    let adopt = |trace: ReleaseTrace| -> (out: (ReleaseTrace, Result<usize, String>))
        ensures release_event.ensures((trace, 1, 0, 0, ""), out.0),
            match out.1 {
                Err(error) => failure == 1 && error@ == raw_error@,
                Ok(value) => failure != 1 && value == inventory,
            },
    {
        (release_event(trace, 1, 0, 0, ""),
            if failure == 1 { Err(raw_error.to_string()) } else { Ok(inventory) })
    };
    let confirm = |trace: ReleaseTrace, actual: &usize|
        -> (out: (ReleaseTrace, Result<bool, String>))
        ensures release_event.ensures((trace, 2, *actual, 0, ""), out.0),
            match out.1 {
                Err(error) => 0 < failure <= 2 && error@ == raw_error@,
                Ok(bound) => !(0 < failure <= 2) && bound == (failure != 3),
            },
    {
        (release_event(trace, 2, *actual, 0, ""),
            if 0 < failure && failure <= 2 { Err(raw_error.to_string()) }
            else { Ok(failure != 3) })
    };
    let owner = |trace: ReleaseTrace, actual: &usize|
        -> (out: (ReleaseTrace, Result<Option<String>, String>))
        ensures release_event.ensures((trace, 3, *actual, 0, ""), out.0),
            match out.1 {
                Err(error) => 0 < failure <= 4 && error@ == raw_error@,
                Ok(None) => failure == 5,
                Ok(Some(id)) => !(0 < failure <= 5) && id@ == owner_id@,
            },
    {
        (release_event(trace, 3, *actual, 0, ""),
            if 0 < failure && failure <= 4 { Err(raw_error.to_string()) }
            else if failure == 5 { Ok(None) }
            else { Ok(Some(owner_id.to_string())) })
    };
    let consume = |trace: ReleaseTrace, actual: &usize, id: &String|
        -> (out: (ReleaseTrace, Result<usize, String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 4, out.0@.last().1 == *actual,
            out.0@.last().2 == 0, out.0@.last().3@ == id@,
            match out.1 {
                Err(error) => 0 < failure <= 6 && error@ == raw_error@,
                Ok(value) => !(0 < failure <= 6) && value == lease,
            },
    {
        (release_event(trace, 4, *actual, 0, id.as_str()),
            if 0 < failure && failure <= 6 { Err(raw_error.to_string()) } else { Ok(lease) })
    };
    let release = |trace: ReleaseTrace, actual: &usize, id: &String, actual_lease: usize|
        -> (out: (ReleaseTrace, Result<(), String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 5, out.0@.last().1 == *actual,
            out.0@.last().2 == actual_lease, out.0@.last().3@ == id@,
            match out.1 {
                Err(error) => failure > 0 && error@ == raw_error@,
                Ok(()) => failure == 0,
            },
    {
        (release_event(trace, 5, *actual, actual_lease, id.as_str()),
            if failure > 0 { Err(raw_error.to_string()) } else { Ok(()) })
    };
    let initial = release_event(Vec::new(), 99, inventory, lease, owner_id);
    let (trace, result) = policy::release_cache_plan(initial, has_originals,
        adopt, confirm, owner, consume, release);
    let calls = if !has_originals { 0usize }
        else if failure == 1 { 1usize }
        else if failure == 2 || failure == 3 { 2usize }
        else if failure == 4 || failure == 5 { 3usize }
        else if failure == 6 { 4usize }
        else { 5usize };
    expect_cache_true(trace.len() == calls + 1);
    expect_cache_true(trace[0].0 == 99 && trace[0].1 == inventory && trace[0].2 == lease);
    expect_restore_text(trace[0].3.as_str(), owner_id);
    if calls > 0 { expect_cache_true(trace[1].0 == 1); }
    if calls > 1 { expect_cache_true(trace[2].0 == 2 && trace[2].1 == inventory); }
    if calls > 2 { expect_cache_true(trace[3].0 == 3 && trace[3].1 == inventory); }
    if calls > 3 {
        expect_cache_true(trace[4].0 == 4 && trace[4].1 == inventory && trace[4].2 == 0);
        expect_restore_text(trace[4].3.as_str(), owner_id);
    }
    if calls > 4 {
        expect_cache_true(trace[5].0 == 5 && trace[5].1 == inventory && trace[5].2 == lease);
        expect_restore_text(trace[5].3.as_str(), owner_id);
    }
    match result {
        Ok(()) => expect_cache_true(!has_originals || failure == 0),
        Err(error) => {
            expect_cache_true(has_originals && failure > 0);
            let expected = if failure == 3 {
                "E_CACHE_ATTEMPT: consumer plan publication not bound"
            } else if failure == 5 {
                "E_CACHE_ATTEMPT: plan owner missing"
            } else { raw_error };
            expect_restore_text(error.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_skips_absent_originals_and_preserves_inventory_owner_and_lease() {
    release_case(false, 0, 0, 0, "", "");
    release_case(false, 1, usize::MAX, usize::MAX, "owner/λ\0\n", "first/λ\0\n");
    release_case(false, 7, 17, 29, "unused", "last");
    release_case(true, 0, 0, usize::MAX, "", "");
    release_case(true, 0, usize::MAX, 0, "owner/λ\0\n", "unused");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_stops_at_each_original_error_unbound_observation_and_missing_owner() {
    let mut failure = 1u8;
    while failure <= 7
        invariant 1 <= failure <= 8,
        decreases 8 - failure,
    {
        release_case(true, failure, usize::MAX, 0, "owner/λ\0\n", "original/λ\0\n");
        release_case(true, failure, 0, usize::MAX, "", "");
        failure += 1;
    }
}

type PublicationTrace = Vec<(u8, usize, String)>;

fn publication_event(mut trace: PublicationTrace, event: u8, inventory: usize, raw: &str)
    -> (out: PublicationTrace)
    ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
        out@.last().0 == event, out@.last().1 == inventory, out@.last().2@ == raw@,
{
    let ghost previous = trace@;
    trace.push((event, inventory, raw.to_string()));
    assert(trace@.drop_last() =~= previous);
    trace
}

fn publication_case(has_originals: bool, failure: u8, payload: &str, raw_error: &str,
    inventory: usize)
    requires failure <= 8,
{
    let validate = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<(), String>))
        ensures publication_event.ensures((trace, 1, 0, ""), out.0),
            match out.1 {
                Err(error) => failure == 1 && error@ == raw_error@,
                Ok(()) => failure != 1,
            },
    {
        (publication_event(trace, 1, 0, ""),
            if failure == 1 { Err(raw_error.to_string()) } else { Ok(()) })
    };
    let encode = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<String, String>))
        ensures publication_event.ensures((trace, 2, 0, ""), out.0),
            match out.1 {
                Err(error) => 0 < failure <= 2 && error@ == raw_error@,
                Ok(raw) => !(0 < failure <= 2) && raw@ == payload@,
            },
    {
        (publication_event(trace, 2, 0, ""),
            if 0 < failure && failure <= 2 { Err(raw_error.to_string()) }
            else { Ok(payload.to_string()) })
    };
    let publish = |trace: PublicationTrace, raw: &String|
        -> (out: (PublicationTrace, Result<bool, String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 3, out.0@.last().1 == 0, out.0@.last().2@ == raw@,
            match out.1 {
                Err(error) => 0 < failure <= 3 && error@ == raw_error@,
                Ok(published) => !(0 < failure <= 3) && published == (failure != 4),
            },
    {
        (publication_event(trace, 3, 0, raw.as_str()),
            if 0 < failure && failure <= 3 { Err(raw_error.to_string()) }
            else { Ok(failure != 4) })
    };
    let adopt = |trace: PublicationTrace| -> (out: (PublicationTrace, Result<usize, String>))
        ensures publication_event.ensures((trace, 4, 0, ""), out.0),
            match out.1 {
                Err(error) => 0 < failure <= 5 && error@ == raw_error@,
                Ok(value) => !(0 < failure <= 5) && value == inventory,
            },
    {
        (publication_event(trace, 4, 0, ""),
            if 0 < failure && failure <= 5 { Err(raw_error.to_string()) }
            else { Ok(inventory) })
    };
    let confirm = |trace: PublicationTrace, actual: &usize, raw: &String|
        -> (out: (PublicationTrace, Result<bool, String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 5, out.0@.last().1 == *actual, out.0@.last().2@ == raw@,
            match out.1 {
                Err(error) => 0 < failure <= 6 && error@ == raw_error@,
                Ok(confirmed) => !(0 < failure <= 6) && confirmed == (failure != 7),
            },
    {
        (publication_event(trace, 5, *actual, raw.as_str()),
            if 0 < failure && failure <= 6 { Err(raw_error.to_string()) }
            else { Ok(failure != 7) })
    };
    let bind = |trace: PublicationTrace, actual: usize|
        -> (out: (PublicationTrace, Result<(), String>))
        ensures publication_event.ensures((trace, 6, actual, ""), out.0),
            match out.1 {
                Err(error) => failure > 0 && error@ == raw_error@,
                Ok(()) => failure == 0,
            },
    {
        (publication_event(trace, 6, actual, ""),
            if failure > 0 { Err(raw_error.to_string()) } else { Ok(()) })
    };
    let initial = publication_event(Vec::new(), 99, inventory, payload);
    let (trace, result) = policy::publish_cache_plan(initial, has_originals,
        validate, encode, publish, adopt, confirm, bind);
    let calls = if !has_originals { 0usize }
        else if failure == 1 { 1usize }
        else if failure == 2 { 2usize }
        else if failure == 3 || failure == 4 { 3usize }
        else if failure == 5 { 4usize }
        else if failure == 6 || failure == 7 { 5usize }
        else { 6usize };
    expect_cache_true(trace.len() == calls + 1);
    expect_cache_true(trace[0].0 == 99 && trace[0].1 == inventory);
    expect_restore_text(trace[0].2.as_str(), payload);
    if calls > 0 { expect_cache_true(trace[1].0 == 1); }
    if calls > 1 { expect_cache_true(trace[2].0 == 2); }
    if calls > 2 {
        expect_cache_true(trace[3].0 == 3);
        expect_restore_text(trace[3].2.as_str(), payload);
    }
    if calls > 3 { expect_cache_true(trace[4].0 == 4); }
    if calls > 4 {
        expect_cache_true(trace[5].0 == 5 && trace[5].1 == inventory);
        expect_restore_text(trace[5].2.as_str(), payload);
    }
    if calls > 5 { expect_cache_true(trace[6].0 == 6 && trace[6].1 == inventory); }
    match result {
        Ok(published) => {
            expect_cache_true(!has_originals || failure == 0);
            expect_cache_true(published == has_originals);
        },
        Err(error) => {
            expect_cache_true(has_originals && failure > 0);
            let expected = if failure == 4 {
                "E_CACHE_ATTEMPT: cache-plan scope must be adopted"
            } else if failure == 7 {
                "E_CACHE_ATTEMPT: plan publication unfinished; original attempt retained; no redispatch"
            } else { raw_error };
            expect_restore_text(error.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_skips_absent_originals_and_preserves_complete_success() {
    publication_case(false, 0, "", "", 0);
    publication_case(false, 1, "raw/λ\0\n", "first/λ\0\n", usize::MAX);
    publication_case(false, 8, "unused", "last", 17);
    publication_case(true, 0, "", "", 0);
    publication_case(true, 0, "raw/λ\0\n", "unused", usize::MAX);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_stops_at_every_original_error_and_false_observation() {
    let mut failure = 1u8;
    while failure <= 8
        invariant 1 <= failure <= 9,
        decreases 9 - failure,
    {
        publication_case(true, failure, "raw/λ\0\n", "original/λ\0\n", usize::MAX);
        publication_case(true, failure, "", "", 0);
        failure += 1;
    }
}

proof fn recovery_utf8_concat(left: Seq<char>, right: Seq<char>)
    ensures vstd::utf8::encode_utf8(left + right)
        == vstd::utf8::encode_utf8(left) + vstd::utf8::encode_utf8(right),
    decreases left.len(),
{
    if left.len() == 0 {
        assert(left =~= Seq::<char>::empty());
    } else {
        assert((left + right)[0] == left[0]);
        assert((left + right).drop_first() =~= left.drop_first() + right);
        recovery_utf8_concat(left.drop_first(), right);
        assert((vstd::utf8::encode_scalar(left[0] as u32)
            + vstd::utf8::encode_utf8(left.drop_first())) + vstd::utf8::encode_utf8(right)
            =~= vstd::utf8::encode_scalar(left[0] as u32)
                + (vstd::utf8::encode_utf8(left.drop_first()) + vstd::utf8::encode_utf8(right)));
    }
}

struct RecoveryContentObservation {
    payload: String,
    status: String,
}

type RecoveryTrace = Vec<(u8, usize, String, String)>;

fn planning_event(mut trace: RecoveryTrace, event: u8, index: usize, id: &str, text: &str)
    -> (out: RecoveryTrace)
    ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
        out@.last().0 == event, out@.last().1 == index,
        out@.last().2@ == id@, out@.last().3@ == text@,
{
    let ghost previous = trace@;
    trace.push((event, index, id.to_string(), text.to_string()));
    assert(trace@.drop_last() =~= previous);
    trace
}

fn planning_case(action: u8, verified: bool, failure: u8, id: &str,
    payload: &str, raw_error: &str)
    requires action <= 2, failure <= 3,
{
    let decide = |trace: RecoveryTrace, index: usize, row: &&str|
        -> (out: (RecoveryTrace, &'static str,
            Result<(policy::RecoveryAction, Option<String>), String>))
        ensures planning_event.ensures((trace, 0, index, *row, ""), out.0),
            out.1@ == "reason"@,
            if failure == 1 { match out.2 { Err(error) => error@ == raw_error@, _ => false } }
            else { match out.2 {
                Ok((selected, value)) => (match selected {
                    policy::RecoveryAction::Keep => action == 0,
                    policy::RecoveryAction::Refresh => action == 1,
                    policy::RecoveryAction::Discard => action == 2,
                }) && match value {
                    Some(value) => verified && value@ == payload@,
                    None => !verified,
                },
                _ => false,
            } },
    {
        let trace = planning_event(trace, 0, index, *row, "");
        let selected = if action == 0 { policy::RecoveryAction::Keep }
            else if action == 1 { policy::RecoveryAction::Refresh }
            else { policy::RecoveryAction::Discard };
        let value = if verified { Some(payload.to_string()) } else { None };
        let result = if failure == 1 { Err(raw_error.to_string()) }
            else { Ok((selected, value)) };
        (trace, "reason", result)
    };
    let initialize = |trace: RecoveryTrace, index: usize, row: &&str,
        reason: &'static str, status: &'static str| -> (out: RecoveryTrace)
        ensures planning_event.ensures((trace, 1, index, *row, status), out),
    { planning_event(trace, 1, index, *row, status) };
    let attach = |trace: RecoveryTrace, row: &&str, value: String| -> (out: RecoveryTrace)
        ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
            out@.last().0 == 2, out@.last().1 == 17,
            out@.last().2@ == row@, out@.last().3@ == value@,
    { planning_event(trace, 2, 17, *row, value.as_str()) };
    let prepare = |trace: RecoveryTrace, row: &&str|
        -> (out: (RecoveryTrace, Result<String, String>))
        ensures planning_event.ensures((trace, 3, 17, *row, ""), out.0),
            if failure == 2 { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
            else { match out.1 { Ok(value) => value@ == payload@, _ => false } },
    {
        let trace = planning_event(trace, 3, 17, *row, "");
        (trace, if failure == 2 { Err(raw_error.to_string()) } else { Ok(payload.to_string()) })
    };
    let queue = |trace: RecoveryTrace, row: &&str, value: String, status: &'static str|
        -> (out: RecoveryTrace)
        ensures exists|pending: RecoveryTrace|
            planning_event.ensures((trace, 4, 17, *row, status), pending)
            && out@.len() == pending@.len() + 1 && out@.drop_last() == pending@
            && out@.last().0 == 5 && out@.last().1 == 17
            && out@.last().2@ == row@ && out@.last().3@ == value@,
    {
        let trace = planning_event(trace, 4, 17, *row, status);
        planning_event(trace, 5, 17, *row, value.as_str())
    };
    let collect = |trace: RecoveryTrace, row: &&str|
        -> (out: (RecoveryTrace, Result<(), String>))
        ensures planning_event.ensures((trace, 6, 17, *row, payload), out.0),
            if failure == 3 { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
            else { out.1 == Ok::<(), String>(()) },
    {
        let trace = planning_event(trace, 6, 17, *row, payload);
        (trace, if failure == 3 { Err(raw_error.to_string()) } else { Ok(()) })
    };
    let initial = RecoveryTrace::new();
    let (trace, result) = policy::plan_recovery_cache(initial, 17, &id, &decide,
        &initialize, &attach, &prepare, &queue, &collect);
    let base = if verified { 3usize } else { 2usize };
    let count = if failure == 1 { 1usize } else if action == 0 { base }
        else if action == 2 || failure == 2 { base + 1 } else { base + 3 };
    expect_cache_true(trace.len() == count);
    expect_cache_true(trace[0].0 == 0 && trace[0].1 == 17);
    expect_restore_text(trace[0].2.as_str(), id);
    expect_restore_text(trace[0].3.as_str(), "");
    if failure == 1 {
        match result {
            Err(error) => expect_restore_text(error.as_str(), raw_error),
            Ok(()) => expect_cache_true(false),
        }
        return;
    }
    expect_cache_true(trace[1].0 == 1 && trace[1].1 == 17);
    expect_restore_text(trace[1].2.as_str(), id);
    expect_restore_text(trace[1].3.as_str(), if action == 2 { "pending" } else { "not-required" });
    if verified {
        expect_cache_true(trace[2].0 == 2 && trace[2].1 == 17);
        expect_restore_text(trace[2].2.as_str(), id);
        expect_restore_text(trace[2].3.as_str(), payload);
    }
    if action == 1 {
        expect_cache_true(trace[base].0 == 3 && trace[base].1 == 17);
        expect_restore_text(trace[base].2.as_str(), id);
        if failure != 2 {
            expect_cache_true(trace[base + 1].0 == 4 && trace[base + 1].1 == 17);
            expect_restore_text(trace[base + 1].2.as_str(), id);
            expect_restore_text(trace[base + 1].3.as_str(), "pending");
            expect_cache_true(trace[base + 2].0 == 5 && trace[base + 2].1 == 17);
            expect_restore_text(trace[base + 2].2.as_str(), id);
            expect_restore_text(trace[base + 2].3.as_str(), payload);
        }
    } else if action == 2 {
        expect_cache_true(trace[base].0 == 6 && trace[base].1 == 17);
        expect_restore_text(trace[base].2.as_str(), id);
        expect_restore_text(trace[base].3.as_str(), payload);
    }
    if (action == 1 && failure == 2) || (action == 2 && failure == 3) {
        match result {
            Err(error) => expect_restore_text(error.as_str(), raw_error),
            Ok(()) => expect_cache_true(false),
        }
    } else { expect_cache_true(result.is_ok()); }
}

#[test]
fn recovery_planning_keeps_optional_verification_and_only_runs_selected_action() {
    planning_case(0, false, 0, "", "", "unused");
    planning_case(0, true, 2, "cache/λ\0\n", "verification/λ\0\n", "unused");
    planning_case(1, false, 3, "cache", "refresh/λ\0\n", "unused");
    planning_case(1, true, 0, "cache/λ\0\n", "", "unused");
    planning_case(2, false, 2, "cache", "path/λ\0\n", "unused");
    planning_case(2, true, 0, "cache/λ\0\n", "payload", "unused");
}

#[test]
fn recovery_planning_preserves_failure_state_and_does_not_queue_failed_refresh() {
    planning_case(0, false, 1, "cache", "unused", "");
    planning_case(1, true, 1, "cache/λ\0\n", "unused", "decision/λ\0\n");
    planning_case(2, true, 1, "", "unused", "decision error");
    planning_case(1, false, 2, "", "unused", "");
    planning_case(1, true, 2, "cache/λ\0\n", "verified", "prepare/λ\0\n");
    planning_case(2, false, 3, "cache", "path", "collection error");
    planning_case(2, true, 3, "cache/λ\0\n", "path/λ\0\n", "collect/λ\0\n");
}

fn planning_sequence_case(ids: &[&str], stop: usize, raw_error: &str)
    requires ids.len() <= 3, stop <= ids.len(),
{
    let prepare = |trace: RecoveryTrace, index: usize, id: &&str|
        -> (out: (RecoveryTrace, Result<(), String>))
        ensures planning_event.ensures((trace, 7, index, *id, ""), out.0),
            if index == stop { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
            else { out.1 == Ok::<(), String>(()) },
    {
        let trace = planning_event(trace, 7, index, *id, "");
        (trace, if index == stop { Err(raw_error.to_string()) } else { Ok(()) })
    };
    let initial = RecoveryTrace::new();
    let ghost source = initial;
    let (trace, result) = policy::plan_recovery_caches(initial, ids, &prepare);
    proof {
        let states = choose|states: Seq<RecoveryTrace>|
            #[trigger] policy::recovery_plan_prefix(ids@, states, source, &prepare)
            && match result {
                Ok(()) => states.len() == ids.len() + 1 && trace == states.last(),
                Err(error) => states.len() <= ids.len()
                    && prepare.ensures((states.last(), (states.len() - 1) as usize,
                        &ids@[states.len() - 1]), (trace, Err::<(), String>(error))),
            };
        assert forall|i: int| 0 <= i < states.len() - 1 implies
            states[i + 1]@.len() == states[i]@.len() + 1 && i != stop
            && states[i + 1]@.drop_last() == #[trigger] states[i]@
            && states[i + 1]@.last().0 == 7 && states[i + 1]@.last().1 == i
            && states[i + 1]@.last().2@ == ids@[i]@ by {
            assert(prepare.ensures((states[i], i as usize, &ids@[i]),
                (states[i + 1], Ok::<(), String>(()))) );
        }
        let count = states.len() - 1;
        if count > 0 { assert(states[1]@.len() == 1); }
        if count > 1 { assert(states[2]@.len() == 2); }
        if count > 2 { assert(states[3]@.len() == 3); }
        assert(states.last()@.len() == count);
        if count > stop { assert(false); }
        match &result {
            Ok(()) => { assert(count == stop && stop == ids.len()); },
            Err(error) => {
                if count < stop { assert(false); }
                assert(count == stop && stop < ids.len());
                assert(trace@.drop_last() == states.last()@);
            },
        }
        assert forall|j: int| 0 <= j < trace.len() implies
            #[trigger] trace@[j].0 == 7 && trace@[j].1 == j
            && trace@[j].2@ == ids@[j]@ by {
            if j < count {
                assert(states[j + 1]@.last().0 == 7);
                assert(states[j + 1]@.last().1 == j);
                assert(states[j + 1]@.last().2@ == ids@[j]@);
                if j + 2 <= count { assert(states[j + 2]@.drop_last() == states[j + 1]@); }
                if j + 3 <= count { assert(states[j + 3]@.drop_last() == states[j + 2]@); }
            }
        }
    }
    expect_cache_true(trace.len() == stop + if stop < ids.len() { 1 } else { 0 });
    if stop == ids.len() { expect_cache_true(result.is_ok()); }
    else { match result {
        Err(error) => expect_restore_text(error.as_str(), raw_error),
        Ok(()) => expect_cache_true(false),
    } }
    let mut i = 0;
    while i < trace.len()
        invariant i <= trace.len(), trace.len() <= ids.len(),
            forall|j: int| 0 <= j < trace.len() ==> #[trigger] trace@[j].0 == 7
                && trace@[j].1 == j && trace@[j].2@ == ids@[j]@,
        decreases trace.len() - i,
    {
        expect_cache_true(trace[i].0 == 7 && trace[i].1 == i);
        expect_restore_text(trace[i].2.as_str(), ids[i]);
        i += 1;
    }
}

#[test]
fn recovery_planning_sequence_preserves_indices_duplicates_and_stops_at_first_error() {
    planning_sequence_case(&[], 0, "unused");
    planning_sequence_case(&[""], 1, "unused");
    planning_sequence_case(&["cache/λ\0\n", "", "cache/λ\0\n"], 3, "unused");
    planning_sequence_case(&["first", "later", "last"], 0, "");
    planning_sequence_case(&["first", "cache/λ\0\n", "later"], 1, "error/λ\0\n");
    planning_sequence_case(&["first", "second", ""], 2, "last error");
}

fn source_refresh_apply(mut trace: RecoveryTrace, id: &String, index: usize,
    stop: usize, raw_error: &str) -> (out: (RecoveryTrace, Result<(), String>))
    ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
        out.0@.last().0 == 0, out.0@.last().1 == index,
        out.0@.last().2@ == id@, out.0@.last().3@ == ""@,
        if index == stop { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
        else { out.1 == Ok::<(), String>(()) },
{
    let ghost previous = trace@;
    trace.push((0, index, id.clone(), "".to_string()));
    assert(trace@.drop_last() =~= previous);
    let result = if index == stop { Err(raw_error.to_string()) } else { Ok(()) };
    (trace, result)
}

fn source_refresh_complete(mut trace: RecoveryTrace, id: &String, status: &'static str)
    -> (out: RecoveryTrace)
    ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
        out@.last().0 == 1, out@.last().1 == trace@.len() / 2,
        out@.last().2@ == id@, out@.last().3@ == status@,
{
    let index = trace.len() / 2;
    let ghost previous = trace@;
    trace.push((1, index, id.clone(), status.to_string()));
    assert(trace@.drop_last() =~= previous);
    trace
}

fn source_refresh_case(ids: &[&str], stop: usize, raw_error: &str)
    requires ids.len() <= 3, stop <= ids.len(),
{
    let mut rows = Vec::<(String, usize)>::new();
    let mut n = 0;
    while n < ids.len()
        invariant n <= ids.len(), rows.len() == n,
            forall|j: int| 0 <= j < n ==> (#[trigger] rows@[j]).0@ == ids@[j]@
                && rows@[j].1 == j,
        decreases ids.len() - n,
    {
        rows.push((ids[n].to_string(), n));
        n += 1;
    }
    let ghost entries = rows@;
    let apply = |trace, id: &String, index: usize|
        -> (out: (RecoveryTrace, Result<(), String>))
        ensures source_refresh_apply.ensures((trace, id, index, stop, raw_error), out),
    { source_refresh_apply(trace, id, index, stop, raw_error) };
    let initial = RecoveryTrace::new();
    let ghost source = initial;
    let (trace, result) = policy::run_recovery_refreshes(initial, rows, &apply, &source_refresh_complete);
    proof {
        let states = choose|states: Seq<RecoveryTrace>|
            #[trigger] policy::recovery_refresh_prefix(entries, states, source,
                &apply, &source_refresh_complete)
            && match result {
                Ok(()) => states.len() == entries.len() + 1 && trace == states.last(),
                Err(error) => states.len() <= entries.len()
                    && policy::recovery_refresh_step(states.last(), entries[states.len() - 1],
                        &apply, &source_refresh_complete, (trace, Err::<(), String>(error))),
            };
        assert forall|i: int| 0 <= i < states.len() - 1 implies
            states[i + 1]@.len() == states[i]@.len() + 2 && i != stop
            && states[i + 1]@.drop_last().drop_last() == #[trigger] states[i]@
            && states[i + 1]@[states[i]@.len() as int].0 == 0
            && states[i + 1]@[states[i]@.len() as int].1 == i
            && states[i + 1]@[states[i]@.len() as int].2@ == ids@[i]@
            && states[i + 1]@[states[i]@.len() as int + 1].0 == 1
            && states[i + 1]@[states[i]@.len() as int + 1].1 == (states[i]@.len() + 1) / 2
            && states[i + 1]@[states[i]@.len() as int + 1].2@ == ids@[i]@
            && states[i + 1]@[states[i]@.len() as int + 1].3@ == "source-times-refreshed"@ by {
            assert(policy::recovery_refresh_step(states[i], entries[i], &apply,
                &source_refresh_complete, (states[i + 1], Ok::<(), String>(()))));
            let observed = choose|observed: RecoveryTrace|
                #[trigger] apply.ensures((states[i], &entries[i].0, entries[i].1),
                    (observed, Ok::<(), String>(())))
                && source_refresh_complete.ensures((observed, &entries[i].0,
                    "source-times-refreshed"), states[i + 1]);
        }
        let count = states.len() - 1;
        if count > 0 { assert(states[1]@.len() == 2); }
        if count > 1 { assert(states[2]@.len() == 4); }
        if count > 2 { assert(states[3]@.len() == 6); }
        assert(states.last()@.len() == 2 * count);
        if count > stop {
            assert(stop < count);
            assert(false);
        }
        assert(count <= stop);
        match &result {
            Ok(()) => {
                assert(count == entries.len());
                assert(stop == ids.len());
                assert(trace@.len() == 2 * stop);
            },
            Err(error) => {
                if count < stop { assert(false); }
                assert(count == stop && stop < ids.len());
                assert(trace@.len() == 2 * stop + 1);
                assert(trace@.drop_last() == states.last()@);
                assert(trace@.last().0 == 0 && trace@.last().1 == stop);
                assert(trace@.last().2@ == ids@[stop as int]@);
                assert(error@ == raw_error@);
            },
        }
        assert forall|j: int| 0 <= j < stop implies
            #[trigger] trace@[2 * j].0 == 0 && trace@[2 * j].1 == j
            && trace@[2 * j].2@ == ids@[j]@
            && trace@[2 * j + 1].0 == 1 && trace@[2 * j + 1].1 == j
            && trace@[2 * j + 1].2@ == ids@[j]@
            && trace@[2 * j + 1].3@ == "source-times-refreshed"@ by {
            assert(states[j]@.len() == 2 * j);
            assert(states[j + 1]@[2 * j].0 == 0);
            assert(states[j + 1]@[2 * j + 1].0 == 1);
            if j + 2 <= count {
                assert(states[j + 2]@.drop_last().drop_last() == states[j + 1]@);
            }
            if j + 3 <= count {
                assert(states[j + 3]@.drop_last().drop_last() == states[j + 2]@);
            }
        }
    }
    expect_cache_true(trace.len() == 2 * stop + if stop < ids.len() { 1 } else { 0 });
    if stop == ids.len() {
        expect_cache_true(result.is_ok());
    } else {
        match result {
            Err(error) => expect_restore_text(error.as_str(), raw_error),
            Ok(()) => expect_cache_true(false),
        }
        expect_cache_true(trace[2 * stop].0 == 0 && trace[2 * stop].1 == stop);
        expect_restore_text(trace[2 * stop].2.as_str(), ids[stop]);
    }
    let mut i = 0;
    while i < stop
        invariant i <= stop, stop <= 3, stop <= ids.len(), 2 * stop <= trace.len(),
            forall|j: int| 0 <= j < stop ==> #[trigger] trace@[2 * j].0 == 0
                && trace@[2 * j].1 == j && trace@[2 * j].2@ == ids@[j]@
                && trace@[2 * j + 1].0 == 1 && trace@[2 * j + 1].1 == j
                && trace@[2 * j + 1].2@ == ids@[j]@
                && trace@[2 * j + 1].3@ == "source-times-refreshed"@,
        decreases stop - i,
    {
        expect_cache_true(trace[2 * i].0 == 0 && trace[2 * i].1 == i);
        expect_cache_true(trace[2 * i + 1].0 == 1 && trace[2 * i + 1].1 == i);
        expect_restore_text(trace[2 * i].2.as_str(), ids[i]);
        expect_restore_text(trace[2 * i + 1].2.as_str(), ids[i]);
        expect_restore_text(trace[2 * i + 1].3.as_str(), "source-times-refreshed");
        i += 1;
    }
}

#[test]
fn recovery_source_refresh_preserves_consumption_order_keys_and_success_status() {
    source_refresh_case(&[], 0, "unused");
    source_refresh_case(&[""], 1, "unused");
    source_refresh_case(&["id/λ\0\n", "", "id/λ\0\n"], 3, "unused");
}

#[test]
fn recovery_source_refresh_preserves_first_error_and_skips_success_and_later_calls() {
    source_refresh_case(&["first", "later", "last"], 0, "");
    source_refresh_case(&["first", "id/λ\0\n", "later"], 1, "error/λ\0\n");
    source_refresh_case(&["first", "second", ""], 2, "last error");
}

fn artifact_plan_validate(mut trace: RecoveryTrace, path: &str,
    fail_at: usize, io_error: bool, raw_error: &str)
    -> (out: (RecoveryTrace, Result<bool, String>))
    ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
        out.0@.last().0 == 0, out.0@.last().1 == trace@.len() / 2,
        out.0@.last().2@ == path@, out.0@.last().3@ == ""@,
        if trace@.len() / 2 == fail_at {
            if io_error { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
            else { out.1 == Ok::<bool, String>(false) }
        } else { out.1 == Ok::<bool, String>(true) },
{
    let index = trace.len() / 2;
    let ghost previous = trace@;
    trace.push((0, index, path.to_string(), "".to_string()));
    assert(trace@.drop_last() =~= previous);
    let result = if index == fail_at {
        if io_error { Err(raw_error.to_string()) } else { Ok(false) }
    } else { Ok(true) };
    (trace, result)
}

fn artifact_plan_append(mut trace: RecoveryTrace, index: usize,
    path: &str, status: &'static str) -> (out: RecoveryTrace)
    ensures out@.len() == trace@.len() + 1, out@.drop_last() == trace@,
        out@.last().0 == 1, out@.last().1 == index,
        out@.last().2@ == path@, out@.last().3@ == status@,
{
    let ghost previous = trace@;
    trace.push((1, index, path.to_string(), status.to_string()));
    assert(trace@.drop_last() =~= previous);
    trace
}

fn recovery_artifact_plan_case(paths: &[Option<&str>], stop: usize,
    io_error: bool, raw_error: &str)
    requires paths.len() <= 3, stop <= paths.len(),
        forall|i: int| 0 <= i < stop ==> paths[i] is Some,
{
    let validate = |trace, path: &str|
        -> (out: (RecoveryTrace, Result<bool, String>))
        ensures artifact_plan_validate.ensures((trace, path, stop, io_error, raw_error), out),
    { artifact_plan_validate(trace, path, stop, io_error, raw_error) };
    let initial = RecoveryTrace::new();
    let ghost source = initial;
    let (trace, result) = policy::collect_recovery_artifacts(initial, Some(paths),
        &validate, &artifact_plan_append);
    proof {
        let states = choose|states: Seq<RecoveryTrace>|
            #[trigger] policy::recovery_artifact_prefix(paths@, states, source,
                &validate, &artifact_plan_append)
            && match result {
                Ok(()) => states.len() == paths.len() + 1 && trace == states.last(),
                Err(error) => states.len() <= paths.len()
                    && policy::recovery_artifact_step(states.last(), (states.len() - 1) as usize,
                        paths@[states.len() - 1], &validate, &artifact_plan_append,
                        (trace, Err::<(), String>(error))),
            };
        assert forall|i: int| 0 <= i < states.len() - 1 implies
            states[i + 1]@.len() == states[i]@.len() + 2
            && states[i]@.len() / 2 != stop
            && states[i + 1]@.drop_last().drop_last() == #[trigger] states[i]@
            && states[i + 1]@[states[i]@.len() as int].0 == 0
            && states[i + 1]@[states[i]@.len() as int + 1].0 == 1
            && states[i + 1]@[states[i]@.len() as int + 1].1 == i
            && (match paths@[i] { Some(path) =>
                states[i + 1]@[states[i]@.len() as int].2@ == path@
                && states[i + 1]@[states[i]@.len() as int + 1].2@ == path@,
                None => false })
            && states[i + 1]@[states[i]@.len() as int + 1].3@ == "pending"@ by {
            assert(policy::recovery_artifact_step(states[i], i as usize, paths@[i],
                &validate, &artifact_plan_append, (states[i + 1], Ok::<(), String>(()))));
            let path = paths@[i].unwrap();
            let (observed, valid) = choose|observed: RecoveryTrace, valid: Result<bool, String>|
                #[trigger] validate.ensures((states[i], path), (observed, valid))
                && valid == Ok::<bool, String>(true)
                && artifact_plan_append.ensures((observed, i as usize, path, "pending"), states[i + 1]);
        }
        let count = states.len() - 1;
        if count > 0 { assert(states[1]@.len() == 2); }
        if count > 1 { assert(states[2]@.len() == 4); }
        if count > 2 { assert(states[3]@.len() == 6); }
        assert(states.last()@.len() == 2 * count);
        if count > stop {
            assert(states[stop as int]@.len() == 2 * stop);
            assert(states[stop as int]@.len() / 2 != stop);
            assert(false);
        }
        assert(count <= stop);
        match &result {
            Ok(()) => { assert(stop == paths.len()); },
            Err(error) => {
                if count < stop {
                    assert(paths@[count] is Some);
                    assert(false);
                }
                assert(count == stop);
                match paths@[count] {
                    None => {
                        assert(trace == states.last());
                        assert(error@ == "E_CACHE_RECOVERY: artifact path"@);
                    },
                    Some(path) => {
                        assert(trace@.len() == 2 * stop + 1);
                        assert(trace@.drop_last() == states.last()@);
                        assert(trace@.last().0 == 0 && trace@.last().2@ == path@);
                        assert(error@ == if io_error { raw_error@ }
                            else { "E_CACHE_RECOVERY: only registered host artifacts may be discarded"@ });
                    },
                }
            },
        }
        assert forall|j: int| 0 <= j < stop implies
            #[trigger] trace@[2 * j].0 == 0 && trace@[2 * j + 1].0 == 1
            && trace@[2 * j + 1].1 == j
            && trace@[2 * j + 1].3@ == "pending"@
            && (match paths@[j] { Some(path) => trace@[2 * j].2@ == path@
                && trace@[2 * j + 1].2@ == path@, None => false }) by {
            assert(states[j + 1]@[2 * j].0 == 0);
            assert(states[j + 1]@[2 * j + 1].0 == 1);
            if j + 2 <= count {
                assert(states[j + 2]@.drop_last().drop_last() == states[j + 1]@);
            }
            if j + 3 <= count {
                assert(states[j + 3]@.drop_last().drop_last() == states[j + 2]@);
            }
        }
    }
    if stop == paths.len() {
        expect_cache_true(result.is_ok());
        expect_cache_true(trace.len() == 2 * stop);
    } else {
        let expected = match paths[stop] {
            None => "E_CACHE_RECOVERY: artifact path",
            Some(_) => if io_error { raw_error }
                else { "E_CACHE_RECOVERY: only registered host artifacts may be discarded" },
        };
        match result {
            Err(error) => expect_restore_text(error.as_str(), expected),
            Ok(()) => expect_cache_true(false),
        }
        expect_cache_true(trace.len() == 2 * stop + if paths[stop].is_some() { 1 } else { 0 });
    }
    let mut i = 0;
    while i < stop
        invariant i <= stop, stop <= 3, 2 * stop <= trace.len(), stop <= paths.len(),
            forall|j: int| 0 <= j < stop ==> #[trigger] trace@[2 * j].0 == 0
                && trace@[2 * j + 1].0 == 1 && trace@[2 * j + 1].1 == j
                && trace@[2 * j + 1].3@ == "pending"@
                && (match paths@[j] { Some(path) => trace@[2 * j].2@ == path@
                    && trace@[2 * j + 1].2@ == path@, None => false }),
        decreases stop - i,
    {
        expect_cache_true(trace[2 * i].0 == 0 && trace[2 * i + 1].0 == 1);
        expect_cache_true(trace[2 * i + 1].1 == i);
        expect_restore_text(trace[2 * i + 1].3.as_str(), "pending");
        let path = paths[i].unwrap();
        expect_restore_text(trace[2 * i].2.as_str(), path);
        expect_restore_text(trace[2 * i + 1].2.as_str(), path);
        i += 1;
    }
}

#[test]
fn recovery_artifact_collection_preserves_order_duplicates_and_full_paths() {
    recovery_artifact_plan_case(&[], 0, false, "unused");
    recovery_artifact_plan_case(&[Some("")], 1, false, "unused");
    recovery_artifact_plan_case(&[Some("path/λ\0\n"), Some(""), Some("path/λ\0\n")],
        3, false, "unused");
}

#[test]
fn recovery_artifact_collection_stops_before_missing_and_rejected_paths() {
    recovery_artifact_plan_case(&[None, Some("later")], 0, true, "must not be read");
    recovery_artifact_plan_case(&[Some("first"), None, Some("later")], 1, false, "unused");
    recovery_artifact_plan_case(&[Some("first"), Some("path/λ\0\n"), None], 2, true, "unused");
    recovery_artifact_plan_case(&[Some("first"), Some("blocked"), None], 0, false, "unused");
    recovery_artifact_plan_case(&[Some("first"), Some("blocked"), None], 1, false, "unused");
    recovery_artifact_plan_case(&[Some("first"), Some("second"), Some("blocked")], 2, false, "unused");
}

#[test]
fn recovery_artifact_collection_preserves_first_io_error_without_appending_it() {
    recovery_artifact_plan_case(&[Some("first"), None], 0, true, "");
    recovery_artifact_plan_case(&[Some("first"), Some("path/λ\0\n"), None], 1, true, "error/λ\0\n");
    recovery_artifact_plan_case(&[Some("first"), Some("second"), Some("third")], 2, true, "full error");
}

#[test]
fn recovery_artifact_collection_rejects_missing_object_without_callbacks() {
    let validate = |trace, path: &str| artifact_plan_validate(trace, path, 0, true, "unused");
    let (trace, result) = policy::collect_recovery_artifacts(RecoveryTrace::new(), None,
        &validate, &artifact_plan_append);
    expect_cache_true(trace.is_empty());
    match result {
        Err(error) => expect_restore_text(error.as_str(), "E_CACHE_RECOVERY: artifacts missing"),
        Ok(()) => expect_cache_true(false),
    }
}

fn recovery_content_verify(mut trace: Vec<(u8, String)>, key: &str,
    payload: &str, status: &str, error: Option<&str>)
    -> (out: (Vec<(u8, String)>, Result<RecoveryContentObservation, String>))
    ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
        out.0@.last().0 == 0, out.0@.last().1@ == key@,
        match out.1 {
            Ok(value) => error is None && value.payload@ == payload@ && value.status@ == status@,
            Err(value) => match error { Some(error) => value@ == error@, None => false },
        },
{
    let ghost previous = trace@;
    trace.push((0, key.to_string()));
    assert(trace@.drop_last() =~= previous);
    (trace, match error {
        Some(error) => Err(error.to_string()),
        None => Ok(RecoveryContentObservation { payload: payload.to_string(), status: status.to_string() }),
    })
}

fn recovery_content_status<'a>(mut trace: Vec<(u8, String)>, value: &'a RecoveryContentObservation)
    -> (out: (Vec<(u8, String)>, Option<&'a str>))
    ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
        out.0@.last().0 == 1, out.0@.last().1@ == value.payload@,
        match out.1 { Some(status) => status@ == value.status@, None => false },
{
    let ghost previous = trace@;
    trace.push((1, value.payload.clone()));
    assert(trace@.drop_last() =~= previous);
    (trace, Some(value.status.as_str()))
}

fn recovery_content_missing_status<'a>(trace: Vec<(u8, String)>, value: &'a RecoveryContentObservation)
    -> (out: (Vec<(u8, String)>, Option<&'a str>))
    ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
        out.0@.last().0 == 1, out.0@.last().1@ == value.payload@,
        out.1 is None,
{
    let (trace, _) = recovery_content_status(trace, value);
    (trace, None)
}

fn recovery_content_error(mut trace: Vec<(u8, String)>, parts: [&str; 2], message: &str)
    -> (out: (Vec<(u8, String)>, String))
    ensures out.0@.len() == trace@.len() + 2,
        out.0@.drop_last().drop_last() == trace@,
        out.0@[trace@.len() as int].0 == 2, out.0@[trace@.len() as int].1@ == parts[0]@,
        out.0@.last().0 == 3, out.0@.last().1@ == parts[1]@,
        out.1@ == message@,
{
    let ghost original = trace@;
    trace.push((2, parts[0].to_string()));
    assert(trace@.drop_last() =~= original);
    let ghost previous = trace@;
    trace.push((3, parts[1].to_string()));
    assert(trace@.drop_last() =~= previous);
    assert(trace@.drop_last().drop_last() =~= original);
    (trace, message.to_string())
}

fn recovery_exact_content_case(key: &str, payload: &str, status: &str, error: Option<&str>)
    requires key.spec_bytes().len() > 0,
{
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("skipped");
        reveal_strlit("producer-manifest/v1"); reveal_strlit("exact");
        reveal_strlit("miss-or-unavailable"); reveal_strlit("incompatible");
        reveal_strlit("compatible");
        assert("success"@[0] != "failure"@[0]);
        assert("exact"@.len() != "miss-or-unavailable"@.len());
        assert("exact"@.len() != "incompatible"@.len());
        assert("exact"@.len() != "compatible"@.len());
        reveal(policy::recovery_cache_final_result);
        reveal(policy::recovery_action_spec);
        assert(policy::recovery_action_spec(Some("success"), "exact", true, true, true,
            Some("producer-manifest/v1"), Some(status), true)
            == Ok::<policy::RecoveryAction, policy::RecoveryDecisionError>(
                if status@ == "matched"@ { policy::RecoveryAction::Keep }
                else { policy::RecoveryAction::Discard }));
    }
    let verify = |trace, actual: &str|
        -> (out: (Vec<(u8, String)>, Result<RecoveryContentObservation, String>))
        ensures recovery_content_verify.ensures((trace, actual, payload, status, error), out),
    { recovery_content_verify(trace, actual, payload, status, error) };
    let render = |trace, parts: [&str; 2]|
        -> (out: (Vec<(u8, String)>, String))
        ensures recovery_content_error.ensures((trace, parts, "unexpected error"), out),
    { recovery_content_error(trace, parts, "unexpected error") };
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), Some("success"),
        Some(key), Some(key), &[], true, true, true, Some("producer-manifest/v1"),
        true, "cache/λ\0\n", verify, recovery_content_status, render);
    expect_restore_text(reason, "exact");
    expect_cache_true(trace.len() == if error.is_some() { 1 } else { 2 });
    expect_cache_true(trace[0].0 == 0);
    expect_restore_text(trace[0].1.as_str(), key);
    match result {
        Err(actual) => match error {
            Some(expected) => expect_restore_text(actual.as_str(), expected),
            None => expect_cache_true(false),
        },
        Ok((action, value)) => {
            expect_cache_true(error.is_none());
            expect_cache_true(trace[1].0 == 1);
            expect_restore_text(trace[1].1.as_str(), payload);
            match value {
                Some(value) => {
                    expect_restore_text(value.payload.as_str(), payload);
                    expect_restore_text(value.status.as_str(), status);
                },
                None => expect_cache_true(false),
            }
            if status.to_string() == "matched".to_string() {
                match action { policy::RecoveryAction::Keep => (), _ => expect_cache_true(false) }
            } else {
                match action { policy::RecoveryAction::Discard => (), _ => expect_cache_true(false) }
            }
        },
    }
}

#[test]
fn recovery_decision_preserves_exact_keys_payloads_and_first_verification_errors() {
    recovery_exact_content_case("key", "", "matched", None);
    recovery_exact_content_case("key/λ\0\n", "payload/λ\0\n", "matched", None);
    recovery_exact_content_case("\0", "full payload", "Matched", None);
    recovery_exact_content_case("key", "untouched", "matched\0", None);
    recovery_exact_content_case("key", "untouched", "matched", Some(""));
    recovery_exact_content_case("key/λ\0\n", "untouched", "matched", Some("error/λ\0\n"));
}

fn recovery_compatible_content_case(refresh: bool) {
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("skipped");
        reveal_strlit("producer-manifest/v1"); reveal_strlit("matched");
        reveal_strlit("different"); reveal_strlit("prefix/λ\0\n");
        reveal_strlit("prefix/λ"); reveal_strlit("\0\n"); reveal_strlit("");
        reveal_strlit("compatible"); reveal_strlit("miss-or-unavailable");
        reveal_strlit("incompatible");
        assert("success"@[0] != "failure"@[0]);
        assert("compatible"@.len() != "miss-or-unavailable"@.len());
        assert("compatible"@.len() != "incompatible"@.len());
        assert("different"@.len() != "prefix/λ\0\n"@.len());
        assert("prefix/λ\0\n"@ =~= "prefix/λ"@ + "\0\n"@);
        recovery_utf8_concat("prefix/λ"@, "\0\n"@);
        vstd::utf8::encode_utf8_valid_utf8("prefix/λ"@);
        vstd::utf8::encode_utf8_decode_utf8("prefix/λ"@);
        assert("prefix/λ".spec_bytes().len() > 0) by {
            if "prefix/λ".spec_bytes().len() == 0 {
                assert("prefix/λ".spec_bytes() == Seq::<u8>::empty());
                reveal(vstd::utf8::decode_utf8);
            }
        }
        assert("prefix/λ\0\n".spec_bytes().len() > 0);
        assert(forall|i: int| 0 <= i < "prefix/λ".spec_bytes().len()
            ==> "prefix/λ\0\n".spec_bytes()[i] == "prefix/λ".spec_bytes()[i]);
    }
    let verify = |trace, actual: &str|
        -> (out: (Vec<(u8, String)>, Result<RecoveryContentObservation, String>))
        ensures recovery_content_verify.ensures(
            (trace, actual, "payload/λ\0\n", "matched", None), out),
    { recovery_content_verify(trace, actual, "payload/λ\0\n", "matched", None) };
    let render = |trace, parts: [&str; 2]|
        -> (out: (Vec<(u8, String)>, String))
        ensures recovery_content_error.ensures((trace, parts, "unexpected error"), out),
    { recovery_content_error(trace, parts, "unexpected error") };
    let prefixes = [Some(""), None, Some("prefix/λ")];
    proof {
        assert(policy::restore_prefix_matches("prefix/λ\0\n", prefixes@[2]));
        assert(policy::compatible_restore_key("prefix/λ\0\n", prefixes@));
    }
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), Some("success"),
        Some("different"), Some("prefix/λ\0\n"), &prefixes, true, true, true,
        Some("producer-manifest/v1"), refresh, "id", verify, recovery_content_status, render);
    expect_restore_text(reason, "compatible");
    expect_cache_true(trace.len() == 2);
    expect_restore_text(trace[0].1.as_str(), "prefix/λ\0\n");
    expect_restore_text(trace[1].1.as_str(), "payload/λ\0\n");
    match result {
        Err(_) => expect_cache_true(false),
        Ok((action, value)) => {
            expect_cache_true(value.is_some());
            if refresh {
                match action { policy::RecoveryAction::Refresh => (), _ => expect_cache_true(false) }
            } else {
                match action { policy::RecoveryAction::Keep => (), _ => expect_cache_true(false) }
            }
        },
    }
}

#[test]
fn recovery_decision_verifies_compatible_prefix_before_optional_refresh() {
    recovery_compatible_content_case(false);
    recovery_compatible_content_case(true);
}

fn recovery_rejected_content_case(outcome: Option<&str>, outputs: bool, key: bool,
    expected: &str)
    requires expected@ == if match outcome { Some(outcome) => outcome@ == "success"@, None => false } {
            "E_CACHE_RECOVERY: malformed restore outputs for cache/λ\0\n"@
        } else { "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for cache/λ\0\n"@ },
        match outcome { Some(outcome) => outcome@ == "success"@ ==> (!outputs || !key), None => true },
        match outcome { Some(outcome) => outcome@ != "failure"@ && outcome@ != "skipped"@, None => true },
{
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("skipped");
        reveal(policy::recovery_decision_parts);
        reveal(policy::recovery_action_spec);
        assert(policy::recovery_decision_parts(policy::RecoveryDecisionError::MalformedOutputs,
            "cache/λ\0\n")[0]@
            == "E_CACHE_RECOVERY: malformed restore outputs for "@);
        assert(policy::recovery_decision_parts(policy::RecoveryDecisionError::UnknownOutcome,
            "cache/λ\0\n")[0]@
            == "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for "@);
    }
    let verify = |trace, actual: &str|
        -> (out: (Vec<(u8, String)>, Result<RecoveryContentObservation, String>))
        ensures recovery_content_verify.ensures(
            (trace, actual, "payload", "matched", Some("must not be called")), out),
    { recovery_content_verify(trace, actual, "payload", "matched", Some("must not be called")) };
    let render = |trace, parts: [&str; 2]|
        -> (out: (Vec<(u8, String)>, String))
        ensures recovery_content_error.ensures((trace, parts, expected), out),
    { recovery_content_error(trace, parts, expected) };
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), outcome,
        Some("key"), Some("key"), &[], true, outputs, key,
        Some("producer-manifest/v1"), true, "cache/λ\0\n", verify, recovery_content_status, render);
    expect_cache_true(trace.len() == 2);
    expect_cache_true(trace[0].0 == 2);
    expect_cache_true(trace[1].0 == 3);
    expect_restore_text(trace[1].1.as_str(), "cache/λ\0\n");
    if matches!(outcome, Some(outcome) if outcome.to_string() == "success".to_string()) {
        proof {
            assert(policy::recovery_action_spec(outcome, reason, true, outputs, key,
                None, None, false) == Err::<policy::RecoveryAction, policy::RecoveryDecisionError>(
                    policy::RecoveryDecisionError::MalformedOutputs));
        }
        expect_restore_text(trace[0].1.as_str(), "E_CACHE_RECOVERY: malformed restore outputs for ");
    } else {
        proof {
            assert(policy::recovery_action_spec(outcome, reason, true, outputs, key,
                None, None, false) == Err::<policy::RecoveryAction, policy::RecoveryDecisionError>(
                    policy::RecoveryDecisionError::UnknownOutcome));
        }
        expect_restore_text(trace[0].1.as_str(),
            "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for ");
    }
    match result {
        Err(actual) => expect_restore_text(actual.as_str(), expected),
        Ok(_) => expect_cache_true(false),
    }
}

#[test]
fn recovery_decision_rejects_original_outcome_and_shape_before_verification() {
    recovery_rejected_content_case(None, false, false,
        "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for cache/λ\0\n");
    recovery_rejected_content_case(Some("cancelled"), false, false,
        "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for cache/λ\0\n");
    recovery_rejected_content_case(Some("Success"), true, true,
        "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for cache/λ\0\n");
    recovery_rejected_content_case(Some("success"), false, true,
        "E_CACHE_RECOVERY: malformed restore outputs for cache/λ\0\n");
    recovery_rejected_content_case(Some("success"), true, false,
        "E_CACHE_RECOVERY: malformed restore outputs for cache/λ\0\n");
}

#[test]
fn recovery_decision_missing_key_discards_and_unregistered_method_keeps_without_callbacks() {
    let verify = |trace, actual: &str| recovery_content_verify(trace, actual,
        "payload", "matched", Some("must not be called"));
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), Some("success"),
        Some("key"), None, &[], true, true, true, Some("producer-manifest/v1"),
        true, "id", verify, recovery_content_status,
        |trace, parts| recovery_content_error(trace, parts, "unexpected error"));
    expect_cache_true(trace.is_empty());
    expect_restore_text(reason, "miss-or-unavailable");
    match result {
        Ok((policy::RecoveryAction::Discard, None)) => (),
        _ => expect_cache_true(false),
    }
    let verify = |trace, actual: &str| recovery_content_verify(trace, actual,
        "payload", "matched", Some("must not be called"));
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), Some("success"),
        Some("key"), Some("key"), &[], true, true, true, Some("Producer-manifest/v1"),
        true, "id", verify, recovery_content_status,
        |trace, parts| recovery_content_error(trace, parts, "unexpected error"));
    expect_cache_true(trace.is_empty());
    expect_restore_text(reason, "exact");
    match result {
        Ok((policy::RecoveryAction::Keep, None)) => (),
        _ => expect_cache_true(false),
    }
    let verify = |trace, actual: &str| recovery_content_verify(trace, actual,
        "original/λ\0\n", "ignored", None);
    let (trace, reason, result) = policy::decide_recovery_cache(Vec::new(), Some("success"),
        Some("key"), Some("key"), &[], true, true, true, Some("producer-manifest/v1"),
        true, "id", verify, recovery_content_missing_status,
        |trace, parts| recovery_content_error(trace, parts, "unexpected error"));
    expect_cache_true(trace.len() == 2);
    expect_restore_text(reason, "exact");
    expect_restore_text(trace[1].1.as_str(), "original/λ\0\n");
    match result {
        Ok((policy::RecoveryAction::Discard, Some(value))) =>
            expect_restore_text(value.payload.as_str(), "original/λ\0\n"),
        _ => expect_cache_true(false),
    }
}

fn recovery_preflight_case(enabled: bool, consumer: Option<&str>, prepare_error: Option<&str>,
    differs: bool, attempt_error: Option<&str>, decode_error: Option<&str>,
    object: bool, payload: &str)
{
    let prepare = |mut trace: Vec<(u8, String)>, actual: &str|
        -> (out: (Vec<(u8, String)>, Result<bool, String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 0u8, out.0@.last().1@ == actual@,
            match out.1 {
                Ok(value) => prepare_error is None && value == differs,
                Err(error) => match prepare_error {
                    Some(original) => error@ == original@, None => false,
                },
            },
    {
        let ghost previous = trace@;
        trace.push((0, actual.to_string()));
        assert(trace@.drop_last() =~= previous);
        (trace, match prepare_error {
            Some(error) => Err(error.to_string()), None => Ok(differs),
        })
    };
    let attempt = |mut trace: Vec<(u8, String)>|
        -> (out: (Vec<(u8, String)>, Result<(), String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 1u8,
            match out.1 {
                Ok(()) => attempt_error is None,
                Err(error) => match attempt_error {
                    Some(original) => error@ == original@, None => false,
                },
            },
    {
        let ghost previous = trace@;
        trace.push((1, "".to_string()));
        assert(trace@.drop_last() =~= previous);
        (trace, match attempt_error {
            Some(error) => Err(error.to_string()), None => Ok(()),
        })
    };
    let decode = |mut trace: Vec<(u8, String)>|
        -> (out: (Vec<(u8, String)>, Result<String, String>))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 2u8,
            match out.1 {
                Ok(value) => decode_error is None && value@ == payload@,
                Err(error) => match decode_error {
                    Some(original) => error@ == original@, None => false,
                },
            },
    {
        let ghost previous = trace@;
        trace.push((2, "".to_string()));
        assert(trace@.drop_last() =~= previous);
        (trace, match decode_error {
            Some(error) => Err(error.to_string()), None => Ok(payload.to_string()),
        })
    };
    let is_object = |mut trace: Vec<(u8, String)>, value: &String|
        -> (out: (Vec<(u8, String)>, bool))
        ensures out.0@.len() == trace@.len() + 1, out.0@.drop_last() == trace@,
            out.0@.last().0 == 3u8, out.0@.last().1@ == value@, out.1 == object,
    {
        let ghost previous = trace@;
        trace.push((3, value.clone()));
        assert(trace@.drop_last() =~= previous);
        (trace, object)
    };
    let (trace, result) = policy::preflight_recovery(Vec::new(), enabled, consumer,
        prepare, attempt, decode, is_object);
    let calls = if !enabled || consumer.is_none() { 0usize }
        else if prepare_error.is_some() || differs { 1usize }
        else if attempt_error.is_some() { 2usize }
        else if decode_error.is_some() { 3usize } else { 4usize };
    expect_cache_true(trace.len() == calls);
    if calls > 0 {
        expect_cache_true(trace[0].0 == 0);
        match consumer {
            Some(expected) => expect_restore_text(trace[0].1.as_str(), expected),
            None => expect_cache_true(false),
        }
    }
    if calls > 1 { expect_cache_true(trace[1].0 == 1); }
    if calls > 2 { expect_cache_true(trace[2].0 == 2); }
    if calls > 3 {
        expect_cache_true(trace[3].0 == 3);
        expect_restore_text(trace[3].1.as_str(), payload);
    }
    let failure = if !enabled {
        Some("E_CACHE_RECOVERY: recovery is not registered")
    } else if consumer.is_none() {
        Some("E_CACHE_RECOVERY: consumer missing")
    } else if prepare_error.is_some() { prepare_error }
    else if differs {
        Some("E_CACHE_RECOVERY: original plan differs from current registration or host")
    } else if attempt_error.is_some() { attempt_error }
    else if decode_error.is_some() { decode_error }
    else if !object { Some("E_CACHE_RECOVERY: native step observations missing") }
    else { None };
    match result {
        Ok(value) => {
            expect_cache_true(failure.is_none());
            expect_restore_text(value.as_str(), payload);
        },
        Err(error) => match failure {
            Some(expected) => expect_restore_text(error.as_str(), expected),
            None => expect_cache_true(false),
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_preflight_rejects_disabled_or_missing_consumer_without_calls() {
    recovery_preflight_case(false, None, Some("prepare"), true,
        Some("attempt"), Some("decode"), false, "unused");
    recovery_preflight_case(false, Some(""), None, false, None, None, true, "");
    recovery_preflight_case(true, None, Some("prepare"), true,
        Some("attempt"), Some("decode"), false, "unused");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_preflight_preserves_prepare_failure_and_plan_mismatch_priority() {
    recovery_preflight_case(true, Some("check/λ\0\n"), Some("prepare/λ\0\n"), true,
        Some("attempt"), Some("decode"), false, "unused");
    recovery_preflight_case(true, Some(""), Some(""), false, None, None, true, "");
    recovery_preflight_case(true, Some("check.one"), None, true,
        Some("attempt"), Some("decode"), false, "unused");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_preflight_preserves_attempt_and_decode_failure_before_later_calls() {
    recovery_preflight_case(true, Some("check.one"), None, false,
        Some("attempt/λ\0\n"), Some("decode"), false, "unused");
    recovery_preflight_case(true, Some("check.one"), None, false,
        None, Some("decode/λ\0\n"), false, "unused");
    recovery_preflight_case(true, Some(""), None, false, None, Some(""), true, "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_preflight_checks_decoded_value_and_returns_it_unchanged() {
    recovery_preflight_case(true, Some("check.one"), None, false, None, None, false, "");
    recovery_preflight_case(true, Some("check/λ\0\n"), None, false,
        None, None, true, "steps/λ\0\n");
    recovery_preflight_case(true, Some(""), None, false, None, None, true, "");
}

enum ExpectedFinalError {
    Publication(Option<String>, String),
    Recovery(String, String),
    Encoding(String),
}

fn recovery_finalization_case(retain_ok: bool, pointer_ok: bool, recovery: Option<&str>,
    warn: bool, encode_ok: bool, path: &str, raw_error: &str)
{
    let retain = |mut trace: Vec<u8>| -> (out: (Vec<u8>, Result<String, String>))
        ensures out.0@ == trace@.push(0u8), match out.1 {
            Ok(original) => retain_ok && original@ == path@,
            Err(error) => !retain_ok && error@ == raw_error@,
        },
    {
        trace.push(0);
        (trace, if retain_ok { Ok(path.to_string()) } else { Err(raw_error.to_string()) })
    };
    let pointer = |mut trace: Vec<u8>, original: &String|
        -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == trace@.push(1u8), match out.1 {
            Ok(()) => pointer_ok,
            Err(error) => !pointer_ok && error@ == raw_error@,
        },
    {
        trace.push(1);
        (trace, if pointer_ok { Ok(()) } else { Err(raw_error.to_string()) })
    };
    let warning = |mut trace: Vec<u8>, original: &String| -> (out: Vec<u8>)
        ensures out@ == trace@.push(2u8),
    {
        trace.push(2);
        trace
    };
    let encode = |mut trace: Vec<u8>, original: String|
        -> (out: (Vec<u8>, Result<String, ExpectedFinalError>))
        ensures out.0@ == trace@.push(3u8), match out.1 {
            Ok(text) => encode_ok && text == original,
            Err(error) => !encode_ok && match error {
                ExpectedFinalError::Encoding(error) => error@ == raw_error@,
                _ => false,
            },
        },
    {
        trace.push(3);
        (trace, if encode_ok { Ok(original) }
            else { Err(ExpectedFinalError::Encoding(raw_error.to_string())) })
    };
    let publication_error = |recovery: Option<String>, publication: String|
        -> (out: ExpectedFinalError)
        ensures out == ExpectedFinalError::Publication(recovery, publication),
    { ExpectedFinalError::Publication(recovery, publication) };
    let recovery_error = |error: String, original: String| -> (out: ExpectedFinalError)
        ensures out == ExpectedFinalError::Recovery(error, original),
    { ExpectedFinalError::Recovery(error, original) };
    let result = match recovery {
        Some(error) => Err(error.to_string()), None => Ok(()),
    };
    let (trace, result) = policy::finalize_recovery(Vec::new(), result, warn,
        retain, pointer, warning, encode, &publication_error, &recovery_error);
    assert(trace@ == if !retain_ok { seq![0u8] }
        else if !pointer_ok || recovery is Some { seq![0u8, 1u8] }
        else if warn { seq![0u8, 1u8, 2u8, 3u8] } else { seq![0u8, 1u8, 3u8] });
    expect_cache_true(trace[0] == 0);
    if !retain_ok {
        expect_cache_true(trace.len() == 1);
    } else {
        expect_cache_true(trace[1] == 1);
        if !pointer_ok || recovery.is_some() {
            expect_cache_true(trace.len() == 2);
        } else if warn {
            expect_cache_true(trace.len() == 4);
            expect_cache_true(trace[2] == 2);
            expect_cache_true(trace[3] == 3);
        } else {
            expect_cache_true(trace.len() == 3);
            expect_cache_true(trace[2] == 3);
        }
    }
    if !retain_ok || !pointer_ok {
        match result {
            Err(ExpectedFinalError::Publication(failed, publication)) => {
                expect_restore_text(publication.as_str(), raw_error);
                match failed {
                    Some(error) => match recovery {
                        Some(expected) => expect_restore_text(error.as_str(), expected),
                        None => expect_cache_true(false),
                    },
                    None => expect_cache_true(recovery.is_none()),
                }
            },
            _ => expect_cache_true(false),
        }
    } else if let Some(expected) = recovery {
        match result {
            Err(ExpectedFinalError::Recovery(error, original)) => {
                expect_restore_text(error.as_str(), expected);
                expect_restore_text(original.as_str(), path);
            },
            _ => expect_cache_true(false),
        }
    } else if !encode_ok {
        match result {
            Err(ExpectedFinalError::Encoding(error)) => expect_restore_text(error.as_str(), raw_error),
            _ => expect_cache_true(false),
        }
    } else {
        match result {
            Ok(text) => expect_restore_text(text.as_str(), path),
            _ => expect_cache_true(false),
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_finalization_stops_at_retention_or_pointer_failure() {
    recovery_finalization_case(false, false, None, false, false, "unused", "retain denied");
    recovery_finalization_case(false, true, Some("restore/λverus! {

\n"), true, true,
        "unused", "retain/λverus! {

\n");
    recovery_finalization_case(true, false, None, true, true, "original", "pointer denied");
    recovery_finalization_case(true, false, Some(""), false, false, "original/λverus! {

\n", "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_finalization_preserves_recovery_error_after_publication() {
    recovery_finalization_case(true, true, Some("restore denied"), false, true,
        "original", "unused");
    recovery_finalization_case(true, true, Some("restore/λverus! {

\n"), true, false,
        "original/λverus! {

\n", "unused");
    recovery_finalization_case(true, true, Some(""), true, true, "", "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_finalization_warns_before_encoding_and_keeps_encoding_failure() {
    recovery_finalization_case(true, true, None, false, true, "original", "unused");
    recovery_finalization_case(true, true, None, true, true, "original/λverus! {

\n", "unused");
    recovery_finalization_case(true, true, None, false, false, "original", "encode denied");
    recovery_finalization_case(true, true, None, true, false, "", "encode/λverus! {

\n");
}

pub open spec fn removal_event(trace: Seq<(u8, usize, String)>, previous: Seq<(u8, usize, String)>,
    kind: u8, index: usize, payload: Seq<char>) -> bool {
    trace.len() == previous.len() + 1 && trace.drop_last() == previous
        && trace.last().0 == kind && trace.last().1 == index && trace.last().2@ == payload
}

pub open spec fn removal_trace_prefix(trace: Seq<(u8, usize, String)>, count: int) -> bool {
    0 <= count && trace.len() == 1 + 2 * count
        && trace[0].0 == 0 && trace[0].1 == 0 && trace[0].2@ == ""@
        && forall|i: int| 0 <= i < count ==>
            #[trigger] trace[1 + 2 * i].0 == 1 && trace[1 + 2 * i].1 == i
                && trace[1 + 2 * i].2@ == ""@
                && trace[2 + 2 * i].0 == 2 && trace[2 + 2 * i].1 == i
                && trace[2 + 2 * i].2@ == if i % 2 == 0 { "removed"@ } else { "absent"@ }
}

pub open spec fn removal_success(next: Seq<(u8, usize, String)>,
    previous: Seq<(u8, usize, String)>, index: int) -> bool {
    next.len() == previous.len() + 2 && next.subrange(0, previous.len() as int) == previous
        && next[previous.len() as int].0 == 1 && next[previous.len() as int].1 == index
        && next[previous.len() as int].2@ == ""@
        && next[previous.len() as int + 1].0 == 2 && next[previous.len() as int + 1].1 == index
        && next[previous.len() as int + 1].2@ == if index % 2 == 0 { "removed"@ } else { "absent"@ }
}

proof fn removal_trace_step(previous: Seq<(u8, usize, String)>, next: Seq<(u8, usize, String)>, end: int)
    requires 0 < end, removal_trace_prefix(previous, end - 1),
        removal_success(next, previous, end - 1),
    ensures removal_trace_prefix(next, end),
{
        assert forall|i: int| 0 <= i < end implies
            #[trigger] next[1 + 2 * i].0 == 1 && next[1 + 2 * i].1 == i
                && next[1 + 2 * i].2@ == ""@
                && next[2 + 2 * i].0 == 2 && next[2 + 2 * i].1 == i
                && next[2 + 2 * i].2@ == if i % 2 == 0 { "removed"@ } else { "absent"@ } by {
            if i < end - 1 {
                assert(previous[1 + 2 * i].0 == 1);
                assert(previous[2 + 2 * i].2@ == if i % 2 == 0 { "removed"@ } else { "absent"@ });
                assert(next[1 + 2 * i] == previous[1 + 2 * i]);
                assert(next[2 + 2 * i] == previous[2 + 2 * i]);
            }
        }
}

fn recovery_removals_case(paths: &Vec<(String, usize, String)>, fail_at: usize,
    raw_error: &str, publish_ok: bool)
    requires paths.len() <= 3, fail_at <= paths.len(),
{
    let trace = Vec::<(u8, usize, String)>::new();
    let ghost initial = trace;
    let publish = |mut trace: Vec<(u8, usize, String)>|
        -> (out: (Vec<(u8, usize, String)>, Result<(), String>))
        ensures removal_event(out.0@, trace@, 0u8, 0usize, ""@),
            if publish_ok { out.1 == Ok::<(), String>(()) }
            else { match out.1 { Err(error) => error@ == raw_error@, _ => false } },
    {
        let ghost previous = trace@;
        trace.push((0, 0, "".to_string()));
        assert(trace@.drop_last() =~= previous);
        (trace, if publish_ok { Ok(()) } else { Err(raw_error.to_string()) })
    };
    let remove = |mut trace: Vec<(u8, usize, String)>, index: usize|
        -> (out: (Vec<(u8, usize, String)>, Result<&'static str, String>))
        requires index < paths.len(),
        ensures removal_event(out.0@, trace@, 1u8, index, ""@),
            if index == fail_at { match out.1 { Err(error) => error@ == raw_error@, _ => false } }
            else { match out.1 {
                Ok(status) => status@ == if index % 2 == 0 { "removed"@ } else { "absent"@ },
                _ => false,
            } },
    {
        let ghost previous = trace@;
        trace.push((1, index, "".to_string()));
        assert(trace@.drop_last() =~= previous);
        (trace, if index == fail_at { Err(raw_error.to_string()) }
            else if index % 2 == 0 { Ok("removed") } else { Ok("absent") })
    };
    let success = |mut trace: Vec<(u8, usize, String)>, index: usize, status: &'static str|
        -> (out: Vec<(u8, usize, String)>)
        ensures removal_event(out@, trace@, 2u8, index, status@),
    {
        let ghost previous = trace@;
        trace.push((2, index, status.to_string()));
        assert(trace@.drop_last() =~= previous);
        trace
    };
    let failure = |mut trace: Vec<(u8, usize, String)>, index: usize, error: &String|
        -> (out: Vec<(u8, usize, String)>)
        ensures removal_event(out@, trace@, 3u8, index, error@),
    {
        let ghost previous = trace@;
        trace.push((3, index, error.clone()));
        assert(trace@.drop_last() =~= previous);
        trace
    };
    let (trace, result) = policy::run_recovery_removals(
        trace, paths, publish, &remove, &success, &failure);
    proof {
        let (published, published_result) = choose|published: Vec<(u8, usize, String)>,
            published_result: Result<(), String>|
            #[trigger] publish.ensures((initial,), (published, published_result))
            && match published_result {
                Err(error) => trace == published && match result {
                    Err(parts) => parts.0@ == ""@ && parts.1 == error
                        && parts.2@ == ""@ && parts.3@ == ""@,
                    _ => false,
                },
                Ok(()) => policy::recovery_paths_result(paths@, published,
                    &remove, &success, &failure, (trace, result)),
            };
        if publish_ok {
            let states = choose|states: Seq<Vec<(u8, usize, String)>>|
                #[trigger] policy::recovery_removal_prefix(paths@, states, published,
                    &remove, &success, &failure)
                && match result {
                    Ok(()) => states.len() == paths.len() + 1 && trace == states.last(),
                    Err(error) => states.len() <= paths.len()
                        && policy::recovery_removal_step(states.last(),
                            (states.len() - 1) as usize, &paths@[states.len() - 1].2,
                            &remove, &success, &failure, (trace, Err::<(), policy::RecoveryRemovalError>(error))),
                };
            assert forall|i: int| 0 <= i < states.len() - 1 implies i != fail_at
                && removal_success(states[i + 1]@, #[trigger] states[i]@, i) by {
                assert(policy::recovery_removal_step(states[i], i as usize, &paths@[i].2,
                    &remove, &success, &failure, (states[i + 1], Ok::<(), policy::RecoveryRemovalError>(()))));
                let (observed, removed) = choose|observed: Vec<(u8, usize, String)>,
                    removed: Result<&'static str, String>|
                    #[trigger] remove.ensures((states[i], i as usize), (observed, removed))
                    && match removed {
                        Ok(status) => success.ensures((observed, i as usize, status), states[i + 1]),
                        Err(_) => false,
                    };
                assert(i != fail_at);
                assert(states[i + 1]@.subrange(0, states[i]@.len() as int) =~= states[i]@) by {
                    assert forall|k: int| 0 <= k < states[i]@.len() implies
                        states[i + 1]@[k] == states[i]@[k] by {
                        assert(observed@[k] == states[i]@[k]);
                        assert(states[i + 1]@[k] == observed@[k]);
                    }
                }
                assert(removal_success(states[i + 1]@, states[i]@, i));
            }
            let i = states.len() - 1;
            if i > 0 {
                assert(removal_success(states[1]@, states[0]@, 0));
                removal_trace_step(states[0]@, states[1]@, 1);
            }
            if i > 1 {
                assert(removal_success(states[2]@, states[1]@, 1));
                removal_trace_step(states[1]@, states[2]@, 2);
            }
            if i > 2 {
                assert(removal_success(states[3]@, states[2]@, 2));
                removal_trace_step(states[2]@, states[3]@, 3);
            }
            assert(removal_trace_prefix(states.last()@, i));
            match &result {
                Ok(()) => {
                    if fail_at < paths.len() {
                        assert(removal_success(states[fail_at as int + 1]@,
                            states[fail_at as int]@, fail_at as int));
                    }
                    assert(fail_at == paths.len());
                    assert(removal_trace_prefix(trace@, paths.len() as int));
                },
                Err(error) => {
                    let (observed, removed) = choose|observed: Vec<(u8, usize, String)>,
                        removed: Result<&'static str, String>|
                        #[trigger] remove.ensures((states.last(), i as usize), (observed, removed))
                        && match removed {
                            Ok(_) => false,
                            Err(original) => failure.ensures((observed, i as usize, &original), trace)
                                && error.0@ == "E_CACHE_RECOVERY: "@ && error.1 == paths@[i].2
                                && error.2@ == ": "@ && error.3 == original,
                        };
                    assert(i == fail_at);
                    assert(trace@.len() == 3 + 2 * fail_at);
                    assert(trace@[1 + 2 * fail_at].0 == 1);
                    assert(trace@[2 + 2 * fail_at].0 == 3);
                    assert(trace@[2 + 2 * fail_at].1 == fail_at);
                    assert(trace@[2 + 2 * fail_at].2@ == raw_error@);
                    assert forall|j: int| 0 <= j < fail_at implies
                        #[trigger] trace@[1 + 2 * j].0 == 1 && trace@[1 + 2 * j].1 == j
                            && trace@[2 + 2 * j].0 == 2 && trace@[2 + 2 * j].1 == j
                            && trace@[2 + 2 * j].2@ == if j % 2 == 0 { "removed"@ } else { "absent"@ } by {
                        assert(states.last()@[1 + 2 * j].0 == 1);
                        assert(states.last()@[2 + 2 * j].2@ == if j % 2 == 0 { "removed"@ } else { "absent"@ });
                        assert(trace@[1 + 2 * j] == states.last()@[1 + 2 * j]);
                        assert(trace@[2 + 2 * j] == states.last()@[2 + 2 * j]);
                    }
                },
            }
        }
    }
    if !publish_ok {
        expect_cache_true(trace.len() == 1);
        expect_cache_true(trace[0].0 == 0);
        match result { Err(parts) => {
                expect_restore_text(parts.0, "");
                expect_restore_text(parts.1.as_str(), raw_error);
                expect_restore_text(parts.2, "");
                expect_restore_text(parts.3.as_str(), "");
            },
            _ => expect_cache_true(false) }
    } else {
        let count = if fail_at < paths.len() { fail_at } else { paths.len() };
        let mut i = 0;
        while i < count
            invariant 0 <= i <= count, count <= paths.len(), count <= 3,
                trace@.len() >= 1 + 2 * count,
                forall|j: int| 0 <= j < count ==>
                    #[trigger] trace@[1 + 2 * j].0 == 1 && trace@[1 + 2 * j].1 == j
                        && trace@[2 + 2 * j].0 == 2 && trace@[2 + 2 * j].1 == j
                        && trace@[2 + 2 * j].2@ == if j % 2 == 0 { "removed"@ } else { "absent"@ },
            decreases count - i,
        {
            expect_cache_true(trace[1 + 2 * i].0 == 1);
            expect_cache_true(trace[1 + 2 * i].1 == i);
            expect_cache_true(trace[2 + 2 * i].0 == 2);
            expect_cache_true(trace[2 + 2 * i].1 == i);
            expect_restore_text(trace[2 + 2 * i].2.as_str(),
                if i % 2 == 0 { "removed" } else { "absent" });
            i += 1;
        }
        if fail_at < paths.len() {
            expect_cache_true(trace.len() == 3 + 2 * fail_at);
            expect_cache_true(trace[2 + 2 * fail_at].0 == 3);
            expect_cache_true(trace[2 + 2 * fail_at].1 == fail_at);
            expect_restore_text(trace[2 + 2 * fail_at].2.as_str(), raw_error);
            match result { Err(parts) => {
                    expect_restore_text(parts.0, "E_CACHE_RECOVERY: ");
                    expect_restore_text(parts.1.as_str(), paths[fail_at].2.as_str());
                    expect_restore_text(parts.2, ": ");
                    expect_restore_text(parts.3.as_str(), raw_error);
                },
                _ => expect_cache_true(false) }
        } else {
            expect_cache_true(trace.len() == 1 + 2 * paths.len());
            expect_cache_true(result.is_ok());
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_removals_publish_before_empty_or_complete_deletion() {
    let mut paths = Vec::new();
    recovery_removals_case(&paths, 0, "", true);
    paths.push(("first".to_string(), 9, "first/path".to_string()));
    recovery_removals_case(&paths, 1, "", true);
    paths.push(("second".to_string(), 0, "second/λ\0\n".to_string()));
    paths.push(("first".to_string(), 2, "".to_string()));
    recovery_removals_case(&paths, 3, "unused", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_removals_stop_after_first_middle_or_last_failure() {
    let mut paths = Vec::new();
    paths.push(("first".to_string(), 9, "first/path".to_string()));
    paths.push(("second".to_string(), 0, "second/λ\0\n".to_string()));
    paths.push(("first".to_string(), 2, "".to_string()));
    recovery_removals_case(&paths, 0, "denied", true);
    recovery_removals_case(&paths, 1, "error/λ\0\n", true);
    recovery_removals_case(&paths, 2, "", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_removals_do_not_delete_after_failed_intent_publication() {
    let mut paths = Vec::new();
    recovery_removals_case(&paths, 0, "publish/λ\0\n", false);
    paths.push(("first".to_string(), 0, "first".to_string()));
    recovery_removals_case(&paths, 0, "", false);
    recovery_removals_case(&paths, 1, "publish denied", false);
}

fn recovery_entry_case(
    output_probe: policy::RecoveryProbe, intent_probe: policy::RecoveryProbe,
    replay_result: Result<u64, String>, not_found: u32, intent_path: &str,
    wanted_call: u8, wanted: Result<Option<u64>, (&str, &str, &str)>,
)
    requires match output_probe {
        Err(error) => wanted_call == 0 && match wanted {
            Err(parts) => parts.0@ == ""@ && parts.1@ == error@ && parts.2@ == ""@,
            _ => false,
        },
        Ok(Ok(())) => wanted_call == 2 && match replay_result {
            Ok(value) => wanted == Ok::<Option<u64>, (&str, &str, &str)>(Some(value)),
            Err(error) => match wanted {
                Err(parts) => parts.0@ == ""@ && parts.1@ == error@ && parts.2@ == ""@,
                _ => false,
            },
        },
        Ok(Err((kind, error))) => if kind != not_found {
            wanted_call == 0 && match wanted {
                Err(parts) => parts.0@ == "E_CACHE_RECOVERY: result metadata: "@
                    && parts.1@ == error@ && parts.2@ == ""@,
                _ => false,
            }
        } else {
            wanted_call == 1 && match intent_probe {
                Err(error) => match wanted {
                    Err(parts) => parts.0@ == ""@ && parts.1@ == error@ && parts.2@ == ""@,
                    _ => false,
                },
                Ok(Ok(())) => match wanted {
                    Err(parts) => parts.0@ == "E_CACHE_RECOVERY: unfinished original intent "@
                        && parts.1@ == intent_path@ && parts.2@ == "; no automatic repeat"@,
                    _ => false,
                },
                Ok(Err((kind, error))) => if kind == not_found {
                    wanted == Ok::<Option<u64>, (&str, &str, &str)>(None)
                } else { match wanted {
                    Err(parts) => parts.0@ == "E_CACHE_RECOVERY: intent metadata: "@
                        && parts.1@ == error@ && parts.2@ == ""@,
                    _ => false,
                } },
            }
        },
    },
{
    let trace = Vec::<u8>::new();
    let ghost initial = trace;
    let output = |mut trace: Vec<u8>| -> (out: (Vec<u8>, policy::RecoveryProbe))
        ensures out.0@ == trace@.push(0u8), out.1 == output_probe,
    { trace.push(0); (trace, output_probe) };
    let intent = |mut trace: Vec<u8>| -> (out: (Vec<u8>, policy::RecoveryProbe))
        ensures out.0@ == trace@.push(1u8), out.1 == intent_probe,
    { trace.push(1); (trace, intent_probe) };
    let replay = |mut trace: Vec<u8>| -> (out: (Vec<u8>, Result<u64, String>))
        ensures out.0@ == trace@.push(2u8), out.1 == replay_result,
    { trace.push(2); (trace, replay_result) };
    let (trace, result) = policy::select_recovery_entry(
        trace, not_found, intent_path, output, intent, replay);
    proof {
        let (observed, observation, checked) = choose|observed: Vec<u8>,
            observation: policy::RecoveryProbe, checked: Result<bool, policy::RecoveryEntryError>|
            #[trigger] output.ensures((initial,), (observed, observation))
            && #[trigger] policy::recovery_probe_matches(observation, not_found,
                "E_CACHE_RECOVERY: result metadata: ", checked)
            && match checked {
                Err(error) => trace == observed
                    && result == Err::<Option<u64>, policy::RecoveryEntryError>(error),
                Ok(true) => exists|replayed: Result<u64, String>|
                    #[trigger] replay.ensures((observed,), (trace, replayed))
                    && match replayed {
                        Ok(value) => result == Ok::<Option<u64>, policy::RecoveryEntryError>(Some(value)),
                        Err(error) => result == Err::<Option<u64>, policy::RecoveryEntryError>(("", error, "")),
                    },
                Ok(false) => exists|probed: Vec<u8>, probe: policy::RecoveryProbe,
                    checked: Result<bool, policy::RecoveryEntryError>|
                    #[trigger] intent.ensures((observed,), (probed, probe))
                    && trace == probed && #[trigger] policy::recovery_probe_matches(probe, not_found,
                        "E_CACHE_RECOVERY: intent metadata: ", checked)
                    && match checked {
                        Err(error) => result == Err::<Option<u64>, policy::RecoveryEntryError>(error),
                        Ok(false) => result == Ok::<Option<u64>, policy::RecoveryEntryError>(None),
                        Ok(true) => match result {
                            Err(parts) => parts.0@ == "E_CACHE_RECOVERY: unfinished original intent "@
                                && parts.1@ == intent_path@
                                && parts.2@ == "; no automatic repeat"@,
                            _ => false,
                        },
                    },
            };
        assert(observation == output_probe);
    }
    expect_cache_true(trace.len() == if wanted_call == 0 { 1 } else { 2 });
    expect_cache_true(trace[0] == 0);
    if wanted_call != 0 { expect_cache_true(trace[1] == wanted_call); }
    match (result, wanted) {
        (Ok(actual), Ok(expected)) => expect_cache_true(actual == expected),
        (Err(actual), Err(expected)) => {
            expect_restore_text(actual.0, expected.0);
            expect_restore_text(actual.1.as_str(), expected.1);
            expect_restore_text(actual.2, expected.2);
        },
        _ => expect_cache_true(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_entry_replays_before_reading_any_intent() {
    recovery_entry_case(Ok(Ok(())), Ok(Ok(())), Ok(0), 7, "intent", 2, Ok(Some(0)));
    recovery_entry_case(Ok(Ok(())), Err("unreadable intent".to_string()),
        Ok(u64::MAX), 7, "intent", 2, Ok(Some(u64::MAX)));
    recovery_entry_case(Ok(Ok(())), Ok(Err((8, "intent metadata".to_string()))),
        Err("replay/λ\0\n".to_string()), 7, "intent", 2, Err(("", "replay/λ\0\n", "")));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_entry_requires_both_original_paths_to_be_absent() {
    recovery_entry_case(Ok(Err((7, "output absent".to_string()))),
        Ok(Err((7, "intent absent".to_string()))), Ok(42), 7, "intent", 1, Ok(None));
    recovery_entry_case(Ok(Err((u32::MAX, "".to_string()))),
        Ok(Err((u32::MAX, "".to_string()))), Err("unused replay".to_string()),
        u32::MAX, "", 1, Ok(None));
    recovery_entry_case(Ok(Err((7, "absent".to_string()))), Ok(Ok(())), Ok(42),
        7, "意图/λ\0\n", 1, Err(("E_CACHE_RECOVERY: unfinished original intent ",
            "意图/λ\0\n", "; no automatic repeat")));
    recovery_entry_case(Ok(Err((7, "absent".to_string()))), Ok(Ok(())), Ok(42),
        7, "", 1, Err(("E_CACHE_RECOVERY: unfinished original intent ",
            "", "; no automatic repeat")));
}

fn recovery_entry_preserves_original_errors(error: &str) {
    recovery_entry_case(Err(error.to_string()), Ok(Ok(())), Ok(42), 7, "intent", 0,
        Err(("", error, "")));
    recovery_entry_case(Ok(Err((0, error.to_string()))), Ok(Ok(())), Ok(42),
        u32::MAX, "intent", 0, Err(("E_CACHE_RECOVERY: result metadata: ", error, "")));
    recovery_entry_case(Ok(Err((7, "absent".to_string()))), Err(error.to_string()),
        Ok(42), 7, "intent", 1, Err(("", error, "")));
    recovery_entry_case(Ok(Err((7, "absent".to_string()))),
        Ok(Err((u32::MAX, error.to_string()))), Ok(42), 7, "intent", 1,
        Err(("E_CACHE_RECOVERY: intent metadata: ", error, "")));
    recovery_entry_case(Ok(Ok(())), Ok(Ok(())), Err(error.to_string()),
        7, "intent", 2, Err(("", error, "")));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_entry_preserves_empty_unicode_nul_and_newline_errors() {
    recovery_entry_preserves_original_errors("");
    recovery_entry_preserves_original_errors("原始错误/λ\0\n");
}

fn recovery_removal_case(
    observation: Result<(bool, bool), (u32, String)>, not_found: u32,
    directory_result: Result<(), String>, file_result: Result<(), String>,
    wanted_call: u8, wanted: Result<&str, &str>,
)
    requires match observation {
        Err((kind, error)) => wanted_call == 0 && if kind == not_found {
            wanted == Ok::<&str, &str>("absent")
        } else { match wanted { Err(text) => text@ == error@, _ => false } },
        Ok((is_directory, is_file)) => if !is_directory && !is_file {
            wanted_call == 0 && wanted == Err::<&str, &str>(
                "cache artifact is neither a regular file nor a directory")
        } else {
            wanted_call == (if is_directory { 1u8 } else { 2u8 })
                && match if is_directory { directory_result } else { file_result } {
                    Ok(_) => wanted == Ok::<&str, &str>("removed"),
                    Err(error) => match wanted { Err(text) => text@ == error@, _ => false },
                }
        },
    },
{
    let trace = Vec::<u8>::new();
    let ghost initial = trace;
    let metadata = |mut trace: Vec<u8>|
        -> (out: (Vec<u8>, Result<(bool, bool), (u32, String)>))
        ensures out.0@ == trace@.push(0u8), out.1 == observation,
    { trace.push(0); (trace, observation) };
    let directory = |mut trace: Vec<u8>| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == trace@.push(1u8), out.1 == directory_result,
    { trace.push(1); (trace, directory_result) };
    let file = |mut trace: Vec<u8>| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == trace@.push(2u8), out.1 == file_result,
    { trace.push(2); (trace, file_result) };
    let (trace, result) = policy::remove_recovery_output(
        trace, not_found, metadata, directory, file);
    proof {
        let (observed, original) = choose|observed: Vec<u8>,
            original: Result<(bool, bool), (u32, String)>|
            #[trigger] metadata.ensures((initial,), (observed, original))
                && match original {
                    Err((kind, error)) => trace == observed && if kind == not_found {
                        result == Ok::<&'static str, String>("absent")
                    } else { result == Err::<&'static str, String>(error) },
                    Ok((is_directory, is_file)) => if !is_directory && !is_file {
                        trace == observed && match result {
                            Err(error) => error@ ==
                                "cache artifact is neither a regular file nor a directory"@,
                            Ok(_) => false,
                        }
                    } else {
                        exists|removed: Result<(), String>|
                            (if is_directory {
                                directory.ensures((observed,), (trace, removed))
                            } else { file.ensures((observed,), (trace, removed)) })
                            && match removed {
                                Ok(_) => result == Ok::<&'static str, String>("removed"),
                                Err(error) => result == Err::<&'static str, String>(error),
                            }
                    },
                };
        assert(original == observation);
    }
    expect_cache_true(trace.len() == if wanted_call == 0 { 1 } else { 2 });
    expect_cache_true(trace[0] == 0);
    if wanted_call != 0 { expect_cache_true(trace[1] == wanted_call); }
    match (result, wanted) {
        (Ok(actual), Ok(expected)) => expect_restore_text(actual, expected),
        (Err(actual), Err(expected)) => expect_restore_text(actual.as_str(), expected),
        _ => expect_cache_true(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_removal_observes_before_selecting_one_operation() {
    recovery_removal_case(Ok((true, false)), 7, Ok(()), Err("unused file".to_string()),
        1, Ok("removed"));
    recovery_removal_case(Ok((false, true)), 7, Err("unused directory".to_string()), Ok(()),
        2, Ok("removed"));
    recovery_removal_case(Ok((true, true)), 7, Ok(()), Err("unused file".to_string()),
        1, Ok("removed"));
    recovery_removal_case(Ok((false, false)), 7, Ok(()), Ok(()), 0,
        Err("cache artifact is neither a regular file nor a directory"));
    recovery_removal_case(Err((7, "missing original".to_string())), 7,
        Err("unused directory".to_string()), Err("unused file".to_string()), 0, Ok("absent"));
    recovery_removal_case(Err((u32::MAX, "missing original".to_string())), u32::MAX,
        Ok(()), Ok(()), 0, Ok("absent"));
}

fn recovery_removal_preserves_the_complete_first_error(error: &str) {
    recovery_removal_case(Err((8, error.to_string())), 7, Ok(()), Ok(()), 0, Err(error));
    recovery_removal_case(Err((0, error.to_string())), u32::MAX,
        Err("unused directory".to_string()), Err("unused file".to_string()), 0, Err(error));
    recovery_removal_case(Ok((true, false)), 7, Err(error.to_string()), Ok(()), 1, Err(error));
    recovery_removal_case(Ok((false, true)), 7, Ok(()), Err(error.to_string()), 2, Err(error));
    recovery_removal_case(Ok((true, true)), 7,
        Err(error.to_string()), Ok(()), 1, Err(error));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_removal_keeps_empty_unicode_and_control_error_payloads() {
    recovery_removal_preserves_the_complete_first_error("");
    recovery_removal_preserves_the_complete_first_error("恢复/λ\0\n: 原错误");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_actions_keep_discard_and_refresh_have_distinct_effects() {
    let keep = policy::RecoveryAction::Keep;
    expect_cache_true(!keep.discards_outputs());
    expect_cache_true(!keep.refreshes_sources());
    expect_restore_text(keep.initial_status(), "not-required");
    let discard = policy::RecoveryAction::Discard;
    expect_cache_true(discard.discards_outputs());
    expect_cache_true(!discard.refreshes_sources());
    expect_restore_text(discard.initial_status(), "pending");
    let refresh = policy::RecoveryAction::Refresh;
    expect_cache_true(!refresh.discards_outputs());
    expect_cache_true(refresh.refreshes_sources());
    expect_restore_text(refresh.initial_status(), "not-required");
}

fn recovery_non_kept_actions_never_verify_content(method: Option<&str>, reason: &str) {
    let discard = policy::RecoveryAction::Discard;
    expect_cache_true(!discard.requires_content_verification(method, reason));
    let refresh = policy::RecoveryAction::Refresh;
    expect_cache_true(!refresh.requires_content_verification(method, reason));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_content_verification_requires_a_kept_registered_hit() {
    proof {
        reveal_strlit("producer-manifest/v1"); reveal_strlit("Producer-manifest/v1");
        reveal_strlit("producer-manifest/v1\0"); reveal_strlit("");
        reveal_strlit("exact"); reveal_strlit("compatible"); reveal_strlit("Exact");
        reveal_strlit("exact\0"); reveal_strlit("compatible\n");
        reveal_strlit("状态/λ\0\n");
        assert("producer-manifest/v1"@.len() == 20);
        assert(""@.len() == 0);
        assert("Producer-manifest/v1"@.len() == 20);
        assert("producer-manifest/v1"@[0] != "Producer-manifest/v1"@[0]);
        assert("producer-manifest/v1\0"@.len() == 21);
        assert("exact"@.len() == 5); assert("compatible"@.len() == 10);
        assert("Exact"@.len() == 5); assert("exact"@[0] != "Exact"@[0]);
        assert("exact\0"@.len() == 6); assert("compatible\n"@.len() == 11);
        assert("状态/λ\0\n"@.len() == 6);
    }
    let keep = policy::RecoveryAction::Keep;
    expect_cache_true(keep.requires_content_verification(Some("producer-manifest/v1"), "exact"));
    expect_cache_true(keep.requires_content_verification(Some("producer-manifest/v1"), "compatible"));
    expect_cache_true(!keep.requires_content_verification(None, "exact"));
    expect_cache_true(!keep.requires_content_verification(Some(""), "compatible"));
    expect_cache_true(!keep.requires_content_verification(Some("Producer-manifest/v1"), "exact"));
    expect_cache_true(!keep.requires_content_verification(Some("producer-manifest/v1\0"), "compatible"));
    expect_cache_true(!keep.requires_content_verification(Some("producer-manifest/v1"), "Exact"));
    expect_cache_true(!keep.requires_content_verification(Some("producer-manifest/v1"), "exact\0"));
    expect_cache_true(!keep.requires_content_verification(Some("producer-manifest/v1"), "compatible\n"));
    expect_cache_true(!keep.requires_content_verification(Some("producer-manifest/v1"), "状态/λ\0\n"));
    recovery_non_kept_actions_never_verify_content(None, "");
    recovery_non_kept_actions_never_verify_content(Some("producer-manifest/v1"), "exact");
    recovery_non_kept_actions_never_verify_content(Some("producer-manifest/v1"), "compatible");
    recovery_non_kept_actions_never_verify_content(Some("状态/λ\0\n"), "状态/λ\0\n");
}

fn recovery_decision_errors_keep_the_complete_id(id: &str) {
    let malformed = policy::recovery_decision_error(
        &policy::RecoveryDecisionError::MalformedOutputs, id);
    expect_restore_text(malformed[0], "E_CACHE_RECOVERY: malformed restore outputs for ");
    expect_restore_text(malformed[1], id);
    let unknown = policy::recovery_decision_error(
        &policy::RecoveryDecisionError::UnknownOutcome, id);
    expect_restore_text(unknown[0],
        "E_CACHE_RECOVERY: missing, cancelled or unknown restore outcome for ");
    expect_restore_text(unknown[1], id);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_decision_errors_select_both_prefixes_and_preserve_text_boundaries() {
    recovery_decision_errors_keep_the_complete_id("");
    recovery_decision_errors_keep_the_complete_id("cache-id");
    recovery_decision_errors_keep_the_complete_id("Cache-ID");
    recovery_decision_errors_keep_the_complete_id("缓存/λ\0\n");
    recovery_decision_errors_keep_the_complete_id("\0cache-id\0");
}

fn recovery_preserves_cache_status(status: Option<&str>)
    requires policy::recovery_text(status) != Some("pending"@),
{
    match policy::complete_recovery_cache(status) {
        None => (),
        Some(_) => panic!("non-pending cache status changed"),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_completes_only_the_exact_pending_cache_status() {
    proof {
        reveal_strlit("pending"); reveal_strlit("Pending"); reveal_strlit("pending\0");
        reveal_strlit(""); reveal_strlit("discarded"); reveal_strlit("状态/λ");
        assert("pending"@.len() == 7); assert("pending\0"@.len() == 8);
        assert(""@.len() == 0); assert("discarded"@.len() == 9);
        assert("状态/λ"@.len() == 4);
        assert("pending"@[0] != "Pending"@[0]);
    }
    match policy::complete_recovery_cache(Some("pending")) {
        Some(status) => expect_restore_text(status, "discarded"),
        None => panic!("completed pending cache left pending"),
    }
    recovery_preserves_cache_status(None);
    recovery_preserves_cache_status(Some(""));
    recovery_preserves_cache_status(Some("discarded"));
    recovery_preserves_cache_status(Some("Pending"));
    recovery_preserves_cache_status(Some("pending\0"));
    recovery_preserves_cache_status(Some("状态/λ"));
}

fn recovery_failure_precedes_cache_effects(summary: &policy::RecoverySummary) {
    expect_restore_text(summary.status(true), "failed");
}

fn recovery_observed_artifact<'a>(status: &'a Option<&'a str>) -> (out: Option<&'a str>)
    ensures out == *status,
{ *status }

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_aggregate_handles_no_caches_and_failed_cache_without_artifacts() {
    proof {
        reveal_strlit("failed"); reveal_strlit("recovered");
        assert("failed"@.len() == 6); assert("recovered"@.len() == 9);
    }
    let caches: [policy::RecoveryCacheObservation<Option<&str>>; 0] = [];
    #[cfg(verus_keep_ghost)]
    let summary = policy::summarize_recovery(&caches,
        recovery_observed_artifact,
        Ghost(|status: Option<&str>| policy::recovery_text(status)));
    #[cfg(not(verus_keep_ghost))]
    let summary = policy::summarize_recovery(&caches, recovery_observed_artifact);
    expect_restore_text(summary.status(false), "not-required");
    recovery_failure_precedes_cache_effects(&summary);
    if summary.warning(Some("recovered")) { panic!("empty recovery warned"); }

    let artifacts: [Option<&str>; 0] = [];
    let caches = [policy::RecoveryCacheObservation {
        status: Some("discarded"), outcome: Some("failure"), artifacts: &artifacts,
    }];
    #[cfg(verus_keep_ghost)]
    let summary = policy::summarize_recovery(&caches,
        recovery_observed_artifact,
        Ghost(|status: Option<&str>| policy::recovery_text(status)));
    #[cfg(not(verus_keep_ghost))]
    let summary = policy::summarize_recovery(&caches, recovery_observed_artifact);
    proof {
        assert(policy::recovery_cache_changed(caches@[0]));
        assert(policy::recovery_cache_warns(caches@[0],
            |status: Option<&str>| policy::recovery_text(status)));
    }
    expect_restore_text(summary.status(false), "recovered");
    recovery_failure_precedes_cache_effects(&summary);
    if !summary.warning(Some("recovered")) { panic!("failed empty cache did not warn"); }
    if summary.warning(Some("failed")) { panic!("failed recovery warned"); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_aggregate_combines_first_cache_change_and_last_artifact_removal() {
    let ghost model = |status: Option<&str>| policy::recovery_text(status);
    let first = [None, Some("absent")];
    let middle: [Option<&str>; 0] = [];
    let last = [Some("absent"), None, Some("removed")];
    let caches = [
        policy::RecoveryCacheObservation {
            status: Some("source-times-refreshed"), outcome: None, artifacts: &first,
        },
        policy::RecoveryCacheObservation {
            status: None, outcome: Some("success"), artifacts: &middle,
        },
        policy::RecoveryCacheObservation {
            status: Some("pending"), outcome: None, artifacts: &last,
        },
    ];
    #[cfg(verus_keep_ghost)]
    let summary = policy::summarize_recovery(&caches,
        recovery_observed_artifact,
        Ghost(model));
    #[cfg(not(verus_keep_ghost))]
    let summary = policy::summarize_recovery(&caches, recovery_observed_artifact);
    proof {
        assert(policy::recovery_cache_changed(caches@[0]));
        assert(model(caches@[2].artifacts@[2]) == Some("removed"@));
        assert(policy::recovery_cache_warns(caches@[2], model));
    }
    expect_restore_text(summary.status(false), "recovered");
    recovery_failure_precedes_cache_effects(&summary);
    if !summary.warning(Some("recovered")) { panic!("late artifact removal was lost"); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_aggregate_combines_first_artifact_removal_and_last_cache_change() {
    let ghost model = |status: Option<&str>| policy::recovery_text(status);
    let first = [Some("removed"), Some("absent")];
    let empty: [Option<&str>; 0] = [];
    let caches = [
        policy::RecoveryCacheObservation {
            status: None, outcome: None, artifacts: &first,
        },
        policy::RecoveryCacheObservation {
            status: Some("unknown"), outcome: None, artifacts: &empty,
        },
        policy::RecoveryCacheObservation {
            status: Some("discarded"), outcome: Some("success"), artifacts: &empty,
        },
    ];
    #[cfg(verus_keep_ghost)]
    let summary = policy::summarize_recovery(&caches,
        recovery_observed_artifact,
        Ghost(model));
    #[cfg(not(verus_keep_ghost))]
    let summary = policy::summarize_recovery(&caches, recovery_observed_artifact);
    proof {
        assert(policy::recovery_cache_changed(caches@[2]));
        assert(model(caches@[0].artifacts@[0]) == Some("removed"@));
        assert(policy::recovery_cache_warns(caches@[0], model));
    }
    expect_restore_text(summary.status(false), "recovered");
    if !summary.warning(Some("recovered")) { panic!("early artifact removal was lost"); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_aggregate_keeps_unknown_case_nul_and_unicode_text_exact() {
    proof {
        reveal_strlit("discarded"); reveal_strlit("Discarded"); reveal_strlit("discarded\0");
        reveal_strlit("source-times-refreshed"); reveal_strlit(""); reveal_strlit("状态/λ");
        reveal_strlit("failure"); reveal_strlit("Failure"); reveal_strlit("failure\0");
        reveal_strlit("removed"); reveal_strlit("Removed"); reveal_strlit("removed\0");
        assert("discarded"@.len() == 9); assert("discarded\0"@.len() == 10);
        assert("Discarded"@.len() == 9); assert("discarded"@[0] != "Discarded"@[0]);
        assert("source-times-refreshed"@.len() == 22); assert(""@.len() == 0);
        assert("状态/λ"@.len() == 4); assert("failure"@.len() == 7);
        assert("Failure"@.len() == 7); assert("failure\0"@.len() == 8);
        assert("failure"@[0] != "Failure"@[0]);
        assert("removed"@.len() == 7); assert("Removed"@.len() == 7);
        assert("removed\0"@.len() == 8); assert("removed"@[0] != "Removed"@[0]);
    }
    let artifacts = [None, Some(""), Some("Removed"), Some("removed\0"), Some("状态/λ")];
    let empty: [Option<&str>; 0] = [];
    let caches = [
        policy::RecoveryCacheObservation {
            status: Some("Discarded"), outcome: Some("Failure"), artifacts: &artifacts,
        },
        policy::RecoveryCacheObservation {
            status: Some("discarded\0"), outcome: Some("failure\0"), artifacts: &empty,
        },
        policy::RecoveryCacheObservation {
            status: Some("状态/λ"), outcome: Some(""), artifacts: &empty,
        },
    ];
    #[cfg(verus_keep_ghost)]
    let summary = policy::summarize_recovery(&caches,
        recovery_observed_artifact,
        Ghost(|status: Option<&str>| policy::recovery_text(status)));
    #[cfg(not(verus_keep_ghost))]
    let summary = policy::summarize_recovery(&caches, recovery_observed_artifact);
    expect_restore_text(summary.status(false), "not-required");
    if summary.warning(Some("recovered")) { panic!("inexact recovery text counted as an effect"); }
}

fn recovery_changed_cache_recovers(status: &str)
    requires status@ == "discarded"@ || status@ == "source-times-refreshed"@,
{
    let summary = policy::RecoverySummary::new()
        .observe_cache(Some(status), None)
        .observe_cache(None, None)
        .observe_cache(Some("unknown"), None)
        .observe_cache(Some(status), None);
    expect_restore_text(summary.status(false), "recovered");
    recovery_failure_precedes_cache_effects(&summary);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_report_prioritizes_failure_and_recognizes_both_completed_effects() {
    recovery_failure_precedes_cache_effects(&policy::RecoverySummary::new());
    recovery_changed_cache_recovers("discarded");
    recovery_changed_cache_recovers("source-times-refreshed");
    let summary = policy::RecoverySummary::new()
        .observe_cache(Some("source-times-refreshed"), None)
        .observe_cache(Some("discarded"), None)
        .observe_cache(None, None);
    expect_restore_text(summary.status(false), "recovered");
    recovery_failure_precedes_cache_effects(&summary);
}

fn recovery_unchanged_cache_requires_no_recovery(status: &str)
    requires status@ != "discarded"@, status@ != "source-times-refreshed"@,
{
    let summary = policy::RecoverySummary::new()
        .observe_cache(None, None)
        .observe_cache(Some(status), None)
        .observe_cache(Some(status), None);
    expect_restore_text(summary.status(false), "not-required");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_report_preserves_empty_unknown_case_and_nul_status_boundaries() {
    proof {
        reveal_strlit("discarded"); reveal_strlit("Discarded"); reveal_strlit("discarded\0");
        reveal_strlit("source-times-refreshed"); reveal_strlit("source-times-refreshed\0");
        reveal_strlit(""); reveal_strlit("pending"); reveal_strlit("状态/λ");
        assert("discarded"@.len() == 9); assert("discarded\0"@.len() == 10);
        assert("source-times-refreshed"@.len() == 22);
        assert("source-times-refreshed\0"@.len() == 23);
        assert(""@.len() == 0); assert("pending"@.len() == 7);
        assert("状态/λ"@.len() == 4);
        assert("discarded"@[0] != "Discarded"@[0]);
        assert("Discarded"@.len() == 9);
    }
    expect_restore_text(policy::RecoverySummary::new().status(false), "not-required");
    recovery_unchanged_cache_requires_no_recovery("");
    recovery_unchanged_cache_requires_no_recovery("pending");
    recovery_unchanged_cache_requires_no_recovery("Discarded");
    recovery_unchanged_cache_requires_no_recovery("discarded\0");
    recovery_unchanged_cache_requires_no_recovery("source-times-refreshed\0");
    recovery_unchanged_cache_requires_no_recovery("状态/λ");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_warning_accepts_failed_restores_or_removed_artifacts_after_recovery() {
    let failed = policy::RecoverySummary::new()
        .observe_cache(Some("discarded"), None)
        .observe_cache(None, Some("failure"));
    if !failed.warning(Some("recovered")) {
        panic!("recovered failed restore did not warn");
    }
    let removed = policy::RecoverySummary::new()
        .observe_cache(Some("source-times-refreshed"), None)
        .observe_artifact(Some("removed"))
        .observe_artifact(None);
    if !removed.warning(Some("recovered")) {
        panic!("recovered removed artifact did not warn");
    }
    let combined = policy::RecoverySummary::new()
        .observe_cache(Some("discarded"), Some("failure"))
        .observe_cache(None, Some("failure"))
        .observe_artifact(Some("removed"));
    if !combined.warning(Some("recovered")) {
        panic!("combined recovery effects did not warn");
    }
    if policy::RecoverySummary::new().warning(Some("recovered")) {
        panic!("recovery without a failed restore or removal warned");
    }
}

fn recovery_nonterminal_status_never_warns(status: Option<&str>)
    requires policy::recovery_text(status) != Some("recovered"@),
{
    let summary = policy::RecoverySummary::new()
        .observe_cache(Some("discarded"), Some("failure"))
        .observe_artifact(Some("removed"));
    if summary.warning(status) {
        panic!("unrecovered report warned despite failed restore and removal");
    }
}

fn recovery_other_effects_never_warn(outcome: Option<&str>, artifact: Option<&str>)
    requires policy::recovery_text(outcome) != Some("failure"@),
        policy::recovery_text(artifact) != Some("removed"@),
{
    let summary = policy::RecoverySummary::new()
        .observe_cache(None, None)
        .observe_cache(Some("source-times-refreshed"), outcome)
        .observe_artifact(artifact)
        .observe_artifact(None);
    if summary.warning(Some("recovered")) {
        panic!("unknown restore outcome or artifact status counted as recovery effect");
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_warning_preserves_report_outcome_and_artifact_text_boundaries() {
    proof {
        reveal_strlit("recovered"); reveal_strlit("Recovered"); reveal_strlit("recovered\0");
        reveal_strlit("failure"); reveal_strlit("Failure"); reveal_strlit("failure\0");
        reveal_strlit("removed"); reveal_strlit("Removed"); reveal_strlit("removed\0");
        reveal_strlit(""); reveal_strlit("状态/λ");
        assert("recovered"@.len() == 9); assert("recovered\0"@.len() == 10);
        assert("failure"@.len() == 7); assert("failure\0"@.len() == 8);
        assert("removed"@.len() == 7); assert("removed\0"@.len() == 8);
        assert(""@.len() == 0); assert("状态/λ"@.len() == 4);
        assert("recovered"@[0] != "Recovered"@[0]);
        assert("failure"@[0] != "Failure"@[0]);
        assert("removed"@[0] != "Removed"@[0]);
    }
    recovery_nonterminal_status_never_warns(None);
    recovery_nonterminal_status_never_warns(Some(""));
    recovery_nonterminal_status_never_warns(Some("Recovered"));
    recovery_nonterminal_status_never_warns(Some("recovered\0"));
    recovery_other_effects_never_warn(None, None);
    recovery_other_effects_never_warn(Some(""), Some(""));
    recovery_other_effects_never_warn(Some("Failure"), Some("Removed"));
    recovery_other_effects_never_warn(Some("failure\0"), Some("removed\0"));
    recovery_other_effects_never_warn(Some("状态/λ"), Some("状态/λ"));
}

fn replay_observation<'a>(path: &'a str, plan_hash: &'a str, steps_hash: &'a str,
    status: Option<&'a str>) -> (out: policy::RecoveryReplay<'a>)
    ensures out.schema == Some("chrono-cache-recovery/v1"), out.plan_fields == Some(2usize),
        out.plan_path == Some(path), out.plan_sha256 == Some(plan_hash),
        out.steps_sha256 == Some(steps_hash), out.status == status,
{
    policy::RecoveryReplay {
        schema: Some("chrono-cache-recovery/v1"), plan_fields: Some(2),
        plan_path: Some(path), plan_sha256: Some(plan_hash),
        steps_sha256: Some(steps_hash), status,
    }
}

fn replay_accepts(path: &str, plan_hash: &str, steps_hash: &str, original: &str,
    status: &str)
    requires status@ == "recovered"@ || status@ == "not-required"@,
{
    let report = replay_observation(path, plan_hash, steps_hash, Some(status));
    match policy::admit_recovery_replay(&report, path, plan_hash, steps_hash, original) {
        Ok(()) => (),
        Err(_) => panic!("matching completed recovery rejected"),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn replay_accepts_both_terminal_states_and_complete_binding_values() {
    replay_accepts("计划/λ\0\n", "摘要甲\0\n", "摘要乙/λ", "原件\0\n", "recovered");
    replay_accepts("", "", "", "", "not-required");
}

fn replay_wrong_inputs(report: &policy::RecoveryReplay, path: &str,
    plan_hash: &str, steps_hash: &str)
    requires !policy::recovery_replay_bound(report, path, plan_hash, steps_hash),
{
    match policy::admit_recovery_replay(report, path, plan_hash, steps_hash, "原件\0\n") {
        Ok(()) => panic!("different recovery inputs accepted"),
        Err(error) => {
            expect_restore_text(error[0],
                "E_CACHE_RECOVERY: previous recovery belongs to different inputs");
            expect_restore_text(error[1], "");
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn replay_rejects_each_missing_or_changed_binding_and_extra_plan_fields_first() {
    proof {
        reveal_strlit("chrono-cache-recovery/v1");
        reveal_strlit("CHRONO-cache-recovery/v1");
        reveal_strlit("plan"); reveal_strlit("plan\0");
        reveal_strlit("hash"); reveal_strlit("Hash");
        reveal_strlit("steps"); reveal_strlit("");
        assert("plan"@.len() == 4); assert("plan\0"@.len() == 5);
        assert("steps"@.len() == 5); assert(""@.len() == 0);
        assert("hash"@[0] != "Hash"@[0]);
        assert("chrono-cache-recovery/v1"@[0] != "CHRONO-cache-recovery/v1"@[0]);
    }
    let mut report = replay_observation("plan", "hash", "steps", Some("failed"));
    report.schema = None;
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.schema = Some("CHRONO-cache-recovery/v1");
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.schema = Some("chrono-cache-recovery/v1");
    report.plan_fields = None;
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_fields = Some(0);
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_fields = Some(1);
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_fields = Some(3);
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_fields = Some(2);
    report.plan_path = None;
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_path = Some("plan\0");
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_path = Some("plan");
    report.plan_sha256 = None;
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_sha256 = Some("Hash");
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.plan_sha256 = Some("hash");
    report.steps_sha256 = None;
    replay_wrong_inputs(&report, "plan", "hash", "steps");
    report.steps_sha256 = Some("");
    replay_wrong_inputs(&report, "plan", "hash", "steps");
}

fn replay_failed(status: Option<&str>, original: &str)
    requires policy::recovery_text(status) != Some("recovered"@),
        policy::recovery_text(status) != Some("not-required"@),
{
    let report = replay_observation("plan", "hash", "steps", status);
    match policy::admit_recovery_replay(&report, "plan", "hash", "steps", original) {
        Ok(()) => panic!("failed or unknown previous recovery accepted"),
        Err(error) => {
            expect_restore_text(error[0], "E_CACHE_RECOVERY: previous attempt failed; original ");
            expect_restore_text(error[1], original);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn replay_rejects_failed_missing_unknown_case_and_nul_statuses_with_original_path() {
    proof {
        reveal_strlit("recovered"); reveal_strlit("not-required");
        reveal_strlit("failed"); reveal_strlit("");
        reveal_strlit("Recovered"); reveal_strlit("recovered\0");
        assert("recovered"@.len() == 9); assert("not-required"@.len() == 12);
        assert("failed"@.len() == 6); assert(""@.len() == 0);
        assert("recovered\0"@.len() == 10);
        assert("recovered"@[0] != "Recovered"@[0]);
    }
    replay_failed(None, "原件/λ\0\n");
    replay_failed(Some("failed"), "原件/λ\0\n");
    replay_failed(Some(""), "");
    replay_failed(Some("Recovered"), "原件/λ\0\n");
    replay_failed(Some("recovered\0"), "原件/λ\0\n");
}

fn recovery_value(actual: Option<&str>, expected: &str)
    requires policy::recovery_text(actual) == Some(expected@),
{
    match actual {
        Some(text) => expect_restore_text(text, expected),
        None => panic!("missing recovery option"),
    }
}

fn recovery_missing(options: &policy::RecoveryOptions, key: &policy::RecoveryOption,
    expected: &str)
    requires options.value(key.slot()).is_none(), expected@ == key.missing(),
{
    match options.required(key) {
        Ok(_) => panic!("missing recovery option accepted"),
        Err(error) => expect_restore_text(error, expected),
    }
}

fn recovery_values(root: &str, config: &str, plan: &str, environment: &str) {
    let args = ["--plan".to_owned(), plan.to_owned(),
        "--host-root".to_owned(), root.to_owned(),
        "--steps-env".to_owned(), environment.to_owned(),
        "--config".to_owned(), config.to_owned()];
    proof {
        reveal_strlit("--host-root"); reveal_strlit("--config");
        reveal_strlit("--plan"); reveal_strlit("--steps-env");
        assert("--plan"@.len() == 6);
        assert("--config"@.len() == 8);
        assert("--host-root"@.len() == 11);
        assert("--steps-env"@.len() == 11);
        assert("--host-root"@[2] != "--steps-env"@[2]);
        assert(policy::recovery_pair_slot(args@, 0) == 2);
        assert(policy::recovery_pair_slot(args@, 1) == 0);
        assert(policy::recovery_pair_slot(args@, 2) == 3);
        assert(policy::recovery_pair_slot(args@, 3) == 1);
        assert forall|i: int| 0 <= i < 4 implies
            policy::recovery_pair_slot(args@, i) < 4 by { }
        assert forall|i: int, j: int| 0 <= i < j < 4 implies
            policy::recovery_pair_slot(args@, i) != policy::recovery_pair_slot(args@, j) by { }
        assert(policy::recovery_prefix_valid(args@, 4));
        assert(policy::recovery_args_valid(args@));
    }
    let options = match policy::parse_recovery_options(&args) {
        Ok(options) => options,
        Err(_) => panic!("complete recovery options rejected"),
    };
    proof {
        assert(policy::recovery_options_bound(args@, 4, &options));
        assert(options.value(0) == Some(root@));
        assert(options.value(1) == Some(config@));
        assert(options.value(2) == Some(plan@));
        assert(options.value(3) == Some(environment@));
    }
    recovery_value(options.get(&policy::RecoveryOption::HostRoot), root);
    recovery_value(options.get(&policy::RecoveryOption::Config), config);
    recovery_value(options.get(&policy::RecoveryOption::Plan), plan);
    recovery_value(options.get(&policy::RecoveryOption::StepsEnvironment), environment);
    match options.required(&policy::RecoveryOption::Plan) {
        Ok(actual) => expect_restore_text(actual, plan),
        Err(_) => panic!("present recovery option rejected"),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_options_preserve_reordered_complete_values() {
    recovery_values("根/λ\0\n", ".chrono-harness/配置\0\n",
        ".chrono-harness/state/计划\0\n", "环境\0\n");
    recovery_values("", "", "", "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_empty_options_keep_all_four_missing_errors() {
    let options = match policy::parse_recovery_options(&[]) {
        Ok(options) => options,
        Err(_) => panic!("empty recovery options rejected before required lookup"),
    };
    recovery_missing(&options, &policy::RecoveryOption::HostRoot,
        "E_CACHE_RECOVERY: missing --host-root");
    recovery_missing(&options, &policy::RecoveryOption::Config,
        "E_CACHE_RECOVERY: missing --config");
    recovery_missing(&options, &policy::RecoveryOption::Plan,
        "E_CACHE_RECOVERY: missing --plan");
    recovery_missing(&options, &policy::RecoveryOption::StepsEnvironment,
        "E_CACHE_RECOVERY: missing --steps-env");
}

fn recovery_parse_error(args: &[String])
    requires !policy::recovery_args_valid(args@),
{
    match policy::parse_recovery_options(args) {
        Ok(_) => panic!("invalid recovery options accepted"),
        Err(error) => expect_restore_text(error,
            "E_CACHE_RECOVERY: invalid or duplicate recovery option"),
    }
}

fn recovery_duplicate(key: &str)
    requires policy::recovery_arg_slot(key@) < 4,
{
    let args = [key.to_owned(), "first\0\n".to_owned(),
        key.to_owned(), "second/λ".to_owned()];
    proof {
        assert(policy::recovery_pair_slot(args@, 0) == policy::recovery_arg_slot(key@));
        assert(policy::recovery_pair_slot(args@, 1) == policy::recovery_arg_slot(key@));
        assert(!policy::recovery_args_valid(args@)) by {
            if policy::recovery_args_valid(args@) {
                assert(policy::recovery_prefix_valid(args@, 2));
                assert(policy::recovery_pair_slot(args@, 0)
                    != policy::recovery_pair_slot(args@, 1));
            }
        }
    }
    recovery_parse_error(&args);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_rejects_each_duplicate_option() {
    proof {
        reveal_strlit("--host-root"); reveal_strlit("--config");
        reveal_strlit("--plan"); reveal_strlit("--steps-env");
    }
    recovery_duplicate("--host-root");
    recovery_duplicate("--config");
    recovery_duplicate("--plan");
    recovery_duplicate("--steps-env");
}

fn recovery_unknown(key: &str)
    requires policy::recovery_arg_slot(key@) == 4,
{
    let args = [key.to_owned(), "原值\0\n".to_owned()];
    proof {
        assert(policy::recovery_pair_slot(args@, 0) == 4);
        assert(!policy::recovery_args_valid(args@)) by {
            if policy::recovery_args_valid(args@) {
                assert(policy::recovery_prefix_valid(args@, 1));
                assert(policy::recovery_pair_slot(args@, 0) < 4);
            }
        }
    }
    recovery_parse_error(&args);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_rejects_unknown_case_and_nul_keys_and_odd_input() {
    proof {
        reveal_strlit("--host-root"); reveal_strlit("--config");
        reveal_strlit("--plan"); reveal_strlit("--steps-env");
        reveal_strlit("--PLAN"); reveal_strlit("--plan\0");
        reveal_strlit("");
        assert(""@.len() != "--host-root"@.len());
        assert(""@.len() != "--config"@.len());
        assert(""@.len() != "--plan"@.len());
        assert(""@.len() != "--steps-env"@.len());
        assert("--PLAN"@[2] != "--plan"@[2]);
    }
    recovery_unknown("");
    recovery_unknown("--PLAN");
    recovery_unknown("--plan\0");
    let args = ["--host-root".to_owned()];
    recovery_parse_error(&args);
    let args = ["--host-root".to_owned(), "根".to_owned(), "--config".to_owned()];
    recovery_parse_error(&args);
}

fn recovery_paths(config: &str, plan: &str, accepted: bool)
    requires accepted == (policy::restore_prefix_matches(config, Some(".chrono-harness/"))
        && policy::restore_prefix_matches(plan, Some(".chrono-harness/state/"))),
{
    match policy::admit_recovery_paths(config, plan) {
        Ok(()) => expect_cache_true(accepted),
        Err(error) => {
            expect_cache_true(!accepted);
            expect_restore_text(error, "E_CACHE_RECOVERY: expected host config and retained state plan");
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_paths_require_both_exact_prefixes() {
    proof {
        reveal_strlit(".chrono-harness/"); reveal_strlit(".chrono-harness/state/");
        reveal_strlit(".chrono-harness/配置\0\n");
        reveal_strlit(".chrono-harness/state/计划\0\n");
        reveal_strlit(".chrono-harness-other/config");
        reveal_strlit(".chrono-harness/states/plan");
        reveal_strlit(".chrono-harness"); reveal_strlit("");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(".chrono-harness/")
            && vstd::string::is_ascii(".chrono-harness/state/")
            && vstd::string::is_ascii(".chrono-harness-other/config")
            && vstd::string::is_ascii(".chrono-harness/states/plan")
            && vstd::string::is_ascii(".chrono-harness")
            && vstd::string::is_ascii(""));
        reveal_strlit("配置\0\n"); reveal_strlit("计划\0\n");
        assert(".chrono-harness/配置\0\n"@ =~= ".chrono-harness/"@ + "配置\0\n"@);
        assert(".chrono-harness/state/计划\0\n"@ =~= ".chrono-harness/state/"@ + "计划\0\n"@);
        vstd::utf8::encode_utf8_concat(".chrono-harness/"@, "配置\0\n"@);
        vstd::utf8::encode_utf8_concat(".chrono-harness/state/"@, "计划\0\n"@);
        assert(forall|i: int| 0 <= i < ".chrono-harness/".spec_bytes().len()
            ==> ".chrono-harness/配置\0\n".spec_bytes()[i] == ".chrono-harness/".spec_bytes()[i]);
        assert(forall|i: int| 0 <= i < ".chrono-harness/state/".spec_bytes().len()
            ==> ".chrono-harness/state/计划\0\n".spec_bytes()[i] == ".chrono-harness/state/".spec_bytes()[i]);
        assert(".chrono-harness-other/config".spec_bytes()[15]
            != ".chrono-harness/".spec_bytes()[15]);
        assert(".chrono-harness/states/plan".spec_bytes()[21]
            != ".chrono-harness/state/".spec_bytes()[21]);
    }
    recovery_paths(".chrono-harness/配置\0\n", ".chrono-harness/state/计划\0\n", true);
    recovery_paths(".chrono-harness/", ".chrono-harness/state/", true);
    recovery_paths(".chrono-harness-other/config", ".chrono-harness/state/", false);
    recovery_paths(".chrono-harness/", ".chrono-harness/states/plan", false);
    recovery_paths(".chrono-harness", ".chrono-harness/state/", false);
    recovery_paths("", "", false);
}

fn artifact_trace(mut state: Vec<u8>, event: u8) -> (out: Vec<u8>)
    ensures out@ == state@.push(event),
{
    state.push(event);
    state
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn artifact_error_renderer_receives_every_original_field() {
    let prefix = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[0]@,
        { parts[0].to_owned() };
    let path = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[1]@,
        { parts[1].to_owned() };
    let separator = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[2]@,
        { parts[2].to_owned() };
    let detail = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[3]@,
        { parts[3].to_owned() };
    expect_restore_text(content::content_error("缓存/λ\0\n", "原错\0\n", &prefix).as_str(), "E_CACHE_CONTENT: ");
    expect_restore_text(content::content_error("缓存/λ\0\n", "原错\0\n", &path).as_str(), "缓存/λ\0\n");
    expect_restore_text(content::content_error("缓存/λ\0\n", "原错\0\n", &separator).as_str(), ": ");
    expect_restore_text(content::content_error("缓存/λ\0\n", "原错\0\n", &detail).as_str(), "原错\0\n");
}

fn artifact_observation_case(raw: Result<bool, (u32, &str)>, expected: Result<bool, &str>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(),
        match raw {
            Ok(true) => expected == Ok::<bool, &str>(true),
            Ok(false) => expected == Err::<bool, &str>("cache artifact must be a physical directory"),
            Err((tag, detail)) => if tag == 404 { expected == Ok::<bool, &str>(false) }
                else { expected == Err::<bool, &str>(detail) },
        },
{
    let resolve = |state: Vec<u8>, _path: &str| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == state@.push(1), out.1 == Ok::<(), String>(()),
        { (artifact_trace(state, 1), Ok(())) };
    let observe = |state: Vec<u8>, _target: &()| -> (out: (Vec<u8>, Result<bool, (u32, &str)>))
        ensures out.0@ == state@.push(2), out.1 == raw,
        { (artifact_trace(state, 2), raw) };
    let error_text = |text: &str| -> (out: String) ensures out@ == text@,
        { text.to_owned() };
    let render = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[3]@,
        { parts[3].to_owned() };
    let io = content::ArtifactIo { resolve, observe, error_text, render };
    let rows = [("缓存\0\n", Some("路径/λ\0\n"))];
    let initial = Vec::<u8>::new();
    let ghost initial_state = initial;
    let out = content::preflight(initial, &rows, 404, &io);
    let _ = (out, expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn artifact_raw_tags_keep_directories_absence_wrong_type_and_original_errors_distinct()
    requires vstd::laws_cmp::obeys_cmp::<&str>(),
{
    artifact_observation_case(Ok(true), Ok(true));
    artifact_observation_case(Ok(false), Err("cache artifact must be a physical directory"));
    artifact_observation_case(Err((404, "ignored missing detail")), Ok(false));
    artifact_observation_case(Err((0, "")), Err(""));
    artifact_observation_case(Err((u32::MAX, "原错\0\n")), Err("原错\0\n"));
}

fn artifact_early_error_case(no_artifacts: bool, no_path: bool)
    requires vstd::laws_cmp::obeys_cmp::<&str>(),
{
    let resolve = |state: Vec<u8>, _path: &str| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == state@.push(1), match out.1 {
            Err(error) => error@ == "原路径错误\0\n"@, _ => false },
        { (artifact_trace(state, 1), Err("原路径错误\0\n".to_owned())) };
    let observe = |state: Vec<u8>, _target: &()| -> (out: (Vec<u8>, Result<bool, (u32, &str)>))
        ensures out.0@ == state@.push(2), out.1 == Ok::<bool, (u32, &str)>(true),
        { (artifact_trace(state, 2), Ok(true)) };
    let error_text = |text: &str| -> (out: String) ensures out@ == text@,
        { text.to_owned() };
    let render = |parts: [&str; 4]| -> (out: String) ensures out@ == parts[3]@,
        { parts[3].to_owned() };
    let io = content::ArtifactIo { resolve, observe, error_text, render };
    let rows = [("a", if no_path { None } else { Some("root") })];
    let unavailable = |state: Vec<u8>, _absent: content::MissingArtifacts| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == state@.push(3), out.1 == Ok::<(), String>(()),
        { (artifact_trace(state, 3), Ok(())) };
    let available = |state: Vec<u8>| -> (out: (Vec<u8>, Result<(), String>))
        ensures out.0@ == state@.push(4), out.1 == Ok::<(), String>(()),
        { (artifact_trace(state, 4), Ok(())) };
    let initial = Vec::<u8>::new();
    let ghost initial_state = initial;
    let out = content::with_artifacts(initial, if no_artifacts { None } else { Some(&rows) },
        404, &io, unavailable, available);
    let _ = (out, no_artifacts, no_path);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn artifact_input_and_path_failures_do_not_observe_or_publish()
    requires vstd::laws_cmp::obeys_cmp::<&str>(),
{
    artifact_early_error_case(true, false);
    artifact_early_error_case(true, true);
    artifact_early_error_case(false, true);
    artifact_early_error_case(false, false);
}

fn expect_restore_text(actual: &str, expected: &str)
    requires actual@ == expected@,
{
    expect_cache_true(actual.to_owned() == expected.to_owned());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn restore_outcome_precedes_any_key_or_prefix() {
    proof {
        reveal_strlit("success"); reveal_strlit("failure"); reveal_strlit("cancelled");
        reveal_strlit("skipped"); reveal_strlit("Success"); reveal_strlit("success\n");
        reveal_strlit("");
        assert("success"@[0] != "failure"@[0]);
        assert("success"@.len() != "cancelled"@.len());
        assert("success"@[1] != "skipped"@[1]);
        assert("failure"@.len() != "cancelled"@.len());
        assert("failure"@[0] != "skipped"@[0]);
        assert("cancelled"@.len() != "skipped"@.len());
        assert("Success"@[0] != "success"@[0]);
        assert("Success"@[0] != "failure"@[0]);
        assert("Success"@.len() != "cancelled"@.len());
        assert("Success"@[0] != "skipped"@[0]);
        assert("success\n"@.len() != "success"@.len());
        assert("success\n"@.len() != "failure"@.len());
        assert("success\n"@.len() != "cancelled"@.len());
        assert("success\n"@.len() != "skipped"@.len());
    }
    let prefixes = [Some("key")];
    expect_restore_text(policy::restore_status(Some("failure"), Some("key"), Some("key"), &prefixes), "error");
    expect_restore_text(policy::restore_status(Some("cancelled"), Some("key"), Some("key"), &prefixes), "error");
    expect_restore_text(policy::restore_status(Some("skipped"), Some("key"), Some("key"), &prefixes), "not-attempted");
    expect_restore_text(policy::restore_status(None, Some("key"), Some("key"), &prefixes), "unavailable");
    expect_restore_text(policy::restore_status(Some("Success"), Some("key"), Some("key"), &prefixes), "unavailable");
    expect_restore_text(policy::restore_status(Some("success\n"), Some("key"), Some("key"), &prefixes), "unavailable");
    expect_restore_text(policy::restore_status(Some(""), Some("key"), Some("key"), &prefixes), "unavailable");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn successful_restore_needs_a_nonempty_observed_key_and_exact_match_wins() {
    proof {
        reveal_strlit(""); reveal_strlit("key");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("key") && vstd::string::is_ascii(""));
        assert("key".spec_bytes().len() == 3);
        assert("".spec_bytes().len() == 0);
    }
    expect_restore_text(policy::restore_status(Some("success"), Some("key"), None, &[]), "miss-or-unavailable");
    expect_restore_text(policy::restore_status(Some("success"), Some(""), Some(""), &[Some("")]), "miss-or-unavailable");
    expect_restore_text(policy::restore_status(Some("success"), Some("key"), Some("key"), &[]), "exact");
    expect_restore_text(policy::restore_status(Some("success"), Some("key"), Some("key"), &[Some("key")]), "exact");
    expect_restore_text(policy::restore_status(Some("success"), None, Some("key"), &[]), "incompatible");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn every_prefix_is_examined_but_missing_empty_case_and_longer_prefixes_do_not_match() {
    proof {
        reveal_strlit(""); reveal_strlit("cache/revision"); reveal_strlit("other/");
        reveal_strlit("cache/"); reveal_strlit("Cache/");
        reveal_strlit("cache/revision-extra"); reveal_strlit("cache/\0");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("cache/revision")
            && vstd::string::is_ascii("other/") && vstd::string::is_ascii("cache/")
            && vstd::string::is_ascii("Cache/") && vstd::string::is_ascii("cache/revision-extra")
            && vstd::string::is_ascii("cache/\0"));
        assert("cache/revision".spec_bytes()[0] != "Cache/".spec_bytes()[0]);
        assert("cache/revision".spec_bytes()[6] != "cache/\0".spec_bytes()[6]);
        assert("cache/revision".spec_bytes()[0] != "other/".spec_bytes()[0]);
        assert("cache/revision-extra".spec_bytes().len() > "cache/revision".spec_bytes().len());
        assert(forall|i: int| 0 <= i < "cache/".spec_bytes().len()
            ==> "cache/revision".spec_bytes()[i] == "cache/".spec_bytes()[i]);
    }
    let key = Some("cache/revision");
    let prefixes = [None, Some(""), Some("other/"), Some("cache/")];
    proof { assert(policy::restore_prefix_matches("cache/revision", prefixes@[3])); }
    expect_restore_text(policy::restore_status(Some("success"), None, key, &prefixes), "compatible");
    expect_restore_text(policy::restore_status(Some("success"), None, key, &[None, Some("")]), "incompatible");
    expect_restore_text(policy::restore_status(Some("success"), None, key, &[Some("Cache/")]), "incompatible");
    expect_restore_text(policy::restore_status(Some("success"), None, key, &[Some("cache/revision-extra")]), "incompatible");
    expect_restore_text(policy::restore_status(Some("success"), None, key, &[Some("cache/\0")]), "incompatible");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn restore_identity_and_full_prefix_keep_unicode_nul_and_newline() {
    let key = "缓存/λ\0\n";
    proof {
        reveal_strlit("缓存/λ\0\n");
        vstd::utf8::encode_utf8_valid_utf8(key@);
        vstd::utf8::encode_utf8_decode_utf8(key@);
        assert(key.spec_bytes().len() > 0) by {
            if key.spec_bytes().len() == 0 {
                assert(key.spec_bytes() == Seq::<u8>::empty());
                reveal(vstd::utf8::decode_utf8);
            }
        }
        assert(forall|i: int| 0 <= i < key.spec_bytes().len()
            ==> key.spec_bytes()[i] == key.spec_bytes()[i]);
    }
    expect_restore_text(policy::restore_status(Some("success"), Some(key), Some(key), &[]), "exact");
    expect_restore_text(policy::restore_status(Some("success"), None, Some(key), &[Some(key)]), "compatible");
}



#[cfg_attr(not(verus_keep_ghost), test)]
fn only_adopted_compatible_restores_refresh_inputs() {
    proof {
        reveal_strlit("compatible"); reveal_strlit("exact");
        reveal_strlit("error"); reveal_strlit("miss-or-unavailable");
        reveal_strlit("compatible\n"); reveal_strlit("");
        assert("compatible"@.len() != "exact"@.len());
        assert("compatible"@.len() != "error"@.len());
        assert("compatible"@.len() != "miss-or-unavailable"@.len());
        assert("compatible"@.len() != "compatible\n"@.len());
        assert("compatible"@.len() != ""@.len());
    }
    expect_cache_true(policy::refresh_sources(true, "compatible"));
    expect_cache_true(!policy::refresh_sources(false, "compatible"));
    expect_cache_true(!policy::refresh_sources(true, "exact"));
    expect_cache_true(!policy::refresh_sources(true, "error"));
    expect_cache_true(!policy::refresh_sources(true, "miss-or-unavailable"));
    expect_cache_true(!policy::refresh_sources(true, "compatible\n"));
    expect_cache_true(!policy::refresh_sources(true, ""));
}

fn recovery_action_tag(
    outcome: Option<&str>, reason: &str, unconfirmed: bool,
    outputs_is_null_or_object: bool, matched_key_is_null_or_string: bool,
    content_method: Option<&str>, content_status: Option<&str>, refresh_enabled: bool,
    expected: u8,
)
    requires match policy::recovery_action_spec(
        outcome, reason, unconfirmed, outputs_is_null_or_object,
        matched_key_is_null_or_string, content_method, content_status, refresh_enabled,
    ) {
        Ok(policy::RecoveryAction::Keep) => expected == 0,
        Ok(policy::RecoveryAction::Discard) => expected == 1,
        Ok(policy::RecoveryAction::Refresh) => expected == 2,
        Err(policy::RecoveryDecisionError::UnknownOutcome) => expected == 3,
        Err(policy::RecoveryDecisionError::MalformedOutputs) => expected == 4,
    },
{
    let actual = policy::recovery_action(
        outcome, reason, unconfirmed, outputs_is_null_or_object,
        matched_key_is_null_or_string, content_method, content_status, refresh_enabled,
    );
    let actual_tag = match actual {
        Ok(policy::RecoveryAction::Keep) => 0,
        Ok(policy::RecoveryAction::Discard) => 1,
        Ok(policy::RecoveryAction::Refresh) => 2,
        Err(policy::RecoveryDecisionError::UnknownOutcome) => 3,
        Err(policy::RecoveryDecisionError::MalformedOutputs) => 4,
    };
    assert(actual_tag == expected);
    expect_cache_true(actual_tag == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_decision_covers_outcomes_content_and_refresh_boundaries() {
    proof {
        reveal_strlit("failure"); reveal_strlit("success"); reveal_strlit("skipped");
        reveal_strlit("miss-or-unavailable"); reveal_strlit("incompatible");
        reveal_strlit("exact"); reveal_strlit("compatible");
        reveal_strlit("producer-manifest/v1"); reveal_strlit("matched");
        reveal_strlit("unusable"); reveal_strlit("unknown"); reveal_strlit("");
        assert("failure"@[0] != "success"@[0]);
        assert("success"@[1] != "skipped"@[1]);
        assert("exact"@.len() != "compatible"@.len());
        assert("matched"@[0] != "unusable"@[0]);
        assert("producer-manifest/v1"@.len() != "matched"@.len());
        assert("unknown"@[0] != "success"@[0]);
    }
    // A failed provider always discards, regardless of optional content metadata.
    recovery_action_tag(
        Some("failure"), "error", false, true, true,
        Some("producer-manifest/v1"), Some("matched"), true, 1,
    );
    // An opted-in unconfirmed restore rejects malformed output shape first.
    recovery_action_tag(
        Some("success"), "exact", true, false, true,
        None, None, false, 4,
    );
    // Misses and incompatible keys discard before content verification.
    recovery_action_tag(
        Some("success"), "miss-or-unavailable", true, true, true,
        None, None, false, 1,
    );
    recovery_action_tag(
        Some("success"), "incompatible", true, true, true,
        None, None, false, 1,
    );
    // Exact content verification keeps a matched producer manifest and discards an unusable one.
    recovery_action_tag(
        Some("success"), "exact", false, true, true,
        Some("producer-manifest/v1"), Some("matched"), false, 0,
    );
    recovery_action_tag(
        Some("success"), "exact", false, true, true,
        Some("producer-manifest/v1"), Some("unusable"), false, 1,
    );
    // Compatible restores refresh only when the policy enables source refresh.
    recovery_action_tag(
        Some("success"), "compatible", false, true, true,
        None, None, false, 0,
    );
    recovery_action_tag(
        Some("success"), "compatible", false, true, true,
        None, None, true, 2,
    );
    // Skipped is retained; missing and unknown outcomes are rejected.
    recovery_action_tag(
        Some("skipped"), "not-attempted", false, true, true,
        None, None, false, 0,
    );
    recovery_action_tag(
        None, "unavailable", false, true, true,
        None, None, false, 3,
    );
    recovery_action_tag(
        Some("unknown"), "unavailable", false, true, true,
        None, None, false, 3,
    );
}

// 同一预期也在普通 Cargo 中实际执行。
fn expect_cache_true(actual: bool)
    requires actual,
{
    if !actual {
        panic!();
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn host_relative_paths_preserve_normalized_components_and_reject_parents() {
    broadcast use vstd::array::group_array_axioms;
    let ordinary = [97u8, 47, 47, 46, 47, 206, 187, 47];
    let hidden = [46u8, 46, 120];
    let ending_parent = [97u8, 47, 46, 46];
    let inner_parent = [97u8, 47, 46, 46, 47, 98];
    let parent = [46u8, 46];
    let absolute = [47u8];
    let dot = [46u8];
    let dot_leading = [46u8, 47, 97];
    let backslash = [97u8, 92];
    let nul = [97u8, 0];
    let cr = [97u8, 13];
    let lf = [97u8, 10];
    let empty: [u8; 0] = [];
    proof {
        assert forall|i:int| 0 <= i < ordinary@.len() implies !policy::invalid_relative_byte(ordinary@, i) by {}
        assert forall|i:int| 0 <= i < hidden@.len() implies !policy::invalid_relative_byte(hidden@, i) by {}
        assert(policy::invalid_relative_byte(ending_parent@, 2));
        assert(policy::invalid_relative_byte(inner_parent@, 2));
        assert(policy::invalid_relative_byte(parent@, 0));
        assert(policy::invalid_relative_byte(backslash@, 1));
        assert(policy::invalid_relative_byte(nul@, 1));
        assert(policy::invalid_relative_byte(cr@, 1));
        assert(policy::invalid_relative_byte(lf@, 1));
    }
    expect_cache_true(policy::accepts_relative(&ordinary));
    expect_cache_true(policy::accepts_relative(&hidden));
    expect_cache_true(!policy::accepts_relative(&ending_parent));
    expect_cache_true(!policy::accepts_relative(&inner_parent));
    expect_cache_true(!policy::accepts_relative(&parent));
    expect_cache_true(!policy::accepts_relative(&absolute));
    expect_cache_true(!policy::accepts_relative(&dot));
    expect_cache_true(!policy::accepts_relative(&dot_leading));
    expect_cache_true(!policy::accepts_relative(&backslash));
    expect_cache_true(!policy::accepts_relative(&nul));
    expect_cache_true(!policy::accepts_relative(&cr));
    expect_cache_true(!policy::accepts_relative(&lf));
    expect_cache_true(!policy::accepts_relative(&empty));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_checks_the_parent_or_final_component_and_preserves_observation_errors() {
    use policy::ComponentError;
    let file = (false, false, true);
    let dir = (false, true, false);
    let link = (true, false, false);
    expect_cache_true(matches!(policy::admit_component::<u8>(Ok(link), 1, false, false), Err(ComponentError::Link)));
    expect_cache_true(matches!(policy::admit_component::<u8>(Ok(link), 1, true, true), Err(ComponentError::Link)));
    expect_cache_true(matches!(policy::admit_component::<u8>(Ok(file), 1, true, true), Err(ComponentError::Parent)));
    expect_cache_true(matches!(policy::admit_component::<u8>(Ok(dir), 1, true, false), Err(ComponentError::Destination)));
    expect_cache_true(policy::admit_component::<u8>(Ok(dir), 1, true, true).is_ok());
    expect_cache_true(policy::admit_component::<u8>(Ok(file), 1, true, false).is_ok());
    expect_cache_true(policy::admit_component::<u8>(Ok(file), 1, false, true).is_ok());
    expect_cache_true(policy::admit_component::<u8>(Err((1, 9)), 1, true, false).is_ok());
    let original = policy::admit_component::<u8>(Err((2, 17)), 1, false, true);
    expect_cache_true(matches!(original, Err(ComponentError::Observation(17))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn publication_stops_on_the_first_error_and_returns_the_rechecked_path() {
    let check = |state:u8, publication:bool| -> (out:(u8,Result<u8,u8>))
        ensures out == (if publication { 1u8 } else { 3u8 },
            if state == 10 { Err::<u8,u8>(31) } else { Ok::<u8,u8>(if publication { 13 } else { 17 }) }),
    {
        (if publication { 1u8 } else { 3u8 },
            if state == 10 { Err(31u8) } else { Ok(if publication { 13u8 } else { 17u8 }) })
    };
    let create = |state:u8, path:u8| -> (out:(u8,Result<(),u8>))
        ensures out == (2u8, if state == 1 && path == 13 { Ok::<(),u8>(()) } else { Err::<(),u8>(40) }),
    { (2u8, if state == 1 && path == 13 { Ok(()) } else { Err(40u8) }) };
    let fail = |state:u8, path:u8| -> (out:(u8,Result<(),u8>))
        ensures out == (2u8, Err::<(),u8>(45)),
    { (2u8, Err(45u8)) };
    let (state, path) = policy::publication_target(10, check, create);
    expect_cache_true(state == 1 && matches!(path, Err(31)));
    let (state, path) = policy::publication_target(0, check, fail);
    expect_cache_true(state == 2 && matches!(path, Err(45)));
    let (state, path) = policy::publication_target(0, check, create);
    expect_cache_true(state == 3 && matches!(path, Ok(17)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn file_probe_selects_one_absolute_line_and_trims_the_terminator() {
    broadcast use vstd::array::group_array_axioms;
    let path = [47u8, 206, 187, 13, 10, 10];
    let multiline = [47u8, 10, 47];
    let nul = [47u8, 0];
    let relative = [120u8, 10];
    let empty: [u8;0] = [];
    let out = policy::probe_path_end(&path);
    proof {
        assert forall|i:int| 0 <= i < 3 implies !policy::path_line_break(path@[i]) && path@[i] != 0 by {}
        assert forall|i:int| 3 <= i < 6 implies policy::path_line_break(path@[i]) by {}
        assert(policy::single_absolute_path(path@,3));
        assert forall|k:int| policy::single_absolute_path(path@,k) implies k == 3 by {
            if k < 3 { assert(!policy::path_line_break(path@[2])); }
            if k > 3 { assert(policy::path_line_break(path@[3])); }
        }
        assert forall|k:int| !policy::single_absolute_path(multiline@,k) by {
            if k <= 1 { assert(!policy::path_line_break(multiline@[2])); }
            else { assert(policy::path_line_break(multiline@[1])); }
        }
        assert forall|k:int| !policy::single_absolute_path(nul@,k) by {
            assert(!policy::path_line_break(nul@[1]));
        }
    }
    expect_cache_true(matches!(out, Some(3)));
    expect_cache_true(policy::probe_path_end(&multiline).is_none());
    expect_cache_true(policy::probe_path_end(&nul).is_none());
    expect_cache_true(policy::probe_path_end(&relative).is_none());
    expect_cache_true(policy::probe_path_end(&empty).is_none());
}

fn expect_registration(schema: &str, expected: bool)
    requires expected == (schema@ == "chrono-cache/v2"@),
{
    let actual = policy::current_registration(schema);
    assert(actual == expected);
    expect_cache_true(actual == expected);
}

fn expect_plan(schema: Option<&str>, expected: bool)
    requires expected == policy::current_plan_schema(schema),
{
    let actual = policy::current_plan(schema);
    assert(actual == expected);
    expect_cache_true(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_current_registration_and_plan_schemas_are_accepted() {
    proof {
        reveal_strlit("chrono-cache/v2"); reveal_strlit("chrono-cache/v1");
        reveal_strlit("chrono-cache/v20"); reveal_strlit("chrono-cache/v2\n");
        reveal_strlit("chrono-cache-plan/v2"); reveal_strlit("chrono-cache-plan/v1");
        reveal_strlit("chrono-cache-plan/v20"); reveal_strlit("chrono-cache-plan/v2\n");
        reveal_strlit("");
        assert("chrono-cache/v2"@[14] != "chrono-cache/v1"@[14]);
        assert("chrono-cache/v2"@.len() != "chrono-cache/v20"@.len());
        assert("chrono-cache/v2"@.len() != "chrono-cache/v2\n"@.len());
        assert("chrono-cache/v2"@.len() != ""@.len());
        assert("chrono-cache-plan/v2"@[19] != "chrono-cache-plan/v1"@[19]);
        assert("chrono-cache-plan/v2"@.len() != "chrono-cache-plan/v20"@.len());
        assert("chrono-cache-plan/v2"@.len() != "chrono-cache-plan/v2\n"@.len());
        assert("chrono-cache-plan/v2"@.len() != ""@.len());
    }
    expect_registration("chrono-cache/v2", true);
    expect_registration("chrono-cache/v1", false);
    expect_registration("chrono-cache/v20", false);
    expect_registration("chrono-cache/v2\n", false);
    expect_registration("", false);
    expect_plan(Some("chrono-cache-plan/v2"), true);
    expect_plan(Some("chrono-cache-plan/v1"), false);
    expect_plan(Some("chrono-cache-plan/v20"), false);
    expect_plan(Some("chrono-cache-plan/v2\n"), false);
    expect_plan(Some(""), false);
    expect_plan(None, false);
}

fn expect(
    ds: Option<&str>, dv: Option<&str>, os: Option<&str>, ov: Option<&str>,
    expected: bool,
)
    requires expected == policy::planner_identity_matches(ds, dv, os, ov),
{
    let actual = policy::matches_planner_identity(ds, dv, os, ov);
    assert(actual == expected);
    expect_cache_true(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn matching_fields_accept_complete_text() {
    expect(Some("digest"), Some("1.0"), Some("digest"), Some("1.0"), true);
    expect(Some("摘要"), Some("版本\0\n"), Some("摘要"), Some("版本\0\n"), true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn every_missing_field_rejects() {
    expect(None, None, None, None, false);
    expect(None, None, Some("digest"), Some("1.0"), false);
    expect(None, Some("1.0"), Some("digest"), Some("1.0"), false);
    expect(Some("digest"), None, Some("digest"), Some("1.0"), false);
    expect(Some("digest"), Some("1.0"), None, Some("1.0"), false);
    expect(Some("digest"), Some("1.0"), Some("digest"), None, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn mismatches_do_not_accept_case_or_prefixes() {
    proof {
        reveal_strlit("digest"); reveal_strlit("Digest");
        reveal_strlit("digest\0"); reveal_strlit("1.0");
        reveal_strlit("1.1"); reveal_strlit("1.0\n");
        reveal_strlit("版本甲"); reveal_strlit("版本乙");
        assert("digest"@[0] != "Digest"@[0]);
        assert("digest"@.len() != "digest\0"@.len());
        assert("1.0"@[2] != "1.1"@[2]);
        assert("1.0"@.len() != "1.0\n"@.len());
        assert("版本甲"@[2] != "版本乙"@[2]);
    }
    expect(Some("digest"), Some("1.0"), Some("Digest"), Some("1.0"), false);
    expect(Some("digest"), Some("1.0"), Some("digest\0"), Some("1.0"), false);
    expect(Some("digest"), Some("1.0"), Some("digest"), Some("1.1"), false);
    expect(Some("digest"), Some("1.0"), Some("digest"), Some("1.0\n"), false);
    expect(Some("digest"), Some("版本甲"), Some("digest"), Some("版本乙"), false);
}

fn expect_freshness(
    current_newer: bool, first_newer: bool, second_newer: bool,
    second_attempted: bool, expected: u8,
)
    requires expected == match policy::freshness_decision_spec(
        current_newer, first_newer, second_newer, second_attempted,
    ) {
        policy::FreshnessDecision::AlreadyNewer => 0u8,
        policy::FreshnessDecision::Updated => 1u8,
        policy::FreshnessDecision::Retry => 2u8,
        policy::FreshnessDecision::Failed => 3u8,
    },
{
    let actual: u8 = match policy::freshness_decision(
        current_newer, first_newer, second_newer, second_attempted,
    ) {
        policy::FreshnessDecision::AlreadyNewer => 0u8,
        policy::FreshnessDecision::Updated => 1u8,
        policy::FreshnessDecision::Retry => 2u8,
        policy::FreshnessDecision::Failed => 3u8,
    };
    assert(actual == expected);
    expect_cache_true(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn freshness_transition_prioritizes_observed_state_and_retries_once() {
    expect_freshness(false, false, false, false, 2u8);
    expect_freshness(false, false, false, true, 3u8);
    expect_freshness(false, false, true, false, 2u8);
    expect_freshness(false, false, true, true, 1u8);
    expect_freshness(false, true, false, false, 1u8);
    expect_freshness(false, true, false, true, 1u8);
    expect_freshness(false, true, true, false, 1u8);
    expect_freshness(false, true, true, true, 1u8);
    expect_freshness(true, false, false, false, 0u8);
    expect_freshness(true, false, false, true, 0u8);
    expect_freshness(true, false, true, false, 0u8);
    expect_freshness(true, false, true, true, 0u8);
    expect_freshness(true, true, false, false, 0u8);
    expect_freshness(true, true, false, true, 0u8);
    expect_freshness(true, true, true, false, 0u8);
    expect_freshness(true, true, true, true, 0u8);
}

}

#[cfg(verus_keep_ghost)]
verus! {
fn service_case(ok: bool) requires ok, { if !ok { panic!(); } }

fn cache_host_services_only_open_when_the_policy_exists() {
    let absent = policy::retention_service::open_if_configured(Err::<(), _>(None::<u8>),
        || -> (r: Result<u16,u8>) requires false, { panic!() });
    service_case(matches!(absent, Ok(None)));
    let inaccessible = policy::retention_service::open_if_configured(Err(Some(19u8)),
        || -> (r: Result<u16,u8>) requires false, { panic!() });
    service_case(matches!(inaccessible, Err(19u8)));
    let ready = policy::retention_service::open_if_configured(Ok(()),
        || -> (r: Result<u16,u8>) ensures r == Ok::<u16,u8>(31u16), { Ok(31u16) });
    service_case(matches!(ready, Ok(Some(31u16))));
    let failed = policy::retention_service::open_if_configured(Ok(()),
        || -> (r: Result<u16,u8>) ensures r == Err::<u16,u8>(17u8), { Err(17u8) });
    service_case(matches!(failed, Err(17u8)));
}

fn diagnostics_finishes_the_actual_service_with_the_original_business_exit(code: u8) {
    let ordinary = policy::diagnostics_service::finish_if_open(None::<u16>, code,
        |_s: u16, _c: u8| -> (r: Result<u8, u16>) requires false, { panic!() });
    service_case(matches!(ordinary, Ok(c) if c == code));
    let rejected = policy::diagnostics_service::finish_if_open(Some(471u16), code,
        |s: u16, c: u8| -> (r: Result<u8,u16>) requires s == 471u16 && c == code,
            ensures r == Err::<u8,u16>(s), { Err(s) });
    service_case(matches!(rejected, Err(471u16)));
}
}
