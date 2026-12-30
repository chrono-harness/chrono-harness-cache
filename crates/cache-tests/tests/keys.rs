#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

#[verifier::prophetic]
pub open spec fn named_probe_result<S, I, C, R>(source: S, inspect: I, clear: C,
    reject: R, out: (S, Result<(), String>)) -> bool
    where I: FnOnce(S) -> (S, Result<(bool, bool), String>), C: FnOnce(S) -> S,
        R: FnOnce(S) -> (S, bool),
{
    exists|observed: S, result: Result<(bool, bool), String>|
        #[trigger] inspect.ensures((source,), (observed, result))
        && match result {
            Err(error) => out == (observed, Err::<(), String>(error)),
            Ok((absolute, identity)) => if !absolute {
                out.0 == observed && match out.1 {
                    Err(error) => error@ == "named probe path is not absolute"@, _ => false,
                }
            } else if !identity {
                out.0 == observed && match out.1 {
                    Err(error) => error@ == "named probe executable differs"@, _ => false,
                }
            } else { exists|cleared: S, rejected: bool|
                clear.ensures((observed,), cleared)
                && #[trigger] reject.ensures((cleared,), (out.0, rejected))
                && if rejected { out.1 == Ok::<(), String>(()) } else { match out.1 {
                    Err(error) => error@ == "missing declared PATH fell back to ambient tools"@,
                    _ => false,
                } }
            },
        }
}

/// 先核实际绑定，再清除声明 PATH 并要求拒绝；前置失败不继续。
pub fn check_named_probe<S, I, C, R>(source: S, inspect: I, clear: C, reject: R)
    -> (out: (S, Result<(), String>))
    where I: FnOnce(S) -> (S, Result<(bool, bool), String>), C: FnOnce(S) -> S,
        R: FnOnce(S) -> (S, bool),
    requires inspect.requires((source,)), forall|state: S| clear.requires((state,)),
        forall|state: S| reject.requires((state,)),
    ensures named_probe_result(source, inspect, clear, reject, out),
{
    let (state, result) = inspect(source);
    let ghost observed = state;
    let ghost original = result;
    assert(inspect.ensures((source,), (observed, original)));
    let (absolute, identity) = match result {
        Err(error) => return (state, Err(error)),
        Ok(value) => value,
    };
    assert(original == Ok::<(bool, bool), String>((absolute, identity)));
    if !absolute { return (state, Err("named probe path is not absolute".to_string())); }
    if !identity { return (state, Err("named probe executable differs".to_string())); }
    let state = clear(state);
    let ghost cleared = state;
    let (state, rejected) = reject(state);
    assert(clear.ensures((observed,), cleared));
    assert(reject.ensures((cleared,), (state, rejected)));
    if rejected {
        let out = (state, Ok(()));
        assert(inspect.ensures((source,), (observed, original)));
        assert(clear.ensures((observed,), cleared));
        assert(reject.ensures((cleared,), (out.0, true)));
        assert(named_probe_result(source, inspect, clear, reject, out));
        out
    } else {
        let error = "missing declared PATH fell back to ambient tools".to_string();
        let out = (state, Err(error));
        assert(inspect.ensures((source,), (observed, original)));
        assert(clear.ensures((observed,), cleared));
        assert(reject.ensures((cleared,), (out.0, false)));
        assert(named_probe_result(source, inspect, clear, reject, out));
        out
    }
}

fn named_probe_expect(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

fn named_probe_case(failed: bool, absolute: bool, identity: bool, rejected: bool) {
    let inspect = |mut trace: Vec<u8>| -> (out: (Vec<u8>, Result<(bool, bool), String>))
        ensures out.0@ == trace@.push(0),
            if failed { match out.1 { Err(error) => error@ == "original/λ\0\n"@, _ => false } }
            else { out.1 == Ok::<(bool, bool), String>((absolute, identity)) },
    {
        trace.push(0);
        (trace, if failed { Err("original/λ\0\n".to_string()) } else { Ok((absolute, identity)) })
    };
    let clear = |mut trace: Vec<u8>| -> (out: Vec<u8>)
        ensures out@ == trace@.push(1),
    { trace.push(1); trace };
    let reject = |mut trace: Vec<u8>| -> (out: (Vec<u8>, bool))
        ensures out.0@ == trace@.push(2), out.1 == rejected,
    { trace.push(2); (trace, rejected) };
    let (trace, result) = check_named_probe(Vec::new(), inspect, clear, reject);
    if failed || !absolute || !identity {
        named_probe_expect(trace.len() == 1 && trace[0] == 0);
    } else {
        named_probe_expect(trace.len() == 3 && trace[0] == 0 && trace[1] == 1 && trace[2] == 2);
    }
    if !failed && absolute && identity && rejected { named_probe_expect(result.is_ok()); }
    else { match result {
        Ok(()) => named_probe_expect(false),
        Err(error) => {
            let expected = if failed { "original/λ\0\n" }
                else if !absolute { "named probe path is not absolute" }
                else if !identity { "named probe executable differs" }
                else { "missing declared PATH fell back to ambient tools" };
            named_probe_expect(error == expected.to_string());
        },
    } }
}

#[test]
fn named_probe_driver_preserves_binding_order_and_original_errors() {
    named_probe_case(false, true, true, true);
    named_probe_case(true, false, false, false);
    named_probe_case(false, false, true, true);
    named_probe_case(false, true, false, true);
    named_probe_case(false, true, true, false);
}

}

#[path = "continuity.rs"]
#[cfg(not(verus_keep_ghost))]
mod continuity;

#[path = "recovery.rs"]
#[cfg(not(verus_keep_ghost))]
mod recovery;

#[cfg(not(verus_keep_ghost))]
#[path = "support/cache_host.rs"]
mod cache_host;
#[cfg(not(verus_keep_ghost))]
use cache_host::{Host, fixture, register_artifacts, register_consumer_contract};

#[cfg(not(verus_keep_ghost))]
use chrono_cache::{Config, prepare};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path, process::Command};

#[cfg(not(verus_keep_ghost))]
fn plan(root: &Path, value: &Value, consumer: &str) -> Result<Value, String> {
    let config: Config = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    let result = prepare(root, &config, consumer);
    if let Err(error) = &result {
        let original = json!({"consumer":consumer,"config":value,"error":error});
        fs::write(
            root.join("failed-plan.json"),
            serde_json::to_vec(&original).unwrap(),
        )
        .unwrap();
    }
    result
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_test_retains_probe_originals_and_success_removes_its_host() {
    let (root, mut config) = fixture();
    let retained = root.path().to_path_buf();
    config["inputs"]["compiler"] = json!({"kind":"command","command":{
        "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"),"args":["exit"],"env":{},
        "timeout_seconds":5,"output_limit_bytes":4096},"inherit":[],"result":"stdout"});
    let failure = std::panic::catch_unwind(move || {
        plan(root.path(), &config, "check.one").unwrap();
    });
    assert!(failure.is_err());
    let original: Value =
        serde_json::from_slice(&fs::read(retained.join("failed-plan.json")).unwrap()).unwrap();
    assert_eq!(original["consumer"], "check.one");
    let error = original["error"].as_str().unwrap();
    let (_, path) = error.split_once("; original ").unwrap();
    let process: Value = serde_json::from_slice(&fs::read(retained.join(path)).unwrap()).unwrap();
    assert_eq!(process["exit_code"], 7);
    assert_eq!(process["failure"], Value::Null);
    assert_eq!(process["stderr"], "original probe failure\n");
    fs::remove_dir_all(retained).unwrap();

    let successful = Host::new();
    let removed = successful.path().to_path_buf();
    drop(successful);
    assert!(!removed.exists());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn only_current_cache_registration_is_admitted() {
    let (root, mut config) = fixture();
    let current = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(current["schema"], "chrono-cache-plan/v2");
    assert_eq!(
        current["caches"]["project"]["key"],
        "chrono-v2-ef3e935698c7b7325b4b7e209aa4073f6f4a9ad0f07ff015ca000c9e0780e7c1-2817b202120fe2d9d5434847a76c712e5a06002285d5d0d51d404cfc72ea60e7"
    );
    // A retired registration must fail even without the current contract map.
    config
        .as_object_mut()
        .unwrap()
        .remove("consumer_operations");
    for schema in ["chrono-cache/v1", "chrono-cache/v3", ""] {
        config["schema"] = json!(schema);
        let config: Config = serde_json::from_value(config.clone()).unwrap();
        assert!(
            chrono_cache::validate(&config)
                .unwrap_err()
                .contains("E_CACHE_CONFIG"),
            "{schema}"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn source_changes_reuse_compatible_domain_and_compiler_changes_do_not() {
    let (root, config) = fixture();
    let first = plan(root.path(), &config, "check.one").unwrap();
    fs::write(root.path().join("unregistered"), b"unrelated").unwrap();
    assert_eq!(first, plan(root.path(), &config, "check.one").unwrap());
    fs::write(root.path().join("source"), b"source-two").unwrap();
    let source = plan(root.path(), &config, "check.one").unwrap();
    assert_ne!(
        first["caches"]["project"]["key"],
        source["caches"]["project"]["key"]
    );
    assert_eq!(
        first["caches"]["project"]["restore_keys"],
        source["caches"]["project"]["restore_keys"]
    );
    fs::write(root.path().join("compiler"), b"compiler-two").unwrap();
    let compiler = plan(root.path(), &config, "check.one").unwrap();
    assert_ne!(
        source["caches"]["project"]["restore_keys"],
        compiler["caches"]["project"]["restore_keys"]
    );
    let prefix = compiler["caches"]["project"]["restore_keys"][0]
        .as_str()
        .unwrap();
    assert!(
        compiler["caches"]["project"]["key"]
            .as_str()
            .unwrap()
            .starts_with(prefix)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn consumers_select_only_registered_inputs_and_never_fall_back_to_all() {
    let (root, mut config) = fixture();
    let first = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(first["caches"].as_object().unwrap().len(), 1);
    assert_eq!(first["inputs"].as_object().unwrap().len(), 3);
    assert_eq!(
        first["caches"],
        plan(root.path(), &config, "check.two").unwrap()["caches"]
    );
    assert!(
        plan(root.path(), &config, "missing")
            .unwrap_err()
            .contains("E_CACHE_CONSUMER")
    );
    assert!(
        plan(root.path(), &config, "check.other")
            .unwrap_err()
            .contains("unavailable-other-input")
    );
    config["consumer_operations"]["check.other"][0]["registry"] =
        json!(".chrono-harness/missing-other.json");
    config["caches"]["other"]["producer"] = json!("build.changed-other");
    assert_eq!(first, plan(root.path(), &config, "check.one").unwrap());
    assert_eq!(first["execution"], "not-started");
    assert_eq!(first["input_completeness_proven"], false);
    assert_eq!(first["caches"]["project"]["status"], "prepared-unrestored");
    assert_eq!(
        first["caches"]["project"]["handling"],
        "registered-build-required"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn adding_a_consumer_does_not_invalidate_an_unchanged_producer_cache() {
    let (root, mut config) = fixture();
    let first = plan(root.path(), &config, "check.one").unwrap();
    config["caches"]["project"]["consumers"] = json!(["check.one", "check.two", "check.new"]);
    config["consumer_operations"]["check.new"] = config["consumer_operations"]["check.one"].clone();
    assert_eq!(
        first["caches"],
        plan(root.path(), &config, "check.one").unwrap()["caches"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn adopted_consumer_contract_rejects_a_retired_producer_before_input_probes() {
    let (root, mut config) = fixture();
    let source = root.path().join(".chrono-harness/operations.json");
    fs::write(
        &source,
        br#"{"build":["build.project"],"other":"build.other"}"#,
    )
    .unwrap();
    config["consumer_operations"] = json!({
        "check.one":[{"registry":".chrono-harness/operations.json","pointer":"/build"}],
        "check.two":[{"registry":".chrono-harness/operations.json","pointer":"/build"}],
        "check.other":[{"registry":".chrono-harness/missing-other.json","pointer":"/other"}]
    });
    let first = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(first["consumer_operations"]["status"], "declared");
    assert_eq!(
        first["consumer_operations"]["operations"],
        json!(["build.project"])
    );
    assert_eq!(
        first["consumer_operations"]["sources"][0]["operations"],
        json!(["build.project"])
    );
    // A retained cache subscription must fail as soon as the actual registered
    // plan no longer runs its producer; unavailable compiler inputs are later.
    fs::write(&source, br#"{"build":["build.replacement"]}"#).unwrap();
    fs::remove_file(root.path().join("compiler")).unwrap();
    let error = plan(root.path(), &config, "check.one").unwrap_err();
    assert!(error.contains("E_CACHE_CONSUMER"), "{error}");
    assert!(error.contains("build.project"), "{error}");
    assert!(error.contains("check.one"), "{error}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn consumer_operation_references_reject_missing_ambiguous_and_nonoperation_values() {
    let (root, mut config) = fixture();
    config["consumer_operations"] = json!({
        "check.one":[{"registry":".chrono-harness/operations.json","pointer":"/build"}],
        "check.two":[{"registry":".chrono-harness/operations.json","pointer":"/build"}],
        "check.other":[{"registry":".chrono-harness/operations.json","pointer":"/other"}]
    });
    let source = root.path().join(".chrono-harness/operations.json");
    for (value, diagnostic) in [
        (json!(null), "expected operation IDs"),
        (json!([]), "operation source is empty"),
        (
            json!(["build.project", "build.project", 1]),
            "duplicate operation build.project",
        ),
        (
            json!({"operation":"build.project"}),
            "expected operation IDs",
        ),
        (
            json!(["build.project", 1, "build.project"]),
            "operation ID must be a string",
        ),
        (json!(["invalid/name", 1]), "invalid registered name"),
    ] {
        fs::write(
            &source,
            serde_json::to_vec(&json!({"build":value})).unwrap(),
        )
        .unwrap();
        let error = plan(root.path(), &config, "check.one").unwrap_err();
        assert!(error.contains(diagnostic), "{value}: {error}");
    }
    fs::write(&source, br#"{"build":"build.project"}"#).unwrap();
    assert!(plan(root.path(), &config, "check.one").is_ok());
    let bad_source = json!({"registry":".chrono-harness/operations.json","pointer":"/build"});
    config["consumer_operations"]["check.one"] = json!([bad_source, bad_source]);
    config["consumer_operations"]["unused"] = json!([]);
    let error = plan(root.path(), &config, "check.one").unwrap_err();
    assert_eq!(
        error,
        "E_CACHE_CONSUMER: invalid operation source for check.one"
    );
    config["consumer_operations"]["check.one"] = json!([bad_source]);
    let error = plan(root.path(), &config, "check.one").unwrap_err();
    assert_eq!(
        error,
        "E_CACHE_CONSUMER: unused or empty operation contract for unused"
    );
    config["consumer_operations"]
        .as_object_mut()
        .unwrap()
        .remove("check.two");
    let error = plan(root.path(), &config, "check.one").unwrap_err();
    assert_eq!(
        error,
        "E_CACHE_CONSUMER: missing operation contract for check.two"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn a_consumer_registry_cannot_be_restored_as_a_cache_artifact() {
    let (root, mut config) = fixture();
    config["artifacts"]["target"]["path"] = json!(".chrono-harness/operations.json");
    register_artifacts(root.path(), &config);
    let error = plan(root.path(), &config, "check.one").unwrap_err();
    assert!(
        error.contains("E_CACHE_PATH") && error.contains("consumer registry"),
        "{error}"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn plan_retains_probe_original_without_creating_release_output() {
    let (root, mut config) = fixture();
    config["inputs"]["compiler"] = json!({"kind":"command","command":{
        "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"),"args":["echo","actual compiler"],"env":{},
        "timeout_seconds":5,"output_limit_bytes":4096},"inherit":[],"result":"stdout"});
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    let directory = ".chrono-harness/cache/release-results/unit/cache-observations/";
    let plan_path = ".chrono-harness/state/cache/check.one/plan.json".to_owned();
    let run = Command::new(&binary)
        .args([
            "plan",
            "--host-root",
            root.path().to_str().unwrap(),
            "--config",
            ".chrono-harness/cache.json",
            "--consumer",
            "check.one",
            "--plan-output",
            &plan_path,
        ])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let prepared: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(
        prepared,
        serde_json::from_slice::<Value>(&fs::read(root.path().join(&plan_path)).unwrap()).unwrap()
    );
    let original = prepared["inputs"]["compiler"]["original"]["path"]
        .as_str()
        .unwrap();
    assert!(original.starts_with(".chrono-harness/state/cache-probes/plan-"));
    assert!(
        !root.path().join(directory).exists(),
        "preparation must not create release output"
    );
    let probe: Value =
        serde_json::from_slice(&fs::read(root.path().join(original)).unwrap()).unwrap();
    assert_eq!(probe["exit_code"], 0);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn compatibility_binds_profile_producer_artifacts_owner_and_namespace() {
    let (root, config) = fixture();
    fs::write(
        root.path().join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","changed"],"other":"build.other"}"#,
    )
    .unwrap();
    let first = plan(root.path(), &config, "check.one").unwrap();
    for pointer in [
        "/namespace",
        "/inputs/profile/value/profile",
        "/caches/project/producer",
        "/artifacts/target/path",
    ] {
        let mut changed = config.clone();
        *changed.pointer_mut(pointer).unwrap() = json!("changed");
        register_artifacts(root.path(), &changed);
        let next = plan(root.path(), &changed, "check.one").unwrap();
        assert_ne!(
            first["caches"]["project"]["restore_keys"], next["caches"]["project"]["restore_keys"],
            "{pointer}"
        );
    }
    let mut changed = config.clone();
    changed["caches"]["project"]["owner"] = json!("changed-owner");
    changed["artifacts"]["target"]["owner"] = json!("changed-owner");
    register_artifacts(root.path(), &changed);
    assert_ne!(
        first["caches"],
        plan(root.path(), &changed, "check.one").unwrap()["caches"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn absent_inputs_are_explicit_and_empty_files_are_present() {
    let (root, mut config) = fixture();
    fs::remove_file(root.path().join("source")).unwrap();
    assert!(plan(root.path(), &config, "check.one").is_err());
    config["inputs"]["source"]["presence"] = json!("absent");
    let absent = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(
        absent["inputs"]["source"]["observation"]["presence"],
        "absent"
    );
    fs::write(root.path().join("source"), b"").unwrap();
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("expected absent")
    );
    config["inputs"]["source"]["presence"] = json!("present");
    let present = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(present["inputs"]["source"]["observation"]["length"], 0);
    assert_ne!(absent["caches"], present["caches"]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn exact_keys_still_require_builds_and_artifact_fields_are_closed() {
    let (root, mut config) = fixture();
    config["caches"]["project"]["restore"] = json!("exact");
    let result = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(result["caches"]["project"]["restore_keys"], json!([]));
    assert_eq!(
        result["caches"]["project"]["handling"],
        "registered-build-required"
    );
    for (field, value) in [
        ("kind", json!("compilation")),
        ("kind", json!("dependencies")),
        ("kind", json!("executable-candidate")),
        ("external", json!(false)),
        ("external", json!(true)),
    ] {
        let mut changed = config.clone();
        changed["artifacts"]["target"][field] = value;
        assert!(plan(root.path(), &changed, "check.one").is_err(), "{field}");
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registration_rejects_missing_ambiguous_and_cross_owner_references() {
    let (root, config) = fixture();
    for (pointer, value) in [
        ("/caches/project/source_inputs", json!(["unknown"])),
        ("/caches/project/source_inputs", json!(["source", "source"])),
        ("/caches/project/source_inputs", json!(["compiler"])),
        ("/caches/project/artifacts", json!(["missing"])),
        ("/caches/project/artifacts", json!(["other-target"])),
        (
            "/caches/project/consumers",
            json!(["check.one", "check.one"]),
        ),
        ("/caches/project/compatibility_inputs", json!([])),
    ] {
        let mut changed = config.clone();
        *changed.pointer_mut(pointer).unwrap() = value;
        if pointer == "/caches/project/consumers" {
            changed["consumer_operations"]
                .as_object_mut()
                .unwrap()
                .remove("check.two");
        }
        assert!(
            plan(root.path(), &changed, "check.one")
                .unwrap_err()
                .contains("E_CACHE_CONFIG"),
            "{pointer}"
        );
    }
    let mut unknown = config.clone();
    unknown["infer_dependencies"] = json!(true);
    assert!(serde_json::from_value::<Config>(unknown).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cache_paths_exclude_evidence_metadata_sources_and_overlapping_outputs() {
    let (root, config) = fixture();
    for path in [
        ".git",
        ".git/objects",
        ".chrono-harness",
        ".chrono-harness/state",
        ".chrono-harness/state/check.json",
        "source",
        "out/../source",
        "out/*",
    ] {
        let mut changed = config.clone();
        changed["artifacts"]["target"]["path"] = json!(path);
        register_artifacts(root.path(), &changed);
        assert!(
            plan(root.path(), &changed, "check.one")
                .unwrap_err()
                .contains("E_CACHE_PATH"),
            "{path}"
        );
    }
    let mut changed = config.clone();
    changed["caches"]["project"]["artifacts"] = json!(["target", "overlap"]);
    changed["artifacts"]["overlap"] = json!({"owner":"project","path":"out/project/nested"});
    register_artifacts(root.path(), &changed);
    assert!(
        plan(root.path(), &changed, "check.one")
            .unwrap_err()
            .contains("overlap")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cache_artifacts_require_host_paths_and_exact_existing_registration() {
    let (root, mut config) = fixture();
    let catalog = root.path().join(".chrono-harness/artifacts.json");
    for rows in [
        json!([]),
        json!([{"path":"out/project","owner":"project","tracked":true}]),
        json!([{"path":"out/project","owner":"project","tracked":false,"kind":"execution-evidence"}]),
        json!([{"path":"out/project","owner":"wrong-owner","tracked":false}]),
        json!([{"path":"out/project","owner":"project","tracked":false}, {"path":"out/project","owner":"project","tracked":false}]),
    ] {
        fs::write(
            &catalog,
            serde_json::to_vec(&json!({"artifacts":rows})).unwrap(),
        )
        .unwrap();
        assert!(
            plan(root.path(), &config, "check.one")
                .unwrap_err()
                .contains("E_CACHE_ARTIFACT")
        );
    }
    register_artifacts(root.path(), &config);
    let external = tempfile::tempdir().unwrap();
    let external_path = fs::canonicalize(external.path()).unwrap();
    let host_path = fs::canonicalize(root.path()).unwrap();
    for path in [
        external_path.to_str().unwrap(),
        host_path.to_str().unwrap(),
        "/",
        "",
        ".",
        "./out/project",
        "../out/project",
        "out/../project",
    ] {
        config["artifacts"]["target"]["path"] = json!(path);
        assert!(
            plan(root.path(), &config, "check.one")
                .unwrap_err()
                .contains("E_CACHE_PATH"),
            "{path}"
        );
    }
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn file_and_cache_aliases_do_not_silently_expand_registered_paths() {
    let (root, config) = fixture();
    fs::rename(root.path().join("source"), root.path().join("real-source")).unwrap();
    std::os::unix::fs::symlink("real-source", root.path().join("source")).unwrap();
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("symlink")
    );
    fs::remove_file(root.path().join("source")).unwrap();
    fs::rename(root.path().join("real-source"), root.path().join("source")).unwrap();
    std::os::unix::fs::symlink(".chrono-harness", root.path().join("out")).unwrap();
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("symlink")
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn cli_reports_closed_plan_stdout_with_and_without_diagnostics() {
    use std::{io, os::unix::fs::symlink};

    let host = Host::new();
    let root = host.path();
    let registration = root.join(".chrono-harness");
    fs::create_dir(&registration).unwrap();
    let config = json!({
        "schema":"chrono-cache/v2","namespace":"fixture","artifact_registry":".chrono-harness/artifacts.json",
        "inputs":{
            "profile":{"kind":"literal","value":"debug"},
            "source":{"kind":"literal","value":"source-one"}},
        "artifacts":{"target":{"owner":"project","path":"out/project"}},
        "caches":{"project":{"owner":"project","producer":"build.project","consumers":["check.one"],
            "artifacts":["target"],"compatibility_inputs":["profile"],"source_inputs":["source"],"restore":"exact"}},
        "consumer_operations":{"check.one":[{"registry":".chrono-harness/operations.json","pointer":"/build"}]}
    });
    register_artifacts(root, &config);
    fs::write(
        registration.join("operations.json"),
        br#"{"build":"build.project"}"#,
    )
    .unwrap();
    fs::write(
        registration.join("cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();

    let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    command.env_clear().args([
        "plan",
        "--host-root",
        root.to_str().unwrap(),
        "--config",
        ".chrono-harness/cache.json",
        "--consumer",
        "check.one",
    ]);
    let normal = command.output().unwrap();
    assert_eq!(normal.status.code(), Some(0), "{normal:?}");
    assert!(normal.stderr.is_empty(), "{normal:?}");
    let plan: Value = serde_json::from_slice(&normal.stdout).unwrap();
    assert_eq!(plan["schema"], "chrono-cache-plan/v2");
    assert_eq!(plan["consumer"], "check.one");
    assert_eq!(plan["caches"]["project"]["status"], "prepared-unrestored");

    let error = format!(
        "E_CACHE_OUTPUT: {}",
        io::Error::from_raw_os_error(libc::EPIPE)
    );
    let check_closed_stdout = |command: &mut Command| {
        let (reader, writer) = io::pipe().unwrap();
        drop(reader);
        let closed = command.stdout(writer).output().unwrap();
        let stderr = String::from_utf8(closed.stderr).unwrap();
        assert_eq!(closed.status.code(), Some(2), "{stderr}");
        assert_eq!(stderr, format!("{error}\n"));
    };
    check_closed_stdout(&mut command);

    let log_dir = ".chrono-harness/state/diagnostics/";
    fs::write(
        registration.join("logging.json"),
        serde_json::to_vec(&json!({
            "schema":"chrono-runtime-logging/v1","level":"warn","directory":log_dir,
            "max_bytes":8192,"max_files":2,"stderr":false
        }))
        .unwrap(),
    )
    .unwrap();
    symlink(
        env!("CARGO_BIN_EXE_chrono-cache-mock-owner"),
        root.join("chrono-diagnostics"),
    )
    .unwrap();
    check_closed_stdout(command.env("PATH", root));
    let log_path = fs::read_dir(root.join(log_dir))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let log = fs::read_to_string(log_path).unwrap();
    let mut records = log
        .lines()
        .rev()
        .map(|line| serde_json::from_str::<Value>(line).unwrap());
    assert_eq!(records.next(), Some(json!({"exit_code":2})));
    assert_eq!(records.next(), Some(json!({"diagnostic":error})));
}

#[cfg(all(unix, not(verus_keep_ghost)))]
fn logged_cli(
    mode: &str,
    operation: &str,
    configure: impl FnOnce(&mut Command, &Path),
) -> (std::process::Output, Vec<Value>) {
    use std::{os::unix::fs::symlink, process::Stdio};

    let temp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(temp.path()).unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/logging.json"), b"{}").unwrap();
    symlink(
        env!("CARGO_BIN_EXE_chrono-cache-mock-owner"),
        root.join("chrono-diagnostics"),
    )
    .unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    cmd.current_dir(&root)
        .env_clear()
        .env("PATH", &root)
        .env("CACHE_DIAGNOSTIC_PEER", mode)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    configure(&mut cmd, &root);
    let child = cmd.spawn().unwrap();
    let pid = child.id();
    let result = child.wait_with_output().unwrap();
    let observed: Value = serde_json::from_slice(
        &fs::read(root.join("peer.json"))
            .unwrap_or_else(|e| panic!("no peer EOF for {mode}: {e}, {result:?}")),
    )
    .unwrap();
    assert_eq!(
        observed["args"],
        json!([
            "cli-events-v1",
            root,
            "chrono-cache",
            operation,
            pid.to_string()
        ])
    );
    let input = observed["input"].as_str().unwrap();
    assert!(input.is_empty() || input.ends_with('\n'));
    (
        result,
        input
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect(),
    )
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn diagnostics_resolves_path_before_launcher_and_falls_back_only_on_miss() {
    use std::os::unix::process::CommandExt;
    for case in ["path", "sibling", "absent"] {
        let (out, frames) = logged_cli("mirror", "-h", |cmd, root| {
            cmd.arg("-h");
            let other = root.join("other");
            fs::create_dir(&other).unwrap();
            fs::create_dir(other.join("chrono-diagnostics")).unwrap();
            if case == "path" {
                cmd.arg0(other.join("launcher"));
            } else {
                cmd.arg0(root.join("launcher"));
                if case == "absent" {
                    cmd.env_remove("PATH");
                } else {
                    cmd.env("PATH", other);
                }
            }
        });
        assert!(out.status.success(), "{case}: {out:?}");
        assert_eq!(frames, [json!({"exit_code":0})]);
    }
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn cli_rejects_nonready_peers_and_observes_exit_after_eof() {
    for mode in ["refuse", "extra", "malformed"] {
        let (out, frames) = logged_cli(mode, "-h", |cmd, _| {
            cmd.arg("-h");
        });
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(frames.is_empty() && out.stdout.is_empty());
        assert_eq!(
            out.stderr,
            b"chrono-cache diagnostics: diagnostics did not open its CLI log\n"
        );
    }
    for (mode, code, error) in [
        ("mirror", 0, ""),
        ("override", 2, ""),
        (
            "unexpected",
            2,
            "chrono-cache diagnostics: unexpected diagnostics status Some(7)\n",
        ),
    ] {
        let (out, frames) = logged_cli(mode, "-h", |cmd, _| {
            cmd.arg("-h");
        });
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.starts_with(b"Plan, restore"));
        assert_eq!(out.stderr, error.as_bytes());
        assert_eq!(frames, [json!({"exit_code":0})]);
    }
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn cli_reports_first_invalid_bytes_and_original_errors_to_the_selected_host() {
    use std::ffi::OsStr;
    use std::os::unix::{ffi::OsStrExt, process::CommandExt};
    let bad = OsStr::from_bytes(b"\xff\x80");
    let later = OsStr::from_bytes(b"\xfe");
    for (index, operation) in [(0, "-h"), (1, ""), (2, "plan")] {
        let (out, frames) = logged_cli("mirror", operation, |cmd, _| {
            match index {
                0 => {
                    cmd.arg0(bad).arg("-h");
                }
                1 => {
                    cmd.arg(bad);
                }
                _ => {
                    cmd.arg("plan").arg(bad);
                }
            }
            cmd.arg(later);
        });
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            frames,
            [
                json!({"invalid_argument":{"argv_index":index,"bytes":[255,128]}}),
                json!({"exit_code":2})
            ]
        );
    }

    let (out, frames) = logged_cli("mirror", "", |_, _| {});
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(out.stderr, b"expected chrono-cache plan\n");
    assert_eq!(
        frames,
        [
            json!({"diagnostic":"expected chrono-cache plan"}),
            json!({"exit_code":2})
        ]
    );

    // A missing value leaves the working directory selected. If several
    // complete pairs are supplied, the first selects the diagnostic owner.
    for explicit in [false, true] {
        let (out, frames) = logged_cli("mirror", "unknown", |cmd, root| {
            cmd.env("CHRONO_CLI_LOCALE", "zh-CN")
                .args(["unknown", "--host-root"]);
            if explicit {
                cmd.current_dir(root.join(".chrono-harness"))
                    .arg(root)
                    .args(["--host-root", "."]);
            }
        });
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8(out.stderr).unwrap().contains("未知命令"));
        assert_eq!(
            frames,
            [
                json!({"diagnostic":"expected chrono-cache plan"}),
                json!({"exit_code":2})
            ]
        );
    }

    let (out, frames) = logged_cli("mirror", "plan", |cmd, root| {
        cmd.env("CHRONO_CLI_LOCALE", "zh-CN")
            .args(["plan", "--host-root"])
            .arg(root)
            .args(["--config", "invalid", "--consumer", "consumer"]);
    });
    let message = "E_CACHE_CONFIG: registration must belong to host .chrono-harness";
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, format!("{message}\n").as_bytes());
    let (events, tail) = frames.split_at(frames.len() - 2);
    assert!(!events.is_empty() && events.iter().all(|record| record.get("event").is_some()));
    assert!(
        events
            .iter()
            .any(|record| record.to_string().contains("cache.plan.preparing"))
    );
    assert_eq!(
        tail,
        [json!({"diagnostic":message}), json!({"exit_code":2})]
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn cli_uses_english_for_invalid_locale_and_rejects_policy_io_errors() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let host = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    cmd.env_clear().current_dir(host.path()).arg("--help");
    let normal = cmd.output().unwrap();
    assert!(normal.status.success() && normal.stdout.starts_with(b"Plan, restore"));
    let invalid = cmd
        .env("CHRONO_CLI_LOCALE", OsStr::from_bytes(b"zh-CN\xff"))
        .output()
        .unwrap();
    assert!(invalid.status.success());
    assert_eq!(invalid.stdout, normal.stdout);
    fs::write(host.path().join(".chrono-harness"), b"not a directory").unwrap();
    let failed = cmd.output().unwrap();
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert!(failed.stdout.is_empty());
    let expected = std::io::Error::from_raw_os_error(libc::ENOTDIR);
    assert_eq!(
        failed.stderr,
        format!("chrono-cache diagnostics: {expected}\n").as_bytes()
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cli_observes_only_explicit_child_environment_without_exposing_values() {
    let (root, mut config) = fixture();
    config["inputs"]["profile"] =
        json!({"kind":"environment","name":"CHRONO_CACHE_TEST_PROFILE","presence":"present"});
    let path = root.path().join(".chrono-harness/cache.json");
    fs::write(path, serde_json::to_vec(&config).unwrap()).unwrap();
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    let run = |value: Option<&std::ffi::OsStr>| {
        let mut command = Command::new(&binary);
        command.args([
            "plan",
            "--host-root",
            root.path().to_str().unwrap(),
            "--config",
            ".chrono-harness/cache.json",
            "--consumer",
            "check.one",
        ]);
        command.env_remove("CHRONO_CACHE_TEST_PROFILE");
        if let Some(value) = value {
            command.env("CHRONO_CACHE_TEST_PROFILE", value);
        }
        command.output().unwrap()
    };
    let missing = run(None);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("E_CACHE_INPUT"));
    let first = run(Some("first-private-value".as_ref()));
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert!(!String::from_utf8_lossy(&first.stdout).contains("first-private-value"));
    let first: Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(first["schema"], "chrono-cache-plan/v2");
    assert_eq!(first["consumer"], "check.one");
    assert_eq!(first["execution"], "not-started");
    let next = run(Some("second-private-value".as_ref()));
    assert!(next.status.success());
    let next: Value = serde_json::from_slice(&next.stdout).unwrap();
    assert_ne!(
        first["caches"]["project"]["restore_keys"],
        next["caches"]["project"]["restore_keys"]
    );
    assert_eq!(
        first["inputs"]["profile"]["observation"],
        json!({"presence":"present",
            "sha256":hex::encode(Sha256::digest(b"first-private-value")),
            "length":b"first-private-value".len()})
    );
    config["inputs"]["profile"]["presence"] = json!("absent");
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        config.to_string(),
    )
    .unwrap();
    let absent = run(None);
    assert!(absent.status.success(), "{absent:?}");
    let absent: Value = serde_json::from_slice(&absent.stdout).unwrap();
    assert_eq!(
        absent["inputs"]["profile"]["observation"],
        json!({"presence":"absent"})
    );
    use std::os::unix::ffi::OsStrExt;
    for (bytes, reason) in [
        (b"".as_slice(), "expected absent variable"),
        (b"\xff".as_slice(), "non-UTF8 variable"),
    ] {
        let failure = run(Some(std::ffi::OsStr::from_bytes(bytes)));
        assert_eq!(failure.status.code(), Some(2));
        assert!(failure.stdout.is_empty());
        assert_eq!(
            failure.stderr,
            format!("E_CACHE_INPUT: {reason} CHRONO_CACHE_TEST_PROFILE\n").as_bytes()
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn restore_policy_is_bound_without_consumer_list_order() {
    let (root, mut config) = fixture();
    let first = plan(root.path(), &config, "check.one").unwrap();
    config["caches"]["project"]["consumers"] = json!(["check.two", "check.one"]);
    assert_eq!(first, plan(root.path(), &config, "check.one").unwrap());
    config["caches"]["project"]["restore"] = json!("exact");
    let exact = plan(root.path(), &config, "check.one").unwrap();
    assert_ne!(
        first["caches"]["project"]["key"],
        exact["caches"]["project"]["key"]
    );
    assert_eq!(exact["caches"]["project"]["restore_keys"], json!([]));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn index_digest_hashes_the_git_index_and_rejects_empty_selections() {
    let dir = Host::new();
    let root = dir.path();
    let tools = root.join("tools");
    fs::create_dir(&tools).unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_chrono-cache-test-probe"),
        tools.join("git"),
    )
    .unwrap();
    let binary = std::env::var_os("CHRONO_CACHE_RELEASE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_chrono-cache-test-cli").into());
    let invoke = |cwd: &Path, patterns: &[&str]| {
        Command::new(&binary)
            .env("PATH", &tools)
            .env("CHRONO_CLI_LOCALE", "en")
            .env_remove("CACHE_PREPARATION_FIXTURE")
            .args(["index-digest", "--host-root"])
            .arg(cwd)
            .args(patterns)
            .output()
            .unwrap()
    };
    let patterns = [
        "Directory.Build.*",
        "absent",
        "Directory.Build.*",
        "other *",
    ];
    let work_file = root.join("Directory.Build.new\nprops");
    fs::write(&work_file, b"one").unwrap();
    let listing = root.join("index.records");
    let first = b"100644 1111111111111111111111111111111111111111 0\tDirectory.Build.new\nprops\x00100755 2222222222222222222222222222222222222222 2\tother \xff\0";
    fs::write(&listing, first).unwrap();
    let expected = |bytes: &[u8]| format!("{}\n", hex::encode(Sha256::digest(bytes))).into_bytes();
    let initial = invoke(root, &patterns);
    assert!(initial.status.success(), "{initial:?}");
    assert_eq!(initial.stdout, expected(first));
    fs::write(work_file, b"two").unwrap();
    assert_eq!(invoke(root, &patterns).stdout, initial.stdout);
    let mut changed = *first;
    changed[7] = b'3';
    fs::write(&listing, changed).unwrap();
    let staged = invoke(root, &patterns);
    assert!(staged.status.success(), "{staged:?}");
    assert_eq!(staged.stdout, expected(&changed));
    assert_ne!(staged.stdout, initial.stdout);
    let outside = Host::new();
    for (failed, reason) in [
        (invoke(root, &[]), "expected index-digest"),
        (invoke(root, &["absent"]), "patterns select no tracked file"),
        (
            invoke(outside.path(), &patterns),
            "git ls-files: index unavailable",
        ),
    ] {
        assert_eq!(failed.status.code(), Some(2), "{failed:?}");
        assert!(failed.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&failed.stderr).contains(reason),
            "{failed:?}"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn file_key_uses_the_raw_file_bytes_and_namespace() {
    let root = tempfile::tempdir().unwrap();
    let input = root.path().join("lock");
    let binary = std::env::var_os("CHRONO_CACHE_RELEASE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_chrono-cache-test-cli").into());
    let invoke = |prefix: &str, file: &str| {
        Command::new(&binary)
            .args(["file-key", "--host-root"])
            .arg(root.path())
            .args([prefix, file])
            .output()
            .unwrap()
    };
    std::fs::write(&input, b"abc").unwrap();
    let output = invoke("pinned-linux-arm64", "lock");
    assert!(output.status.success());
    assert_eq!(
        output.stdout,
        b"pinned-linux-arm64-ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\n"
    );
    std::fs::write(&input, b"abc\n").unwrap();
    let changed = invoke("pinned-linux-arm64", "lock");
    assert!(changed.status.success());
    assert_eq!(
        changed.stdout,
        b"pinned-linux-arm64-edeaaff3f1774ad2888673770c6d64097e391bc362d7d6fb34982ddf0efd18cb\n"
    );
    for (prefix, file) in [
        ("bad\nname", "lock"),
        ("valid", "missing"),
        ("valid", "../lock"),
    ] {
        let rejected = invoke(prefix, file);
        assert_eq!(rejected.status.code(), Some(2));
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cli_localizes_guidance_without_changing_keys_or_failure_status() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("lock"), b"abc").unwrap();
    let invoke = |locale: &str, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .env("CHRONO_CLI_LOCALE", locale)
            .current_dir(root.path())
            .args(args)
            .output()
            .unwrap()
    };
    for (args, expected) in [
        (
            &["index-digest"][..],
            "用法：index-digest --host-root DIR GLOB...",
        ),
        (
            &["file-key"][..],
            "用法：file-key --host-root DIR PREFIX FILE",
        ),
        (
            &["file-key", "--host-root", ".", "bad\nkey", "lock"][..],
            "file-key 前缀无效，请检查前缀和换行符。",
        ),
        (
            &["plan"][..],
            "plan 需要 --host-root、--config 和 --consumer。",
        ),
        (
            &["plan", "--consumer"][..],
            "plan 参数必须成对出现且不能重复。请运行 chrono-cache --help。",
        ),
    ] {
        let out = invoke("zh-CN", args);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("{expected}\n").as_bytes(), "{args:?}");
    }
    for (locale, heading, error) in [
        ("en", "Plan", "expected chrono-cache plan"),
        ("zh-CN", "规划", "未知命令"),
        ("other", "Plan", "expected chrono-cache plan"),
    ] {
        let help = invoke(locale, &["--help"]);
        assert!(help.status.success());
        assert!(help.stderr.is_empty());
        let text = String::from_utf8(help.stdout).unwrap();
        assert!(text.contains(heading) && text.contains("file-key --host-root"));
        assert!(text.contains("chrono-cache --version"));
        let extra = invoke(locale, &["--version", "plan"]);
        assert_eq!(extra.status.code(), Some(2));
        assert!(extra.stdout.is_empty());
        let bad = invoke(locale, &["unknown"]);
        assert_eq!(bad.status.code(), Some(2));
        assert!(bad.stdout.is_empty());
        assert!(String::from_utf8(bad.stderr).unwrap().contains(error));
        let key = invoke(locale, &["file-key", "--host-root", ".", "test", "lock"]);
        assert!(key.status.success());
        assert_eq!(
            key.stdout,
            b"test-ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\n"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cli_rejects_unknown_actions_and_ambiguous_options() {
    for args in [
        vec![],
        vec!["unknown"],
        vec!["plan", "--unknown", "x"],
        vec!["plan", "--host-root", ".", "--host-root", "."],
        vec!["plan", "--consumer"],
    ] {
        let args = args.into_iter().map(str::to_string).collect::<Vec<_>>();
        assert!(chrono_cache::dispatch(&args).is_err());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn github_outputs_preserve_selected_paths_and_never_publish_a_failed_plan() {
    let (root, mut config) = fixture();
    config["caches"]["other"]["consumers"] = json!(["check.one"]);
    config["consumer_operations"]
        .as_object_mut()
        .unwrap()
        .remove("check.other");
    fs::write(
        root.path().join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"]}"#,
    )
    .unwrap();
    fs::write(root.path().join("unavailable-other-input"), b"other source").unwrap();
    config["artifacts"]["target"]["path"] = json!("outputs with spaces/target");
    register_artifacts(root.path(), &config);
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    let output = root.path().join("github-output");
    fs::write(&output, "existing=value\n").unwrap();
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    let invoke = |consumer: &str| {
        Command::new(&binary)
            .args([
                "plan",
                "--host-root",
                root.path().to_str().unwrap(),
                "--config",
                ".chrono-harness/cache.json",
                "--consumer",
                consumer,
                "--github-output",
                output.to_str().unwrap(),
            ])
            .output()
            .unwrap()
    };
    let result = invoke("check.one");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let prepared: Value = serde_json::from_slice(&result.stdout).unwrap();
    let contents = fs::read_to_string(&output).unwrap();
    assert!(contents.starts_with("existing=value\n"));
    let mut values = std::collections::BTreeMap::new();
    let mut lines = contents.lines().skip(1);
    while let Some(header) = lines.next() {
        let (name, delimiter) = header.split_once("<<").unwrap();
        let mut value = Vec::new();
        loop {
            let line = lines.next().unwrap();
            if line == delimiter {
                break;
            }
            value.push(line);
        }
        assert!(values.insert(name, value.join("\n")).is_none());
    }
    assert_eq!(values.len(), 6);
    assert_eq!(values["cache_0_key"], prepared["caches"]["other"]["key"]);
    assert_eq!(values["cache_1_key"], prepared["caches"]["project"]["key"]);
    assert_eq!(values["cache_0_restore"], "");
    assert_eq!(values["cache_0_paths"], "out/other");
    assert_eq!(values["cache_1_paths"], "outputs with spaces/target");
    assert_eq!(
        values["cache_1_restore"],
        prepared["caches"]["project"]["restore_keys"][0]
    );
    assert_eq!(prepared["execution"], "not-started");
    let failed = invoke("missing");
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("E_CACHE_CONSUMER"));
    assert_eq!(fs::read_to_string(&output).unwrap(), contents);
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn plan_replays_only_identical_bytes_and_rejects_unsafe_output_before_append() {
    use std::os::unix::fs::symlink;
    let (host, config) = fixture();
    let root = host.path();
    fs::write(
        root.join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    let github = root.join("flags");
    fs::write(&github, b"prior=1\n").unwrap();
    let run = |path: &str, extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .env("CHRONO_CLI_LOCALE", "en")
            .args(cache_host::plan_args(root, path))
            .arg("--github-output")
            .arg(&github)
            .args(extra)
            .output()
            .unwrap()
    };
    let path = ".chrono-harness/state/λ//./plan.json";
    let target = root.join(".chrono-harness/state/λ/plan.json");
    let reject = |path: &str, extra: &[&str], reason: &str| {
        let prior = fs::read(&github).unwrap();
        let failed = run(path, extra);
        assert_eq!(failed.status.code(), Some(2), "{failed:?}");
        assert!(failed.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&failed.stderr).contains(reason),
            "{failed:?}"
        );
        assert_eq!(fs::read(&github).unwrap(), prior);
    };
    reject(path, &["--consumer", "check.two"], "plan requires unique");
    reject(path, &["--cache", "project"], "plan requires unique");
    reject(
        ".chrono-harness/stateful/x",
        &[],
        "must belong to retained host state",
    );
    reject(
        ".chrono-harness/state/../escape",
        &[],
        "invalid relative path",
    );
    assert!(!root.join(".chrono-harness/escape").exists() && !target.exists());
    let first = run(path, &[]);
    assert!(first.status.success(), "{first:?}");
    let bytes = fs::read(&target).unwrap();
    assert_eq!(first.stdout.strip_suffix(b"\n"), Some(bytes.as_slice()));
    let result: Value = serde_json::from_slice(&bytes).unwrap();
    let cache = &result["caches"]["project"];
    let mut expected = String::from("prior=1\n");
    for (name, value) in [
        ("key", cache["key"].as_str().unwrap()),
        ("paths", "out/project"),
        ("restore", cache["restore_keys"][0].as_str().unwrap()),
    ] {
        let delimiter = format!("chrono_{}", hex::encode(Sha256::digest(value.as_bytes())));
        expected.push_str(&format!(
            "cache_0_{name}<<{delimiter}\n{value}\n{delimiter}\n"
        ));
    }
    assert_eq!(fs::read_to_string(&github).unwrap(), expected);
    let again = run(path, &[]);
    assert!(again.status.success(), "{again:?}");
    assert_eq!(again.stdout, first.stdout);
    assert_eq!(
        fs::read_to_string(&github).unwrap(),
        expected.clone() + expected.strip_prefix("prior=1\n").unwrap()
    );
    let mut different = bytes.clone();
    *different.last_mut().unwrap() ^= 1;
    for conflict in [different, bytes[..bytes.len() - 1].to_vec()] {
        fs::write(&target, &conflict).unwrap();
        reject(path, &[], "E_CACHE_OUTPUT: retained plan differs");
        assert_eq!(fs::read(&target).unwrap(), conflict);
    }
    let alias = root.join(".chrono-harness/state/alias");
    symlink("λ", &alias).unwrap();
    reject(
        ".chrono-harness/state/alias/child/plan",
        &[],
        &format!("symlink path is not allowed: {}", alias.display()),
    );
    assert!(!target.parent().unwrap().join("child").exists());
    symlink("λ/plan.json", root.join(".chrono-harness/state/link")).unwrap();
    reject(
        ".chrono-harness/state/link",
        &[],
        "symlink path is not allowed",
    );
    assert_eq!(fs::read(target).unwrap(), &bytes[..bytes.len() - 1]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn stdout_keeps_non_utf8_bytes_and_hashes_the_receipt_environment() {
    let (root, mut config) = fixture();
    let private = "编译 profile";
    config["inputs"]["compiler"] = json!({"kind":"command", "command":{
        "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"), "args":["invalid-encoding"],
        "env":{"CACHE_PRIVATE":private},"timeout_seconds":2,"output_limit_bytes":4096},
        "inherit":[],"result":"stdout"});
    let prepared = plan(root.path(), &config, "check.one").unwrap();
    let input = &prepared["inputs"]["compiler"];
    let observed = &input["observation"];
    assert!(observed.get("file").is_none());
    assert_eq!(observed["stdout_length"], 1);
    assert_eq!(
        observed["stdout_sha256"],
        hex::encode(Sha256::digest([255u8]))
    );
    assert_eq!(
        observed["environment"]["CACHE_PRIVATE"],
        json!({"sha256":hex::encode(Sha256::digest(private.as_bytes())), "length":private.len()})
    );
    assert!(!observed.to_string().contains(private));
    let original = &input["original"];
    let raw = fs::read(root.path().join(original["path"].as_str().unwrap())).unwrap();
    assert_eq!(original["sha256"], hex::encode(Sha256::digest(&raw)));
    let receipt: Value = serde_json::from_slice(&raw).unwrap();
    assert_eq!(receipt["stdout_bytes"], json!([255]));
    assert_eq!(receipt["environment"]["CACHE_PRIVATE"], private);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn rejected_file_probe_reports_its_original_and_lexical_failure() {
    for (mode, arg, expected) in [
        ("echo", "", "expected one absolute file path"),
        ("echo", "relative", "expected one absolute file path"),
        ("echo", "/first\n/second", "expected one absolute file path"),
        ("invalid-encoding", "", "path encoding"),
        ("embedded-nul", "", "expected one absolute file path"),
    ] {
        let (root, mut config) = fixture();
        config["inputs"]["compiler"] = json!({"kind":"command", "command":{
            "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"), "args":[mode,arg],
            "env":{},"timeout_seconds":2,"output_limit_bytes":4096},"inherit":[],"result":"file-path"});
        let error = plan(root.path(), &config, "check.one").unwrap_err();
        assert!(error.contains(expected), "{error}");
        let original = error
            .split("original ")
            .nth(1)
            .unwrap()
            .split_whitespace()
            .next()
            .unwrap();
        assert!(
            root.path().join(original.trim_end_matches(';')).is_file(),
            "{error}"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_probe_binds_actual_selected_compiler_bytes_with_stable_keys() {
    let (root, mut config) = fixture();
    let compiler = root.path().join("compiler");
    config["inputs"]["compiler"] = json!({"kind":"command", "command":{
        "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"),
        "args":["file",compiler],"env":{},"timeout_seconds":2,"output_limit_bytes":4096},
        "inherit":[],"result":"file-path"});
    let first = plan(root.path(), &config, "check.one").unwrap();
    let repeated = plan(root.path(), &config, "check.one").unwrap();
    let mut stable = first.clone();
    let mut stable_repeated = repeated.clone();
    let mut originals = Vec::new();
    for report in [&mut stable, &mut stable_repeated] {
        let original = report["inputs"]["compiler"]
            .as_object_mut()
            .unwrap()
            .remove("original")
            .unwrap();
        let path = original["path"].as_str().unwrap();
        let bytes = fs::read(root.path().join(path)).unwrap();
        assert!(path.starts_with(".chrono-harness/state/cache-probes/attempt-"));
        assert!(path.ends_with("/compiler/process.json"));
        let process: Value = serde_json::from_slice(&bytes).unwrap();
        let observed = &report["inputs"]["compiler"]["observation"];
        assert_eq!(process["exit_code"], observed["exit_code"]);
        assert_eq!(process["sha256"], observed["executable_sha256"]);
        assert_eq!(process["stdout_sha256"], observed["stdout_sha256"]);
        assert_eq!(process["stderr_sha256"], observed["stderr_sha256"]);
        originals.push(process);
    }
    assert_ne!(originals[0]["child_pid"], originals[1]["child_pid"]);
    assert_eq!(
        stable, stable_repeated,
        "distinct invocation originals must not change observed inputs or cache keys"
    );
    fs::write(&compiler, b"compiler-two").unwrap();
    let next = plan(root.path(), &config, "check.one").unwrap();
    assert_ne!(
        first["caches"]["project"]["restore_keys"],
        next["caches"]["project"]["restore_keys"]
    );
    let observed = &first["inputs"]["compiler"]["observation"];
    assert_eq!(observed["exit_code"], 0);
    assert_eq!(observed["file"]["length"], b"compiler-one".len());
    assert!(observed["executable_sha256"].as_str().unwrap().len() == 64);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn named_probe_uses_only_its_declared_path_and_records_the_bound_executable() {
    let (root, mut config) = fixture();
    let tools = root.path().join("tools");
    fs::create_dir(&tools).unwrap();
    let executable = tools.join("registered-probe");
    fs::hard_link(env!("CARGO_BIN_EXE_chrono-cache-test-probe"), &executable).unwrap();
    config["inputs"]["compiler"] = json!({"kind":"command", "command":{
        "program":"registered-probe", "args":["echo","actual compiler"],
        "env":{"PATH":tools},"timeout_seconds":2,"output_limit_bytes":4096},
        "inherit":[],"result":"stdout"});
    check_named_probe(
        config,
        |config| {
            let result = plan(root.path(), &config, "check.one").map(|prepared| {
                let observed = Path::new(
                    prepared["inputs"]["compiler"]["observation"]["executable"]
                        .as_str()
                        .unwrap(),
                );
                (
                    observed.is_absolute(),
                    fs::canonicalize(observed).unwrap() == fs::canonicalize(&executable).unwrap(),
                )
            });
            (config, result)
        },
        |mut config| {
            config["inputs"]["compiler"]["command"]["env"] = json!({});
            config
        },
        |config| {
            let rejected = plan(root.path(), &config, "check.one").is_err();
            (config, rejected)
        },
    )
    .1
    .unwrap();
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn probe_binds_the_first_regular_program_and_records_its_actual_path() {
    let (host, mut config) = fixture();
    let root = fs::canonicalize(host.path()).unwrap();
    let root = root.as_path();
    let mock = env!("CARGO_BIN_EXE_chrono-cache-test-probe");
    fs::create_dir_all(root.join("dir/tool")).unwrap();
    for path in ["first/tool", "last/tool", "tool"] {
        let target = root.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::hard_link(mock, target).unwrap();
    }
    let digest = hex::encode(Sha256::digest(fs::read(mock).unwrap()));
    for (program, path, expected) in [
        ("tool", "dir:first:last", "first/tool"),
        ("tool", "dir::last", "tool"),
        ("tool", "dir:", "tool"),
        ("last/tool", "first", "last/tool"),
    ] {
        config["inputs"]["compiler"] = json!({"kind":"command","command":{
            "program":program,"args":["echo","bound"],"env":{"PATH":path},
            "timeout_seconds":2,"output_limit_bytes":4096},"inherit":[],"result":"stdout"});
        let result = plan(root, &config, "check.one").unwrap();
        let compiler = &result["inputs"]["compiler"];
        let original = root.join(compiler["original"]["path"].as_str().unwrap());
        let read = |file| serde_json::from_slice::<Value>(&fs::read(file).unwrap()).unwrap();
        let invocation = read(original.with_file_name("invocation.json"));
        let process = read(original);
        for selected in [
            &invocation["command"]["program"],
            &process["executable"],
            &compiler["observation"]["executable"],
        ] {
            assert_eq!(selected, &json!(root.join(expected)));
        }
        assert_eq!(invocation["executable_sha256"], digest);
        assert_eq!(process["sha256"], digest);
        assert_eq!(compiler["observation"]["executable_sha256"], digest);
    }
    config["inputs"]["compiler"]["command"]["program"] = json!("dir/tool");
    let error = plan(root, &config, "check.one").unwrap_err();
    assert!(error.contains("executable not found: dir/tool"), "{error}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_and_bounded_probes_retain_original_results_and_stop_planning() {
    for (mode, limit, timeout) in [("exit", 4096, 5), ("sleep", 4096, 1), ("flood", 64, 5)] {
        let (root, mut config) = fixture();
        config["inputs"]["compiler"] = json!({"kind":"command","command":{
            "program":env!("CARGO_BIN_EXE_chrono-cache-test-probe"),"args":[mode],"env":{},
            "timeout_seconds":timeout,"output_limit_bytes":limit},"inherit":[],"result":"stdout"});
        let error = plan(root.path(), &config, "check.one").unwrap_err();
        assert!(error.contains("E_CACHE_PROBE"), "{error}");
        let files = fs::read_dir(root.path().join(".chrono-harness/state/cache-probes"))
            .unwrap()
            .map(|v| v.unwrap().path())
            .collect::<Vec<_>>();
        assert_eq!(files.len(), 1);
        let evidence: Value =
            serde_json::from_slice(&fs::read(files[0].join("compiler/process.json")).unwrap())
                .unwrap();
        assert!(error.contains(files[0].file_name().unwrap().to_str().unwrap()));
        if mode == "exit" {
            assert_eq!(evidence["exit_code"], 7, "{evidence}");
            assert_eq!(evidence["stderr"], "original probe failure\n");
        } else {
            let expected = if mode == "sleep" {
                "process timed out"
            } else {
                "process output limit exceeded"
            };
            assert_eq!(evidence["failure"], expected, "{evidence}");
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_closure_is_minimal_order_independent_and_retains_cycle_edges() {
    let (host, mut config) = fixture();
    let root = host.path();
    config["inputs"]["source"] = json!({"kind":"registered-files",
        "registry":".chrono-harness/FILEMAP.json","node":"app","edges":["compile","build"]});
    let mut registry = json!({"schema_version":2,"project_edges":[
        {"from":"leaf","kind":"build","to":"mid"},
        {"from":"mid","kind":"compile","to":"leaf"},
        {"from":"mid","kind":"compile","to":"app"},
        {"from":"mid","kind":"compile","to":"app"},
        {"from":"app","kind":"compile","to":"app"},
        {"from":"other","kind":"test","to":"leaf"},
        {"from":"other","kind":"compile","to":"other"},
        {"from":"app","kind":"compile","to":"downstream"}],
        "files":[
            {"edges":[{"kind":"compile","to":"other"},{"to":"app"},{"kind":"compile"}]},
            {"path":"missing","edges":[{"kind":"compile","to":"downstream"}]},
            {"path":"source","edges":[{"kind":"build","to":"leaf"},{"kind":"test","to":"app"},
                {"kind":"compile","to":"app"},{"kind":"build","to":"leaf"}]},
            {"path":"leaf.rs","edges":[{"kind":"compile","to":"leaf"}]}]});
    fs::write(root.join("leaf.rs"), b"one").unwrap();
    let read = |registry: &Value| {
        fs::write(
            root.join(".chrono-harness/FILEMAP.json"),
            serde_json::to_vec(registry).unwrap(),
        )
        .unwrap();
        plan(root, &config, "check.one").unwrap()
    };
    let first = read(&registry);
    assert_eq!(
        first["inputs"]["source"]["observation"],
        json!({
            "nodes":["app","leaf","mid"],
            "edges":[["app","compile","app"],["leaf","build","mid"],
                     ["mid","compile","app"],["mid","compile","leaf"]],
            "files":{
                "source":{"sha256":hex::encode(Sha256::digest(b"source-one")),"length":10,
                    "edges":[["build","leaf"],["compile","app"]]},
                "leaf.rs":{"sha256":hex::encode(Sha256::digest(b"one")),"length":3,
                    "edges":[["compile","leaf"]]}
            }
        })
    );
    registry["project_edges"].as_array_mut().unwrap().reverse();
    registry["files"].as_array_mut().unwrap().reverse();
    assert_eq!(first, read(&registry));
    fs::write(root.join("leaf.rs"), b"two").unwrap();
    let changed = read(&registry);
    let cache = &first["caches"]["project"];
    assert_eq!(
        cache["restore_keys"],
        changed["caches"]["project"]["restore_keys"]
    );
    assert_ne!(cache["key"], changed["caches"]["project"]["key"]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_inputs_preserve_first_fault_and_reject_duplicates_and_empty_membership() {
    let (host, mut config) = fixture();
    let root = host.path();
    config["inputs"]["source"] = json!({"kind":"registered-files",
        "registry":".chrono-harness/FILEMAP.json","node":"app","edges":["compile"]});
    let reject = |registry: Value, reason: &str| {
        fs::write(
            root.join(".chrono-harness/FILEMAP.json"),
            serde_json::to_vec(&registry).unwrap(),
        )
        .unwrap();
        assert_eq!(
            plan(root, &config, "check.one").unwrap_err(),
            format!("E_CACHE_INPUT: {reason}")
        );
    };
    reject(
        json!({"schema_version":1}),
        "registered files require FILEMAP v2",
    );
    reject(json!({"schema_version":2}), "project edges missing");
    for (invalid, reason) in [
        (json!({}), "edge kind"),
        (json!({"kind":"excluded"}), "edge source"),
        (json!({"kind":"compile","from":"leaf"}), "edge destination"),
    ] {
        reject(
            json!({"schema_version":2,"project_edges":[invalid,{}]}),
            reason,
        );
    }
    reject(
        json!({"schema_version":2,"project_edges":[]}),
        "files missing",
    );
    let link = json!({"kind":"compile","to":"app"});
    let row = json!({"path":"source","edges":[link]});
    for (files, reason) in [
        (json!([]), "no registered files for app"),
        (
            json!([{"edges":[{"kind":"compile","to":"other"}]}]),
            "no registered files for app",
        ),
        (json!([{}, row]), "file edges missing"),
        (json!([{"edges":[link]},{}]), "file path"),
        (json!([row, row, {}]), "duplicate selected file"),
    ] {
        reject(
            json!({"schema_version":2,"project_edges":[],"files":files}),
            reason,
        );
    }
    fs::create_dir_all(root.join("out/project")).unwrap();
    fs::write(root.join("out/project/member"), b"input").unwrap();
    fs::write(
        root.join(".chrono-harness/FILEMAP.json"),
        serde_json::to_vec(&json!({
            "schema_version":2,"project_edges":[],
            "files":[{"path":"out/project/member","edges":[link]}]
        }))
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_PATH: registered input source is inside a selected cache artifact"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_source_keys_follow_only_explicit_transitive_filemap_edges() {
    let (root, mut config) = fixture();
    config["inputs"]["source"] = json!({"kind":"registered-files","registry":".chrono-harness/FILEMAP.json","node":"project:product","edges":["compile"]});
    let mut registry = json!({"schema_version":2,"project_edges":[
        {"from":"project:dependency","to":"project:product","kind":"compile"},
        {"from":"project:unrelated","to":"project:product","kind":"test-execution"}],
        "files":[
            {"path":"source","edges":[{"kind":"compile","to":"project:product"}]},
            {"path":"dependency","edges":[{"kind":"compile","to":"project:dependency"}]},
            {"path":"unavailable","edges":[{"kind":"compile","to":"project:unrelated"}]}]});
    fs::write(root.path().join("dependency"), b"first dependency").unwrap();
    let invoke = |registry: &Value| {
        fs::write(
            root.path().join(".chrono-harness/FILEMAP.json"),
            serde_json::to_vec(registry).unwrap(),
        )
        .unwrap();
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let binary = Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
        let result = Command::new(binary)
            .args([
                "plan",
                "--host-root",
                root.path().to_str().unwrap(),
                "--config",
                ".chrono-harness/cache.json",
                "--consumer",
                "check.one",
            ])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let first = invoke(&registry);
    assert_eq!(
        first["inputs"]["source"]["observation"]["files"]
            .as_object()
            .unwrap()
            .len(),
        2
    );
    registry["files"][2]["cost"] = json!("unrelated membership update");
    assert_eq!(first, invoke(&registry));
    fs::write(root.path().join("dependency"), b"next dependency").unwrap();
    let changed = invoke(&registry);
    assert_ne!(
        first["caches"]["project"]["key"],
        changed["caches"]["project"]["key"]
    );
    assert_eq!(
        first["caches"]["project"]["restore_keys"],
        changed["caches"]["project"]["restore_keys"]
    );
    registry["project_edges"][0]["kind"] = json!("runtime-input");
    let detached = invoke(&registry);
    assert_eq!(
        detached["inputs"]["source"]["observation"]["files"]
            .as_object()
            .unwrap()
            .len(),
        1
    );
    assert_ne!(
        changed["caches"]["project"]["key"],
        detached["caches"]["project"]["key"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn primary_checkout_transport_refuses_linked_worktrees_before_restoration() {
    let (root, mut config) = fixture();
    config["require_primary_checkout"] = json!(true);
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("E_CACHE_OWNERSHIP")
    );
    // Ownership consumes physical metadata only. Model those inputs directly;
    // no Git executable, repository initialization, commit or worktree is needed.
    fs::create_dir(root.path().join(".git")).unwrap();
    assert!(plan(root.path(), &config, "check.one").is_ok());
    let linked = tempfile::tempdir().unwrap();
    fs::write(linked.path().join(".git"), b"gitdir: fixture-metadata\n").unwrap();
    assert!(
        plan(linked.path(), &config, "check.one")
            .unwrap_err()
            .contains("E_CACHE_OWNERSHIP")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn json_value_inputs_bind_selected_semantics_and_retain_whole_file_provenance() {
    let (root, mut config) = fixture();
    config["inputs"]["profile"] =
        json!({"kind":"json-value","path":"settings.json","pointer":"/build"});
    let settings = root.path().join("settings.json");
    fs::write(
        &settings,
        br#"{"build":{"flags":["-g"],"incremental":true},"units":["one"]}"#,
    )
    .unwrap();
    let first = plan(root.path(), &config, "check.one").unwrap();
    fs::write(
        &settings,
        br#"{ "units": ["two"], "build": {"incremental":true,"flags":["-g"]} }"#,
    )
    .unwrap();
    let unrelated = plan(root.path(), &config, "check.one").unwrap();
    assert_eq!(first["caches"], unrelated["caches"]);
    assert_eq!(
        first["inputs"]["profile"]["observation"],
        unrelated["inputs"]["profile"]["observation"]
    );
    assert_ne!(
        first["inputs"]["profile"]["source_file"],
        unrelated["inputs"]["profile"]["source_file"]
    );
    fs::write(&settings, br#"{"build":null}"#).unwrap();
    assert_ne!(
        first["caches"],
        plan(root.path(), &config, "check.one").unwrap()["caches"]
    );
    fs::write(&settings, b"{}").unwrap();
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("missing JSON value settings.json#/build")
    );
    fs::write(&settings, b"invalid JSON").unwrap();
    assert!(plan(root.path(), &config, "check.one").is_err());
    fs::write(&settings, br#"{"a/b":{"~c":["selected"]}}"#).unwrap();
    config["inputs"]["profile"]["pointer"] = json!("/a~1b/~0c/0");
    assert!(plan(root.path(), &config, "check.one").is_ok());
    for pointer in ["build", "/a~2b", "/a~"] {
        config["inputs"]["profile"]["pointer"] = json!(pointer);
        assert!(
            plan(root.path(), &config, "check.one")
                .unwrap_err()
                .contains("RFC 6901")
        );
    }
    config["inputs"]["profile"]["pointer"] = json!("");
    assert!(plan(root.path(), &config, "check.one").is_ok());
    fs::create_dir_all(root.path().join("out/project")).unwrap();
    fs::copy(&settings, root.path().join("out/project/settings.json")).unwrap();
    config["inputs"]["profile"]["path"] = json!("out/project/settings.json");
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("inside a selected cache artifact")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_producer_mock_preserves_source_refresh_and_compatible_domain() {
    let (root, _) = fixture();
    let action = json!({"operation":"test.cache-tests","tool":"cargo","argv":["test","--locked","--manifest-path","crates/cache-tests/Cargo.toml","--","--test-threads=2"]});
    let registry = json!({"projects":[{"id":"cache-tests","actions":{"execute":action}}]});
    fs::write(
        root.path().join(".chrono-harness/projects.json"),
        serde_json::to_vec(&registry).unwrap(),
    )
    .unwrap();
    let mut config = json!({
        "schema":"chrono-cache/v2", "namespace":"fixture", "artifact_registry":".chrono-harness/artifacts.json",
        "artifacts":{"target":{"owner":"cache-tests","path":"crates/cache-tests/target/"}},
        "inputs":{"producer":{"kind":"json-value","path":".chrono-harness/projects.json","pointer":"/projects/0/actions/execute"}},
        "consumer_operations":{"check.unit_cache":[{"registry":".chrono-harness/projects.json","pointer":"/projects/0/actions/execute/operation"}]},
        "caches":{"check.cache-tests":{"owner":"cache-tests","producer":"test.cache-tests","consumers":["check.unit_cache"],
            "artifacts":["target"],"compatibility_inputs":["producer","cache-tests.manifest","cache-tests.lock","rustc.version"],
            "source_inputs":["cache-tests.sources"],"restore":"compatible","refresh_sources":true}}
    });
    register_artifacts(root.path(), &config);
    fs::create_dir_all(root.path().join(".git")).unwrap();
    config["require_primary_checkout"] = json!(true);
    config["recover_failed_restores"] = json!(true);
    config["recover_unconfirmed_restores"] = json!(true);
    config["caches"]["check.cache-tests"]["refresh_sources"] = json!(true);
    let project = root.path().join("crates/cache-tests");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("Cargo.toml"), "[package]\nname = \"cache-compiler-acceptance\"\nversion = \"0.1.0\"\nedition = \"2024\"\n").unwrap();
    fs::write(
        project.join("Cargo.lock"),
        "version = 4\n[[package]]\nname = \"cache-compiler-acceptance\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::create_dir_all(project.join("tests")).unwrap();
    fs::write(
        project.join("tests/cli.rs"),
        "#[test]\nfn cli() { assert!(std::process::Command::new(env!(\"CARGO_BIN_EXE_cache-compiler-acceptance\")).status().unwrap().success()); }\n",
    )
    .unwrap();
    for (id, path) in [
        ("cache-tests.manifest", "crates/cache-tests/Cargo.toml"),
        ("cache-tests.lock", "crates/cache-tests/Cargo.lock"),
        ("cache-tests.sources", "crates/cache-tests/src/main.rs"),
    ] {
        config["inputs"][id] = json!({"kind":"file","path":path,"presence":"present"});
    }
    config["inputs"]["rustc.version"] = json!({"kind":"literal","value":"mock rustc version"});
    let registrations: Value = serde_json::from_slice(
        &fs::read(root.path().join(".chrono-harness/projects.json")).unwrap(),
    )
    .unwrap();
    let owner = registrations["projects"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["id"] == "cache-tests")
        .unwrap();
    let action = &owner["actions"]["execute"];
    let argv: Vec<String> = serde_json::from_value(action["argv"].clone()).unwrap();
    let build = || {
        assert_eq!(action["tool"], "cargo");
        let result = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-probe"))
            .arg("cargo")
            .args(&argv)
            .current_dir(root.path())
            .env("CARGO_INCREMENTAL", "1")
            .output()
            .unwrap();
        fs::write(root.path().join("compiler-stdout"), &result.stdout).unwrap();
        fs::write(root.path().join("compiler-stderr"), &result.stderr).unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        fs::read(project.join("target/debug/mock-output")).unwrap()
    };
    fs::write(
        project.join("src/main.rs"),
        "fn main() { println!(\"original\"); }\n",
    )
    .unwrap();
    let before = plan(root.path(), &config, "check.unit_cache").unwrap();
    assert_eq!(build(), b"original\n");
    let incremental = project.join("target/debug/incremental/retained-input");
    fs::write(&incremental, b"retain incremental state").unwrap();
    fs::write(
        project.join("src/main.rs"),
        "fn main() { println!(\"candidate-output\"); }\n",
    )
    .unwrap();
    // Model a restored output newer than changed source. This tests timestamp
    // refresh and the command boundary; it does not execute Cargo's shortcut.
    fs::File::open(project.join("src/main.rs"))
        .unwrap()
        .set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(1))
        .unwrap();
    let after = plan(root.path(), &config, "check.unit_cache").unwrap();
    assert_ne!(
        before["caches"]["check.cache-tests"]["key"],
        after["caches"]["check.cache-tests"]["key"]
    );
    assert_eq!(
        before["caches"]["check.cache-tests"]["restore_keys"],
        after["caches"]["check.cache-tests"]["restore_keys"]
    );
    fs::create_dir_all(root.path().join(".chrono-harness/state/restore")).unwrap();
    for (path, value) in [
        (".chrono-harness/cache.json", &config),
        (".chrono-harness/state/restore/plan.json", &after),
    ] {
        fs::write(root.path().join(path), serde_json::to_vec(value).unwrap()).unwrap();
    }
    let steps: serde_json::Map<String, Value> = after["caches"]
        .as_object()
        .unwrap()
        .keys()
        .enumerate()
        .map(|(index, id)| {
            let restore = if id == "check.cache-tests" {
                json!({"outcome":"success","outputs":{"cache-matched-key":before["caches"][id]["key"]}})
            } else {
                json!({"outcome":"skipped"})
            };
            (format!("cache_{index}_restore"), restore)
        })
        .collect();
    let restored = recovery::recover(root.path(), &json!(steps));
    assert!(
        restored.status.success(),
        "{}",
        String::from_utf8_lossy(&restored.stderr)
    );
    assert_eq!(build(), b"candidate-output\n");
    assert_eq!(fs::read(incremental).unwrap(), b"retain incremental state");
    assert!(
        fs::read_dir(project.join("target/debug/incremental"))
            .unwrap()
            .next()
            .is_some()
    );
    let mut incompatible = registrations;
    incompatible["projects"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|p| p["id"] == "cache-tests")
        .unwrap()["actions"]["execute"]["argv"]
        .as_array_mut()
        .unwrap()
        .push(json!("--release"));
    fs::write(
        root.path().join(".chrono-harness/projects.json"),
        serde_json::to_vec(&incompatible).unwrap(),
    )
    .unwrap();
    let incompatible = plan(root.path(), &config, "check.unit_cache").unwrap();
    assert_ne!(
        after["caches"]["check.cache-tests"]["restore_keys"],
        incompatible["caches"]["check.cache-tests"]["restore_keys"]
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn invalid_native_argument_in_an_unadopted_host_retains_its_original_bytes() {
    use std::os::unix::ffi::OsStringExt;
    let host = tempfile::tempdir().unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
        .current_dir(host.path())
        .env_clear()
        .arg("plan")
        .arg(std::ffi::OsString::from_vec(vec![201, 255]))
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(2));
    assert!(run.stdout.is_empty());
    let diag: serde_json::Value = serde_json::from_slice(&run.stderr).unwrap();
    assert_eq!(diag["error"]["code"], "E_USAGE");
    assert_eq!(diag["error"]["context"]["argv_index"], 2);
    assert_eq!(diag["error"]["context"]["argument_index"], 1);
    assert_eq!(
        diag["error"]["context"]["argument_bytes"],
        serde_json::json!([201, 255])
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn archive_and_record_transfers_bind_both_directions_before_use() {
    use chrono_bulk::{Exchange, MAX_BYTES, RECEIPT_PREFIX};
    use std::io::Write;
    use std::process::Stdio;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let call = |args: [&str; 5], body: &[u8], request: u64, response: u64, fault: &str| {
        let start = std::time::Instant::now();
        let limit = if fault == "response" { 1 } else { MAX_BYTES };
        let operation = if fault == "operation" {
            "install-groups"
        } else {
            args[0]
        };
        let link = Exchange::new(operation, body, request, response, MAX_BYTES, limit).unwrap();
        let mut env = std::collections::BTreeMap::new();
        link.configure(&mut env);
        let offer: Value = serde_json::from_str(&env[chrono_bulk::ENV]).unwrap();
        let directory = Path::new(offer["directory"].as_str().unwrap());
        let input = link.input(body);
        let via_file = body.len() >= 67_108_864 || body.len() as u64 > request;
        assert_eq!(input.len(), if via_file { 80 } else { body.len() });
        if fault == "offer" {
            env.insert(chrono_bulk::ENV.into(), "{}".into());
        }
        if matches!(fault, "truncated" | "missing" | "replaced") {
            let source = fs::read_dir(directory)
                .unwrap()
                .next()
                .unwrap()
                .unwrap()
                .path();
            match fault {
                "missing" => fs::remove_file(source).unwrap(),
                "replaced" => {
                    fs::rename(&source, directory.join("old")).unwrap();
                    fs::write(&source, body).unwrap();
                }
                _ => fs::write(source, b"{}").unwrap(),
            }
        }
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(args)
            .envs(env)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let sent = input.len();
        let out = child.wait_with_output().unwrap();
        if !fault.is_empty() {
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty());
            let reason = String::from_utf8_lossy(&out.stderr);
            assert!(
                reason.contains(match fault {
                    "operation" => "bulk operation mismatch",
                    "response" => "bulk payload exceeds negotiated limit",
                    _ => "bulk",
                }),
                "{reason}"
            );
            drop(link);
            assert!(!directory.exists());
            return Value::Null;
        }
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        let received = out.stdout.len();
        let marker = out.stdout.starts_with(RECEIPT_PREFIX);
        let files = fs::read_dir(directory)
            .unwrap()
            .map(|f| f.unwrap().metadata().unwrap().len())
            .sum::<u64>();
        let bytes = link.finish(out.stdout).unwrap();
        assert_eq!(marker, bytes.len() as u64 > response);
        assert_eq!(
            files,
            u64::from(via_file) * body.len() as u64 + u64::from(marker) * bytes.len() as u64
        );
        assert!(!directory.exists());
        eprintln!(
            "{} {}/{} B, pipe {sent}/{received} B, files {files} B, {:?}",
            args[0],
            body.len(),
            bytes.len(),
            start.elapsed()
        );
        serde_json::from_slice(&bytes).unwrap()
    };
    fs::write(root.join("a"), b"one").unwrap();
    let groups = json!([{"id":"bundle","paths":["a"]}]);
    let pack = ["pack-files", "--host-root", ".", "--output", "save.tgz"];
    let body = serde_json::to_vec(&json!({"fingerprint":"a".repeat(64),"manifest_path":"index.json","manifest":"{}","groups":groups})).unwrap();
    fs::write(root.join("save.tgz"), b"previous").unwrap();
    for failure in ["offer", "operation", "truncated", "missing", "replaced"] {
        call(pack, &body, 80, 80, failure);
        assert_eq!(fs::read(root.join("save.tgz")).unwrap(), b"previous");
    }
    let receipt = call(pack, &body, body.len() as u64, 4096, "");
    assert_eq!(
        receipt["sha256"],
        hex::encode(Sha256::digest(fs::read(root.join("save.tgz")).unwrap()))
    );
    for (req, rep) in [(80, 4096), (4096, 80), (80, 80)] {
        assert_eq!(receipt, call(pack, &body, req, rep, ""));
    }
    // A failed reply cannot roll back a published archive or justify a second pack.
    fs::remove_file(root.join("save.tgz")).unwrap();
    call(pack, &body, 80, 80, "response");
    assert_eq!(
        receipt["sha256"],
        hex::encode(Sha256::digest(fs::read(root.join("save.tgz")).unwrap()))
    );
    let unpack = [
        "unpack-files",
        "--archive",
        "save.tgz",
        "--output",
        "restored",
    ];
    let id = json!({"bytes":receipt["bytes"],"sha256":receipt["sha256"],"manifest_path":"index.json","manifest_max_bytes":2});
    assert_eq!(
        call(unpack, &serde_json::to_vec(&id).unwrap(), 80, 80, "")["members"],
        2
    );
    fs::create_dir(root.join("live")).unwrap();
    let mut installation = serde_json::to_vec(&json!({"groups":groups})).unwrap();
    installation.resize(100, b' ');
    let install = [
        "install-groups",
        "--stage",
        "restored",
        "--host-root",
        "live",
    ];
    assert_eq!(call(install, &installation, 80, 80, "")["installed"], 1);
    assert_eq!(fs::read(root.join("live/a")).unwrap(), b"one");
    fs::create_dir(root.join("private")).unwrap();
    let stage = [
        "stage-records",
        "--host-root",
        ".",
        "--stage-parent",
        "private",
    ];
    let mut spec =
        json!({"records":[{"path":"a"}],"max_record_bytes":3,"max_bytes":3,"max_records":1});
    let data = serde_json::to_vec(&spec).unwrap();
    call(stage, &data, 80, 80, "response");
    assert_eq!(fs::read_dir(root.join("private")).unwrap().count(), 0);
    assert_eq!(call(stage, &data, 80, 80, "")["records"], 1);
    let combine = [
        "combine-record-batches",
        "--host-root",
        ".",
        "--stage-parent",
        "private",
    ];
    let batches =
        json!({"batches":[[{"path":"a"}]],"max_record_bytes":3,"max_bytes":3,"max_records":1});
    assert_eq!(
        call(combine, &serde_json::to_vec(&batches).unwrap(), 80, 80, "")["first_seen"],
        json!([{"name":"a","kept":true}])
    );
    let mut writer = rawzip::ZipArchiveWriter::new(Vec::new());
    write_zip_record(writer.new_file("a"), b"one");
    fs::write(root.join("records.zip"), writer.finish().unwrap()).unwrap();
    let zip = [
        "unpack-zip-records",
        "--archive",
        "records.zip",
        "--stage-parent",
        "private",
    ];
    let limits =
        json!({"max_archive_bytes":2048,"max_records":1,"max_record_bytes":3,"max_bytes":3});
    assert_eq!(
        call(zip, &serde_json::to_vec(&limits).unwrap(), 80, 80, "")["names"],
        json!(["a"])
    );
    spec["records"] = json!([]);
    let mut large = serde_json::to_vec(&spec).unwrap();
    for length in [67_108_863, 67_108_864, 67_108_865] {
        large.resize(length, b' ');
        assert_eq!(
            call(stage, &large, 67_108_864, 80, ""),
            json!({"bytes":0,"records":0,"path":null})
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn archive_arguments_are_checked_before_stdin_and_publication() {
    for (command, flag) in [("pack-files", "--host-root"), ("unpack-files", "--archive")] {
        for args in [
            &[][..],
            &["--wrong", "source", "--output", "target"],
            &[flag, "source", "--wrong", "target"],
            &[flag, "source", "--output", "target", "extra"],
        ] {
            let result = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
                .arg(command)
                .args(args)
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(2), "{result:?}");
            assert!(result.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&result.stderr)
                    .contains(&format!("expected {command} {flag}")),
                "{result:?}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn grouped_archive_is_readable_and_failed_updates_preserve_it() {
    use std::io::Write;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::process::Stdio;

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("nested")).unwrap();
    let contents: Vec<u8> = (0..1_000_003).map(|n| (n % 251) as u8).collect();
    fs::write(root.join("nested/alpha"), &contents).unwrap();
    fs::set_permissions(root.join("nested/alpha"), fs::Permissions::from_mode(0o751)).unwrap();
    fs::write(root.join("beta"), b"small").unwrap();
    let dest = root.join("archive.tgz");
    let request = json!({
        "fingerprint": "a".repeat(64), "manifest_path": "index.json", "manifest": "{\"v\":1}",
        "groups": [{"id":"first","paths":["nested/alpha"]},{"id":"second","paths":["beta"]}]
    });
    let pack = |value: &Value| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .arg("pack-files")
            .arg("--host-root")
            .arg(root)
            .arg("--output")
            .arg(&dest)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(&serde_json::to_vec(value).unwrap())
            .unwrap();
        child.wait_with_output().unwrap()
    };
    let result = pack(&request);
    assert!(result.status.success(), "{result:?}");
    let receipt: Value = serde_json::from_slice(&result.stdout).unwrap();
    let first = fs::read(&dest).unwrap();
    assert_eq!(receipt["bytes"], first.len());
    assert_eq!(receipt["sha256"], hex::encode(Sha256::digest(&first)));
    assert!(receipt["group_sizes"]["first"].as_u64().unwrap() > 0);
    assert!(receipt["group_sizes"]["second"].as_u64().unwrap() > 0);
    assert_eq!(&first[4..8], &[0; 4]); // deterministic gzip mtime
    assert_eq!(&first[10..74], &[b'a'; 64]);
    assert_eq!(first[74], 0);
    let staged = root.join("reader-output");
    let unpack = |value: &Value| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .arg("unpack-files")
            .arg("--archive")
            .arg(&dest)
            .arg("--output")
            .arg(&staged)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(&serde_json::to_vec(value).unwrap())
            .unwrap();
        child.wait_with_output().unwrap()
    };
    let identity = json!({"bytes": receipt["bytes"], "sha256": receipt["sha256"],
        "manifest_path":"index.json", "manifest_max_bytes":7});
    for (key, wrong) in [
        ("bytes", json!(0)),
        ("sha256", json!("0".repeat(64))),
        ("manifest_path", json!("missing.json")),
        ("manifest_max_bytes", json!(6)),
    ] {
        let mut bad = identity.clone();
        bad[key] = wrong;
        assert_eq!(unpack(&bad).status.code(), Some(2));
        assert!(!staged.exists());
    }
    // A valid digest for a damaged trailer must not publish a partially staged tree.
    let before = fs::read_dir(root).unwrap().count();
    let mut damaged = first.clone();
    let crc = damaged.len() - 8;
    damaged[crc] ^= 1;
    fs::write(&dest, &damaged).unwrap();
    let mut matching = identity.clone();
    matching["sha256"] = json!(hex::encode(Sha256::digest(&damaged)));
    let bad_footer = unpack(&matching);
    assert_eq!(bad_footer.status.code(), Some(2), "{bad_footer:?}");
    assert!(bad_footer.stdout.is_empty());
    assert!(!staged.exists());
    assert_eq!(fs::read_dir(root).unwrap().count(), before);
    fs::write(&dest, &first).unwrap();
    let accepted = unpack(&identity);
    assert!(accepted.status.success(), "{accepted:?}");
    let restored: Value = serde_json::from_slice(&accepted.stdout).unwrap();
    assert_eq!(restored["members"], 3);
    assert_eq!(fs::read(staged.join("nested/alpha")).unwrap(), contents);
    assert_eq!(
        fs::metadata(staged.join("nested/alpha"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o751
    );
    assert_eq!(fs::read(staged.join("index.json")).unwrap(), br#"{"v":1}"#);
    fs::write(staged.join("beta"), b"already installed").unwrap();
    assert_eq!(unpack(&identity).status.code(), Some(2));
    assert_eq!(fs::read(staged.join("beta")).unwrap(), b"already installed");
    let listing = Command::new("tar").arg("-tzf").arg(&dest).output().unwrap();
    assert!(listing.status.success(), "{listing:?}");
    assert_eq!(listing.stdout, b"index.json\nnested/alpha\nbeta\n");
    let extracted = temp.path().join("unpacked");
    fs::create_dir(&extracted).unwrap();
    assert!(
        Command::new("tar")
            .args(["-xzpf"])
            .arg(&dest)
            .arg("-C")
            .arg(&extracted)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(extracted.join("nested/alpha")).unwrap(), contents);
    assert_eq!(
        fs::metadata(extracted.join("nested/alpha"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o751
    );
    assert_eq!(
        fs::read(extracted.join("index.json")).unwrap(),
        b"{\"v\":1}"
    );
    assert_eq!(pack(&request).stdout, result.stdout);
    assert_eq!(fs::read(&dest).unwrap(), first);

    let entries = fs::read_dir(root).unwrap().count();
    let mut bad_header = request.clone();
    bad_header["fingerprint"] = json!("F".repeat(64));
    bad_header["manifest_path"] = json!("../wrong");
    let rejected = pack(&bad_header);
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("lowercase SHA-256 fingerprint"));
    assert_eq!(fs::read(&dest).unwrap(), first);
    for (groups, expected) in [
        (json!([]), "empty cache archive"),
        (
            json!([{"id":"","paths":["missing"]}]),
            "empty or duplicate group id",
        ),
        (
            json!([{"id":"a","paths":["missing"]},{"id":"a","paths":["beta"]}]),
            "empty or duplicate group id",
        ),
        (
            json!([{"id":"a","paths":["nested/./alpha","index.json"]}]),
            "non-canonical archive path",
        ),
        (
            json!([{"id":"a","paths":["nested//alpha"]}]),
            "non-canonical archive path",
        ),
        (
            json!([{"id":"a","paths":["nested/"]}]),
            "non-canonical archive path",
        ),
        (
            json!([{"id":"a","paths":["beta","beta","missing"]}]),
            "duplicate archive entry: beta",
        ),
        (
            json!([{"id":"a","paths":["beta/child","beta"]}]),
            "regular archive entry is also a directory: beta/child",
        ),
        (
            json!([{"id":"a","paths":["beta","nested"]},{"id":"b","paths":["missing"]}]),
            "expected regular cache file: nested",
        ),
    ] {
        let mut bad = request.clone();
        bad["groups"] = groups;
        let failed = pack(&bad);
        assert_eq!(failed.status.code(), Some(2), "{failed:?}");
        assert!(failed.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&failed.stderr).contains(expected),
            "{failed:?}"
        );
        assert_eq!(fs::read(&dest).unwrap(), first);
        assert_eq!(fs::read_dir(root).unwrap().count(), entries);
    }
    let mut conflicting = request.clone();
    conflicting["manifest_path"] = json!("nested");
    assert!(!pack(&conflicting).status.success());
    assert_eq!(fs::read(&dest).unwrap(), first);
    symlink(root.join("nested"), root.join("linked")).unwrap();
    symlink(root.join("beta"), root.join("linked-file")).unwrap();
    for invalid in [
        "missing",
        "../beta",
        "nested/alpha",
        "index.json",
        "linked/alpha",
        "linked-file",
        "nested",
    ] {
        let mut bad = request.clone();
        bad["groups"][1]["paths"] = json!([invalid]);
        let failed = pack(&bad);
        assert!(
            !failed.status.success() && failed.stdout.is_empty(),
            "{invalid}: {failed:?}"
        );
        assert_eq!(fs::read(&dest).unwrap(), first);
    }
}

#[cfg(not(verus_keep_ghost))]
fn install_cli(stage: &Path, live: &Path, request: &Value) -> std::process::Output {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
        .arg("install-groups")
        .arg("--stage")
        .arg(stage)
        .arg("--host-root")
        .arg(live)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(request).unwrap())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installation_rolls_back_earlier_links_and_only_its_own_directories() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    use std::time::{Duration, UNIX_EPOCH};

    let temp = tempfile::tempdir().unwrap();
    let stage = temp.path().join("stage");
    let live = temp.path().join("live");
    let owned = live.join("kept");
    let blocked = live.join("locked");
    fs::create_dir_all(&owned).unwrap();
    fs::create_dir(&blocked).unwrap();
    fs::create_dir_all(stage.join("kept/new/deep")).unwrap();
    fs::create_dir(stage.join("locked")).unwrap();
    fs::write(owned.join("local"), b"keep").unwrap();
    let paths = ["kept/new/deep/a", "kept/new/b", "top", "locked/last"];
    for path in paths {
        fs::write(stage.join(path), path).unwrap();
    }
    let request = json!({"groups":[
        {"id":"first", "paths":&paths[..3]},
        {"id":"second", "paths":[paths[3]]}
    ]});

    // Distinguish rollback from a preflight rejection: creating and then
    // removing kept/new must update the existing parent's old timestamp.
    let old = UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    let parent = fs::File::open(&owned).unwrap();
    parent
        .set_times(fs::FileTimes::new().set_modified(old))
        .unwrap();
    let before = parent.metadata().unwrap();
    assert_eq!(before.modified().unwrap(), old);
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o555)).unwrap();
    let failed = install_cli(&stage, &live, &request);
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert!(failed.stdout.is_empty());
    let error = String::from_utf8_lossy(&failed.stderr);
    assert!(error.contains("Permission denied"), "{error}");
    assert!(!error.contains("cache installation rollback"), "{error}");
    let after = fs::metadata(&owned).unwrap();
    assert_eq!((before.dev(), before.ino()), (after.dev(), after.ino()));
    assert_ne!(after.modified().unwrap(), old);
    assert_eq!(fs::read(owned.join("local")).unwrap(), b"keep");
    assert!(!owned.join("new").exists());
    assert_eq!(fs::read_dir(&live).unwrap().count(), 2);
    for path in paths {
        assert!(!live.join(path).exists());
        assert_eq!(fs::read(stage.join(path)).unwrap(), path.as_bytes());
        assert_eq!(fs::metadata(stage.join(path)).unwrap().nlink(), 1);
    }

    let retry = install_cli(&stage, &live, &request);
    assert!(retry.status.success(), "{retry:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&retry.stdout).unwrap(),
        json!({"restored":["first","second"], "installed":4})
    );
    for path in paths {
        let src = fs::metadata(stage.join(path)).unwrap();
        let dst = fs::metadata(live.join(path)).unwrap();
        assert_eq!((src.dev(), src.ino()), (dst.dev(), dst.ino()));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn install_checks_all_members_before_linking_and_never_follows_live_links() {
    use std::os::unix::fs::symlink;

    let temp = tempfile::tempdir().unwrap();
    let stage = temp.path().join("stage");
    let live = temp.path().join("live");
    let outside = temp.path().join("outside");
    fs::create_dir_all(stage.join("parent")).unwrap();
    fs::create_dir_all(live.join("folder")).unwrap();
    fs::create_dir(&outside).unwrap();
    fs::write(live.join("same-size"), b"old").unwrap();
    for name in [
        "top",
        "same-size",
        "sibling",
        "folder",
        "leaf",
        "parent/new",
    ] {
        fs::write(stage.join(name), b"new").unwrap();
    }
    symlink(&outside, live.join("parent")).unwrap();
    symlink(live.join("same-size"), live.join("leaf")).unwrap();
    symlink(&live, temp.path().join("live-link")).unwrap();
    symlink(&stage, temp.path().join("stage-link")).unwrap();

    let first = json!({"id":"usable","paths":["top"]});
    let ordinary = json!({"groups":[first]});
    for (source, target) in [
        (temp.path().join("stage-link"), live.clone()),
        (stage.clone(), temp.path().join("live-link")),
    ] {
        let out = install_cli(&source, &target, &ordinary);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty() && !live.join("top").exists());
    }
    for (bad, error) in [
        (
            json!({"id":"", "paths":["sibling"]}),
            "empty group or duplicate group id",
        ),
        (
            json!({"id":"b","paths":[]}),
            "empty group or duplicate group id",
        ),
        (
            json!({"id":"usable","paths":["missing"]}),
            "empty group or duplicate group id",
        ),
        (
            json!({"id":"b","paths":["top","missing"]}),
            "duplicate staged file: top",
        ),
        (
            json!({"id":"b","paths":["same-size","leaf","missing"]}),
            "linked cache entry: leaf",
        ),
    ] {
        let out = install_cli(&stage, &live, &json!({"groups":[first,bad]}));
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(error),
            "{out:?}"
        );
        assert!(!live.join("top").exists());
        assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);
    }
    let parent = install_cli(
        &stage,
        &live,
        &json!({"groups":[
            first, {"id":"through-link","paths":["parent/new"]}
        ]}),
    );
    assert_eq!(parent.status.code(), Some(2), "{parent:?}");
    assert!(parent.stdout.is_empty() && !parent.stderr.is_empty());
    assert!(live.join("parent").is_symlink());
    assert!(!live.join("top").exists());
    assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);

    let installed = install_cli(
        &stage,
        &live,
        &json!({"groups":[
            {"id":"collision","paths":["sibling","same-size"]},
            {"id":"wrong-kind","paths":["folder"]},
            first,
        ]}),
    );
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&installed.stdout).unwrap(),
        json!({"restored":["usable"],"installed":1})
    );
    assert_eq!(fs::read(live.join("same-size")).unwrap(), b"old");
    assert_eq!(fs::read(live.join("top")).unwrap(), b"new");
    assert!(!live.join("sibling").exists());
    assert!(live.join("folder").is_dir());
    assert!(live.join("leaf").is_symlink());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installing_groups_keeps_conflicts_and_completes_compatible_siblings() {
    let temp = tempfile::tempdir().unwrap();
    let stage = temp.path().join("staged");
    let live = temp.path().join("live");
    fs::create_dir_all(stage.join("nested")).unwrap();
    fs::create_dir(&live).unwrap();
    for name in ["a", "a.hash", "b", "nested/b.hash", "c"] {
        fs::write(stage.join(name), name).unwrap();
    }
    fs::write(live.join("a"), "local artifact").unwrap();
    fs::write(live.join("b"), "b").unwrap();
    let request = json!({"groups":[
        {"id":"A","paths":["a","a.hash"]},
        {"id":"B","paths":["b","nested/b.hash"]},
        {"id":"C","paths":["c"]}
    ]});
    let run = |request: &Value| install_cli(&stage, &live, request);
    for invalid in [
        json!({"id":"missing","paths":["absent"]}),
        json!({"id":"duplicate","paths":["b"]}),
    ] {
        let mut bad = request.clone();
        bad["groups"].as_array_mut().unwrap().push(invalid);
        assert_eq!(run(&bad).status.code(), Some(2));
        assert!(!live.join("nested").exists() && !live.join("c").exists());
    }
    for count in [2, 0] {
        let output = run(&request);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
            json!({"restored":["B","C"],"installed":count})
        );
        assert_eq!(fs::read(live.join("a")).unwrap(), b"local artifact");
        assert_eq!(
            fs::read(live.join("nested/b.hash")).unwrap(),
            b"nested/b.hash"
        );
        assert!(!live.join("a.hash").exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installing_groups_try_lock_refuses_contention_and_retries() {
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    let temp = tempfile::tempdir().unwrap();
    let stage = temp.path().join("staged");
    let live = temp.path().join("live");
    fs::create_dir_all(stage.join("nested")).unwrap();
    fs::create_dir(&live).unwrap();
    fs::write(stage.join("nested/artifact"), b"staged artifact").unwrap();
    fs::write(live.join("local"), b"live artifact").unwrap();
    let request = json!({"groups":[{"id":"A","paths":["nested/artifact"]}]});
    let start = |args: &[&str]| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .current_dir(temp.path())
            .arg("install-groups")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), &request).unwrap();
        child
    };
    for args in [
        &["--try-lock", "--stage", "staged", "--host-root", "live"][..],
        &["--stage", "staged", "--try-lock", "--host-root", "live"],
        &[
            "--stage",
            "staged",
            "--host-root",
            "live",
            "--try-lock",
            "--try-lock",
        ],
        &[
            "--stage",
            "staged",
            "--host-root",
            "live",
            "--try-lock=true",
        ],
    ] {
        let output = start(args).wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?}: {output:?}");
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("expected install-groups"));
    }

    let lock = fs::File::open(&live).unwrap();
    lock.try_lock().unwrap();
    let args = ["--stage", "staged", "--host-root", "live", "--try-lock"];
    let child = start(&args);
    let (done, completed) = mpsc::channel();
    let waiter = thread::spawn(move || {
        let output = child.wait_with_output();
        done.send(()).unwrap();
        output
    });
    if completed.recv_timeout(Duration::from_secs(5)).is_err() {
        drop(lock);
        panic!(
            "install-groups waited for the lock: {:?}",
            waiter.join().unwrap()
        );
    }
    let refused = waiter.join().unwrap().unwrap();
    assert_eq!(refused.status.code(), Some(2), "{refused:?}");
    assert!(refused.stdout.is_empty());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("cache installation lock is held"));
    assert_eq!(fs::read_dir(&live).unwrap().count(), 1);
    assert_eq!(fs::read(live.join("local")).unwrap(), b"live artifact");
    assert_eq!(
        fs::read(stage.join("nested/artifact")).unwrap(),
        b"staged artifact"
    );

    drop(lock);
    let installed = start(&args).wait_with_output().unwrap();
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&installed.stdout).unwrap(),
        json!({"restored":["A"],"installed":1})
    );
    assert_eq!(
        fs::read(live.join("nested/artifact")).unwrap(),
        b"staged artifact"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn staged_records_remember_conflicts_and_enforce_snapshot_limits() {
    use std::os::unix::fs::symlink;
    use std::process::{Command, Stdio};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let parent = root.join("uploads");
    fs::create_dir(&parent).unwrap();
    for dir in ["first", "second", "third"] {
        fs::create_dir(root.join(dir)).unwrap();
    }
    for (path, data) in [
        ("first/a", "one"),
        ("second/a", "other"),
        ("third/a", "one"),
        ("first/b", "ok"),
        ("second/b", "ok"),
    ] {
        fs::write(root.join(path), data).unwrap();
    }
    symlink(root.join("first/b"), root.join("bad-link")).unwrap();
    let run = |records: Vec<Value>, max: u64, count: u64| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
        let mut child = cmd
            .args(["stage-records", "--host-root"])
            .arg(root)
            .arg("--stage-parent")
            .arg(&parent)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let input = json!({
            "records": records, "max_records": count, "max_bytes": max, "max_record_bytes": 6
        });
        serde_json::to_writer(child.stdin.take().unwrap(), &input).unwrap();
        child.wait_with_output().unwrap()
    };
    let record = |path: &str| json!({"path":path});
    let outcome = run(
        vec![
            record("first/a"),
            record("second/a"),
            record("third/a"),
            record("first/b"),
            record("second/b"),
        ],
        3,
        2,
    );
    assert!(
        outcome.status.success(),
        "{}",
        String::from_utf8_lossy(&outcome.stderr)
    );
    let receipt: Value = serde_json::from_slice(&outcome.stdout).unwrap();
    assert_eq!(receipt["records"], 1);
    assert_eq!(receipt["bytes"], 2);
    let staged = Path::new(receipt["path"].as_str().unwrap());
    assert_eq!(fs::read_dir(staged).unwrap().count(), 1);
    fs::write(root.join("first/b"), "no").unwrap();
    assert_eq!(fs::read(staged.join("b")).unwrap(), b"ok");
    fs::remove_dir_all(staged).unwrap();
    let empty = run(
        vec![record("first/a"), record("second/a"), record("third/a")],
        3,
        1,
    );
    assert!(empty.status.success());
    assert!(serde_json::from_slice::<Value>(&empty.stdout).unwrap()["path"].is_null());
    for invalid in [
        (vec![record("first/a"), record("second/b")], 4, 2),
        (
            vec![record("first/a"), record("second/a"), record("second/b")],
            6,
            1,
        ),
        (vec![record("first/a"), record("bad-link")], 6, 2),
        (
            vec![json!({"path":"first/a","sha256":"0".repeat(64)})],
            6,
            2,
        ),
        (vec![record("../bad")], 6, 2),
    ] {
        let out = run(invalid.0, invalid.1, invalid.2);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    }
}

#[cfg(not(verus_keep_ghost))]
fn write_zip_record(file: rawzip::ZipFileBuilder<'_, '_, Vec<u8>>, contents: &[u8]) {
    use std::io::Write;
    let (mut entry, config) = file.start().unwrap();
    let mut writer = config.wrap(&mut entry);
    writer.write_all(contents).unwrap();
    let (_, descriptor) = writer.finish().unwrap();
    entry.finish(descriptor).unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn unpack_zip_records(
    archive: &Path,
    parent: &Path,
    max_record_bytes: u64,
    max_bytes: u64,
    max_records: usize,
) -> std::process::Output {
    let spec = json!({
        "max_archive_bytes": 2048, "max_record_bytes": max_record_bytes,
        "max_bytes": max_bytes, "max_records": max_records
    });
    record_request(["unpack-zip-records", "--archive"], archive, parent, &spec)
}

#[cfg(not(verus_keep_ghost))]
fn assert_record_refusal(out: &std::process::Output, reason: &str) {
    assert_eq!(out.status.code(), Some(2), "expected {reason}: {out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(reason),
        "expected {reason}: {out:?}"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reads_bounded_flat_zip_records_and_discards_incomplete_output() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let archive = root.join("input.zip");
    let parent = root.join("output");
    fs::create_dir(&parent).unwrap();
    let fixture = |items: &[(&str, &[u8])]| {
        let mut zip = rawzip::ZipArchiveWriter::new(Vec::new());
        for (name, contents) in items {
            write_zip_record(zip.new_file(*name), contents);
        }
        fs::write(&archive, zip.finish().unwrap()).unwrap();
    };
    let run = |limit, count| unpack_zip_records(&archive, &parent, 5, limit, count);
    fixture(&[("first", b"one"), ("second", b"two")]);
    let output = run(6, 2);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["names"], json!(["first", "second"]));
    assert_eq!(result["bytes"], 6);
    let stage = Path::new(result["path"].as_str().unwrap());
    assert_eq!(fs::read(stage.join("second")).unwrap(), b"two");
    fs::remove_dir_all(stage).unwrap();
    // Preserve an earlier valid entry while corrupting the second member.
    let good = fs::read(&archive).unwrap();
    let payload = good.windows(3).position(|w| w == b"two").unwrap();
    for offset in [payload, 30] {
        let mut bad = good.clone();
        bad[offset] ^= 1;
        fs::write(&archive, bad).unwrap();
        let out = run(6, 2);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    }
    // One raw DEFLATE member "x" containing "hello", CRC32 3610a686.
    // Keep the local and central headers independent of the decoder.
    let deflated = hex::decode(concat!(
        "504b03041400000008000000000086a6103607000000050000000100000078",
        "cb48cdc9c90700",
        "504b010214031400000008000000000086a61036070000000500000001000000",
        "0000000000000000a4810000000078",
        "504b050600000000010001002f000000260000000000"
    ))
    .unwrap();
    fs::write(&archive, &deflated).unwrap();
    let out = run(5, 1);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(receipt["names"], json!(["x"]));
    assert_eq!(receipt["bytes"], 5);
    let stage = Path::new(receipt["path"].as_str().unwrap());
    assert_eq!(fs::read(stage.join("x")).unwrap(), b"hello");
    fs::remove_dir_all(stage).unwrap();
    for (index, message) in [
        (30, "ZIP record differs from its local header"),
        (38 + 8, "invalid ZIP record type, method or size"),
    ] {
        let mut changed = deflated.clone();
        changed[index] ^= 1;
        fs::write(&archive, changed).unwrap();
        assert_record_refusal(&run(5, 1), message);
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    }
    fixture(&[("z", b"1"), ("a", b"22")]);
    let out = run(3, 2);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(receipt["names"], json!(["z", "a"]));
    fs::remove_dir_all(receipt["path"].as_str().unwrap()).unwrap();
    fixture(&[("wide", b"123456")]);
    assert_record_refusal(&run(6, 1), "invalid ZIP record type, method or size");
    assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    fs::write(&archive, vec![0; 2049]).unwrap();
    assert_record_refusal(&run(6, 1), "invalid ZIP source type or size");
    assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    let duplicate = std::io::Error::from_raw_os_error(libc::EEXIST).to_string();
    for (names, limit, count, reason) in [
        (["a", "b"], 5, 2, "ZIP records exceed capacity"),
        (["a", "b"], 6, 1, "ZIP records exceed capacity"),
        (["a", "a"], 6, 2, duplicate.as_str()),
        (
            ["a", "nested/file"],
            6,
            2,
            "expected a flat ZIP record name",
        ),
    ] {
        fixture(&[(names[0], b"one"), (names[1], b"two")]);
        assert_record_refusal(&run(limit, count), reason);
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn invalid_zip_members_discard_only_their_own_stage_in_either_order() {
    use rawzip::{ZipArchiveWriter, path::EntryPath};
    let tmp = Host::new();
    let root = tmp.path();
    let good = root.join("good.zip");
    let bad = root.join("bad.zip");
    let absolute = root.canonicalize().unwrap().join("outside.json");
    let duplicate = std::io::Error::from_raw_os_error(libc::EEXIST).to_string();
    let mut zip = ZipArchiveWriter::new(Vec::new());
    write_zip_record(zip.new_file("producer.json"), b"{}");
    write_zip_record(zip.new_file("second.json"), b"good");
    fs::write(&good, zip.finish().unwrap()).unwrap();

    for (name, reason) in [
        ("../escape.json", "invalid relative path"),
        (absolute.to_str().unwrap(), "invalid relative path"),
        ("subdir/", "non-canonical archive path"),
        ("producer.json", duplicate.as_str()),
        ("first.json", duplicate.as_str()),
        ("second.json", "invalid ZIP record type, method or size"),
    ] {
        let mut zip = ZipArchiveWriter::new(Vec::new());
        write_zip_record(zip.new_file("producer.json"), b"{}");
        write_zip_record(zip.new_file("first.json"), b"partial");
        match name {
            "subdir/" => {
                zip.new_dir(name).create().unwrap();
            }
            "second.json" => {
                write_zip_record(zip.new_file(name).unix_permissions(0o120777), b"first.json");
            }
            // The default writer normalizes parent and absolute paths.
            _ => write_zip_record(zip.new_file(EntryPath::verbatim(name.as_bytes())), b"bad"),
        }
        fs::write(&bad, zip.finish().unwrap()).unwrap();
        for good_first in [false, true] {
            let parent = tempfile::tempdir_in(root).unwrap();
            let unpack = |path| unpack_zip_records(path, parent.path(), 16, 32, 3);
            let reject = || {
                assert_record_refusal(&unpack(&bad), reason);
                assert!(!absolute.exists());
                assert_eq!(
                    fs::read_dir(parent.path()).unwrap().count(),
                    usize::from(good_first),
                    "{name}, good first: {good_first}"
                );
            };
            let out = if good_first {
                let out = unpack(&good);
                reject();
                out
            } else {
                reject();
                unpack(&good)
            };
            assert!(out.status.success(), "{out:?}");
            let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(receipt["names"], json!(["producer.json", "second.json"]));
            assert_eq!(receipt["bytes"], 6);
            let stage = Path::new(receipt["path"].as_str().unwrap());
            assert_eq!(stage.parent(), Some(parent.path()));
            assert_eq!(fs::read_dir(stage).unwrap().count(), 2);
            assert_eq!(fs::read(stage.join("producer.json")).unwrap(), b"{}");
            assert_eq!(fs::read(stage.join("second.json")).unwrap(), b"good");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn expanded_record_limits_apply_to_both_zip_and_snapshot_writes() {
    use std::io::Write;
    let tmp = Host::new();
    let root = tmp.path();
    let parent = root.join("uploads");
    fs::create_dir(&parent).unwrap();
    let archive = root.join("input.zip");
    let data = [b'a'; 500];
    let mut zip = rawzip::ZipArchiveWriter::new(Vec::new());
    let (mut entry, _) = zip
        .new_file("record")
        .compression_method(rawzip::CompressionMethod::DEFLATE)
        .start()
        .unwrap();
    // Raw DEFLATE stream for 500 copies of 'a'.
    entry
        .write_all(&[0x4b, 0x4c, 0x1c, 0x05, 0x23, 0x0d, 0, 0])
        .unwrap();
    entry
        .finish(rawzip::DataDescriptorOutput::new(rawzip::crc32(&data), 500))
        .unwrap();
    fs::write(&archive, zip.finish().unwrap()).unwrap();
    fs::write(root.join("record"), data).unwrap();
    let stage = |member, total, count| {
        records_cli(
            root,
            "stage-records",
            &json!({
                "records":[{"path":"record"}], "max_record_bytes":member,
                "max_bytes":total, "max_records":count
            }),
        )
    };
    let unpack = |member, total, count| unpack_zip_records(&archive, &parent, member, total, count);
    let refused = |out: std::process::Output, reason: &str| {
        assert_record_refusal(&out, reason);
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    };
    refused(
        unpack(499, 500, 1),
        "invalid ZIP record type, method or size",
    );
    refused(stage(499, 500, 1), "invalid record type or size");
    for (total, count) in [(500, 0), (499, 1)] {
        refused(unpack(500, total, count), "ZIP records exceed capacity");
        refused(stage(500, total, count), "record stage exceeds capacity");
    }
    for out in [unpack(500, 500, 1), stage(500, 500, 1)] {
        assert!(out.status.success(), "{out:?}");
        let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(receipt["bytes"], 500);
        let path = Path::new(receipt["path"].as_str().unwrap());
        assert_eq!(path.parent(), Some(parent.as_path()));
        assert_eq!(fs::read(path.join("record")).unwrap(), data);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn combines_only_whole_record_batches_that_fit_remaining_live_capacity() {
    use std::process::{Command, Stdio};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    for (file, bytes) in [
        ("a/first", "one"),
        ("a/peer", "p"),
        ("b/first", "two"),
        ("c/first", "one"),
        ("d/extra", "more"),
        ("d/oversize", "this record does not fit"),
    ] {
        let path = root.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
    let request = json!({
        "batches":[[{"path":"a/first"},{"path":"a/peer"}],
            [{"path":"d/extra"},{"path":"d/oversize"}], [{"path":"b/first"}],
            [{"path":"c/first"}], [{"path":"d/extra"}]],
        "max_records":3, "max_record_bytes":8, "max_bytes":9
    });
    let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
        .arg("combine-record-batches")
        .arg("--host-root")
        .arg(root)
        .arg("--stage-parent")
        .arg(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.take().unwrap(), &request).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let r: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(r["records"], 2);
    assert_eq!(r["bytes"], 5);
    assert_eq!(r["conflicts"], 1);
    assert_eq!(r["rejected"].as_array().unwrap().len(), 1);
    assert_eq!(r["rejected"][0]["batch"], 1);
    assert_eq!(
        r["first_seen"],
        json!([{"name":"first","kept":false},{"name":"peer","kept":true},{"name":"extra","kept":true}])
    );
    let stage = Path::new(r["path"].as_str().unwrap());
    assert_eq!(fs::read(stage.join("peer")).unwrap(), b"p");
    assert_eq!(fs::read(stage.join("extra")).unwrap(), b"more");
    assert_eq!(fs::read_dir(stage).unwrap().count(), 2);
}

#[cfg(not(verus_keep_ghost))]
fn records_cli(root: &Path, command: &str, request: &Value) -> std::process::Output {
    record_request(
        [command, "--host-root"],
        root,
        &root.join("uploads"),
        request,
    )
}

#[cfg(not(verus_keep_ghost))]
fn record_request(
    args: [&str; 2],
    source: &Path,
    parent: &Path,
    request: &Value,
) -> std::process::Output {
    use std::process::Stdio;
    let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
        .args(args)
        .arg(source)
        .arg("--stage-parent")
        .arg(parent)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.take().unwrap(), request).unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn record_commands_reject_bad_flags_before_reading_the_request() {
    for command in [
        "stage-records",
        "combine-record-batches",
        "unpack-zip-records",
    ] {
        for args in [&[][..], &["--wrong", "in", "--stage-parent", "out"][..]] {
            let out = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
                .arg(command)
                .args(args)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty());
            let reason = if args.is_empty() {
                format!("expected {command} ")
            } else {
                format!("invalid {command} options")
            };
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(&reason),
                "{out:?}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn record_snapshot_compares_the_final_partial_block_and_keeps_the_first_error() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = Host::new();
    let root = tmp.path();
    for name in ["uploads", "a", "b", "c"] {
        fs::create_dir(root.join(name)).unwrap();
    }
    let mut bytes = vec![42u8; 32769];
    let digest = hex::encode(Sha256::digest(&bytes));
    fs::write(root.join("a/x"), &bytes).unwrap();
    fs::set_permissions(root.join("a/x"), fs::Permissions::from_mode(0o640)).unwrap();
    fs::write(root.join("b/x"), &bytes).unwrap();
    let run = |records: Value| {
        records_cli(
            root,
            "stage-records",
            &json!({
                "records":records, "max_records":1,"max_bytes":32769, "max_record_bytes":32769
            }),
        )
    };
    let first = json!({"path":"a/x","sha256":digest});
    let second = json!({"path":"b/x"});
    let output = run(json!([first, second]));
    assert!(output.status.success(), "{output:?}");
    let receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["bytes"], 32769);
    assert_eq!(receipt["records"], 1);
    let stage = Path::new(receipt["path"].as_str().unwrap());
    assert_eq!(fs::read(stage.join("x")).unwrap(), bytes);
    assert_eq!(
        fs::metadata(stage.join("x")).unwrap().permissions().mode() & 0o777,
        0o640
    );
    fs::remove_dir_all(stage).unwrap();
    *bytes.last_mut().unwrap() = 7;
    fs::write(root.join("c/x"), &bytes).unwrap();
    for rows in [json!([]), json!([first,second,{"path":"c/x"},first])] {
        let out = run(rows);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&out.stdout).unwrap(),
            json!({"path":null,"bytes":0,"records":0})
        );
    }
    fs::write(root.join("empty"), b"").unwrap();
    for (bad, reason) in [
        (json!({"path":"empty"}), "invalid record type or size"),
        (
            json!({"path":"c/x", "sha256":digest}),
            "record content digest differs",
        ),
    ] {
        let out = run(json!([first,bad,{"path":"absent"}]));
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
    }
    assert_eq!(fs::read_dir(root.join("uploads")).unwrap().count(), 0);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn wrong_index_digest_rejects_the_whole_batch_and_preserves_valid_records() {
    let tmp = Host::new();
    let root = tmp.path();
    for name in ["uploads", "a", "b"] {
        fs::create_dir(root.join(name)).unwrap();
    }
    fs::write(root.join("a/index"), b"wrong").unwrap();
    fs::write(root.join("a/peer"), b"partial").unwrap();
    fs::write(root.join("b/index"), b"right").unwrap();
    fs::write(root.join("b/peer"), b"good").unwrap();
    let digest = hex::encode(Sha256::digest(b"right"));
    let bad = json!([{"path":"a/peer"},{"path":"a/index","sha256":digest}]);
    let good = json!([{"path":"b/index","sha256":digest},{"path":"b/peer"}]);
    for (batches, rejected) in [(json!([bad, good]), 0), (json!([good, bad]), 1)] {
        let out = records_cli(
            root,
            "combine-record-batches",
            &json!({
                "batches":batches, "max_records":4, "max_record_bytes":7, "max_bytes":21
            }),
        );
        assert!(out.status.success(), "{out:?}");
        let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(
            receipt["rejected"],
            json!([{"batch":rejected,"error":"record content digest differs"}])
        );
        assert_eq!(receipt["conflicts"], 0);
        assert_eq!(
            receipt["first_seen"],
            json!([{"name":"index","kept":true},{"name":"peer","kept":true}])
        );
        assert_eq!(receipt["records"], 2);
        assert_eq!(receipt["bytes"], 9);
        let stage = Path::new(receipt["path"].as_str().unwrap());
        assert_eq!(fs::read_dir(stage).unwrap().count(), 2);
        assert_eq!(fs::read(stage.join("index")).unwrap(), b"right");
        assert_eq!(fs::read(stage.join("peer")).unwrap(), b"good");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn failed_preflight_never_changes_first_seen_or_charges_the_next_batch() {
    let tmp = Host::new();
    let root = tmp.path();
    for name in ["uploads", "a", "b"] {
        fs::create_dir(root.join(name)).unwrap();
    }
    for (path, bytes) in [("a/x", "xx"), ("b/x", "yy"), ("a/y", "123"), ("a/z", "4")] {
        fs::write(root.join(path), bytes).unwrap();
    }
    let request = json!({
        "batches":[
            [{"path":"a/x"}],
            [{"path":"a/y"},{"path":"a/y"}],
            [{"path":"b/x"},{"path":"a/y"}],
            [{"path":"a/x"},{"path":"a/y"},{"path":"a/z"}],
            [{"path":"b/x"}],
            [{"path":"a/y"},{"path":"a/z"},{"path":"a/x"}],
            [{"path":"a/z"},{"path":"a/y"}]
        ],
        "max_records":3,"max_bytes":6,"max_record_bytes":4
    });
    let out = records_cli(root, "combine-record-batches", &request);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        receipt["rejected"],
        json!([
            {"batch":1,"error":"duplicate record in one batch"},
            {"batch":2,"error":"invalid record type or size"},
            {"batch":3,"error":"batch exceeds remaining record count"},
            {"batch":6,"error":"batch exceeds remaining record count"}
        ])
    );
    assert_eq!(
        receipt["first_seen"],
        json!([
            {"name":"x","kept":false},{"name":"y","kept":true},{"name":"z","kept":true}
        ])
    );
    assert_eq!(receipt["records"], 2);
    assert_eq!(receipt["conflicts"], 1);
    assert_eq!(receipt["bytes"], 4);
    let stage = Path::new(receipt["path"].as_str().unwrap());
    assert!(!stage.join("x").exists());
    assert_eq!(fs::read(stage.join("y")).unwrap(), b"123");
    assert_eq!(fs::read(stage.join("z")).unwrap(), b"4");
    assert_eq!(fs::read_dir(stage).unwrap().count(), 2);
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn prepare_example_keeps_script_bytes_and_stops_at_the_first_failed_command() {
    use std::ffi::OsStr;
    use std::os::unix::{ffi::OsStrExt, fs::symlink};

    let mock = env!("CARGO_BIN_EXE_chrono-cache-test-probe");
    let script = OsStr::from_bytes(b"entry-\xff");
    for (case, count, code, message) in [
        ("no-script", 0, 2, ""),
        ("no-mkdir", 1, 127, ": line 3: mkdir: command not found\n"),
        ("denied", 1, 126, ": line 3: mkdir: Permission denied\n"),
        ("no-cache", 1, 1, ": line 4: $1: unbound variable\n"),
        ("no-ln", 2, 127, ": line 5: ln: command not found\n"),
        ("no-runner", 2, 1, ": line 6: $2: unbound variable\n"),
        ("no-env", 3, 1, ": line 8: GITHUB_ENV: unbound variable\n"),
        ("no-jq", 3, 127, ": line 8: jq: command not found\n"),
        ("conflict", 3, 17, "duplicate link\n"),
        ("first", 3, 0, ""),
    ] {
        let temp = Host::new();
        let root = temp.path();
        let links = root.join(".chrono-harness/bin");
        let env = root.join("env");
        let commands = root.join("commands");
        let denied = root.join("denied");
        let first = root.join("first");
        let last = root.join("last");
        for dir in [&commands, &denied, &first, &last] {
            fs::create_dir(dir).unwrap();
        }
        for tool in ["mkdir", "ln", "jq"] {
            if case == "denied" && tool == "mkdir" {
                fs::write(commands.join(tool), b"not executable").unwrap();
            } else if case != format!("no-{tool}") {
                symlink(mock, commands.join(tool)).unwrap();
            }
        }
        fs::create_dir(commands.join("rustup")).unwrap();
        fs::write(denied.join("rustup"), b"not executable").unwrap();
        for dir in [&first, &last] {
            symlink(mock, dir.join("rustup")).unwrap();
        }
        if case == "conflict" {
            fs::create_dir_all(&links).unwrap();
            fs::write(links.join("rustup"), b"preserved").unwrap();
        }
        let cache = first.join("rustup");
        let runner = last.join("rustup");
        let args = [script, cache.as_os_str(), runner.as_os_str()];
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-prepare"));
        cmd.current_dir(root)
            .env_clear()
            .env("CACHE_PREPARATION_FIXTURE", "1")
            .env(
                "PATH",
                std::env::join_paths([&commands, &denied, &first, &last]).unwrap(),
            )
            .args(&args[..count]);
        if case != "no-env" {
            cmd.env("GITHUB_ENV", &env);
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{case}: {out:?}");
        assert!(out.stdout.is_empty());
        let expected = if message.starts_with(':') {
            [script.as_bytes(), message.as_bytes()].concat()
        } else {
            message.as_bytes().to_vec()
        };
        assert_eq!(out.stderr, expected, "{case}");
        assert_eq!(
            links.is_dir(),
            !matches!(case, "no-script" | "no-mkdir" | "denied")
        );
        if case == "no-runner" || count == 3 {
            assert_eq!(fs::read_link(links.join("chrono-cache")).unwrap(), cache);
        } else {
            assert!(!links.join("chrono-cache").is_symlink());
        }
        if count == 3 {
            assert_eq!(fs::read_link(links.join("chrono-harness")).unwrap(), runner);
        } else {
            assert!(!links.join("chrono-harness").is_symlink());
        }
        match case {
            "no-jq" => assert_eq!(fs::read(&env).unwrap(), b""),
            "first" | "conflict" => assert_eq!(fs::read(&env).unwrap(), b"CARGO_INCREMENTAL=1\n"),
            _ => assert!(!env.exists()),
        }
        let rustup = links.join("rustup");
        match case {
            "first" => assert_eq!(fs::read_link(rustup).unwrap(), first.join("rustup")),
            "conflict" => assert_eq!(fs::read(rustup).unwrap(), b"preserved"),
            _ => assert!(!rustup.is_symlink()),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn preparation_preserves_first_failure_and_partial_writes() {
    use std::{
        ffi::OsStr,
        fs,
        os::unix::{ffi::OsStrExt, fs::symlink},
        process::Command,
    };
    let mock = env!("CARGO_BIN_EXE_chrono-cache-test-probe");
    for case in [
        "ok",
        "cache",
        "runner",
        "existing",
        "empty-environment",
        "bad-json",
        "non-unicode-destination",
        "current-directory",
        "empty-search-path",
        "rustup",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let commands = if case == "empty-search-path" {
            root.to_owned()
        } else {
            root.join("commands")
        };
        fs::create_dir_all(&commands).unwrap();
        for tool in ["mkdir", "ln", "jq"] {
            symlink(mock, commands.join(tool)).unwrap();
        }
        if case == "current-directory" {
            symlink(mock, root.join("rustup")).unwrap();
        } else if case != "rustup" {
            symlink(mock, commands.join("rustup")).unwrap();
        }
        let cache = root.join("cache");
        let runner = root.join("runner");
        if case != "cache" {
            symlink(mock, &cache).unwrap();
        }
        if case != "runner" {
            symlink(mock, &runner).unwrap();
        }
        let links = root.join(".chrono-harness/bin");
        if case == "existing" {
            fs::create_dir_all(&links).unwrap();
            fs::write(links.join("chrono-harness"), b"prior").unwrap();
        }
        let environment = root.join("env");
        fs::write(&environment, b"prior\n").unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
        command
            .current_dir(root)
            .env_clear()
            .env("PATH", &commands)
            .env("CACHE_PREPARATION_FIXTURE", "1");
        if case != "empty-environment" {
            command.env("GITHUB_ENV", &environment);
        }
        let invalid_destination = OsStr::from_bytes(b"missing-\xff/env");
        if case == "non-unicode-destination" {
            command.env("GITHUB_ENV", invalid_destination);
        }
        if case == "empty-search-path" {
            command.env("PATH", "");
        }
        if case == "current-directory" {
            let search = std::env::join_paths([Path::new(""), commands.as_path()]).unwrap();
            command.env("PATH", search);
        }
        if case == "bad-json" {
            command.env("JQ_FAILED", "1");
        }
        let out = command
            .arg("prepare-cargo-v1")
            .arg(&cache)
            .arg(&runner)
            .output()
            .unwrap();
        let code = match case {
            "ok" | "current-directory" | "empty-search-path" => 0,
            "existing" => 17,
            "bad-json" => 5,
            _ => 1,
        };
        assert_eq!(out.status.code(), Some(code), "{case}: {:?}", out.stderr);
        assert!(out.stdout.is_empty());
        assert!(links.is_dir());
        assert_eq!(links.join("chrono-cache").is_symlink(), case != "cache");
        assert_eq!(
            links.join("chrono-harness").is_symlink(),
            !["cache", "runner", "existing"].contains(&case)
        );
        assert_eq!(
            links.join("rustup").is_symlink(),
            matches!(case, "ok" | "current-directory" | "empty-search-path")
        );
        if case == "existing" {
            assert_eq!(fs::read(links.join("chrono-harness")).unwrap(), b"prior");
            assert_eq!(out.stderr, b"duplicate link\n");
        }
        if case == "bad-json" {
            assert_eq!(out.stderr, b"invalid trailing document\n");
        }
        if case == "non-unicode-destination" {
            assert_eq!(out.stderr, b".chrono-harness/ci/prepare-cargo: line 8: missing-\xff/env: No such file or directory\n");
        }
        if case == "current-directory" {
            assert_eq!(
                fs::read_link(links.join("rustup"))
                    .unwrap()
                    .as_os_str()
                    .as_bytes(),
                b"./rustup"
            );
        }
        if case == "empty-search-path" {
            assert_eq!(
                fs::read_link(links.join("rustup")).unwrap(),
                fs::canonicalize(root).unwrap().join("rustup")
            );
        }
        let expected: &[u8] = if [
            "ok",
            "bad-json",
            "rustup",
            "current-directory",
            "empty-search-path",
        ]
        .contains(&case)
        {
            b"prior\nCARGO_INCREMENTAL=1\n"
        } else {
            b"prior\n"
        };
        assert_eq!(fs::read(&environment).unwrap(), expected);
        if case == "ok" {
            assert_eq!(
                fs::read_link(links.join("rustup")).unwrap(),
                commands.join("rustup")
            );
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registration_retains_the_first_reference_and_exact_owner_error() {
    let (_host, config) = fixture();
    let validate =
        |config: &Value| chrono_cache::validate(&serde_json::from_value(config.clone()).unwrap());
    for (field, values, expected) in [
        (
            "compatibility_inputs",
            json!(["compiler", "compiler", "bad/name"]),
            "duplicate reference compiler",
        ),
        (
            "compatibility_inputs",
            json!(["compiler", "bad/name", "compiler"]),
            "invalid registered name \"bad/name\"",
        ),
        (
            "source_inputs",
            json!(["source", "compiler", "absent"]),
            "missing or repeated input compiler in project",
        ),
        (
            "source_inputs",
            json!(["absent", "compiler"]),
            "missing or repeated input absent in project",
        ),
        (
            "artifacts",
            json!(["target", "other-target", "missing"]),
            "artifact other-target owner differs from cache project",
        ),
        (
            "artifacts",
            json!(["target", "missing", "other-target"]),
            "unknown artifact missing",
        ),
        (
            "artifacts",
            json!([]),
            "cache project requires consumers, artifacts and both input classes",
        ),
    ] {
        let mut changed = config.clone();
        changed["caches"]["project"][field] = values;
        assert_eq!(
            validate(&changed).unwrap_err(),
            format!("E_CACHE_CONFIG: {expected}")
        );
    }
    let mut changed = config.clone();
    changed["namespace"] = json!("a".repeat(128));
    validate(&changed).unwrap();
    for name in ["", &"a".repeat(129), "x/λ\n"] {
        changed["namespace"] = json!(name);
        assert_eq!(
            validate(&changed).unwrap_err(),
            format!("E_CACHE_CONFIG: invalid registered name {name:?}")
        );
    }
    changed["consumer_operations"]["check.one"] = json!([]);
    changed["consumer_operations"]
        .as_object_mut()
        .unwrap()
        .remove("check.two");
    assert_eq!(
        validate(&changed).unwrap_err(),
        "E_CACHE_CONSUMER: missing operation contract for check.two"
    );
    changed["recover_failed_restores"] = json!(true);
    changed["recover_unconfirmed_restores"] = json!(true);
    assert_eq!(
        validate(&changed).unwrap_err(),
        "E_CACHE_RECOVERY: failed-restore recovery requires primary-checkout protection"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn invalid_inherited_names_stop_before_any_probe_or_plan_output() {
    let (host, mut config) = fixture();
    let root = host.path();
    cache_host::probe_config(root, &mut config, json!(["exit"]));
    config["inputs"]["compiler"]["command"]["env"] = json!({"BOUND":"explicit"});
    let output = ".chrono-harness/state/cache/check/plan.json";
    for inherited in [
        json!(["X", "X"]),
        json!(["BOUND"]),
        json!(["A=B"]),
        json!(["A\0B"]),
        json!([""]),
    ] {
        config["inputs"]["compiler"]["inherit"] = inherited;
        fs::write(
            root.join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let failed = cache_host::invoke(root, output);
        assert_eq!(failed.status.code(), Some(2), "{failed:?}");
        assert!(failed.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&failed.stderr)
                .contains("invalid or ambiguous probe environment"),
            "{failed:?}"
        );
        assert!(!root.join(output).exists());
        assert!(!root.join(".chrono-harness/state/cache-probes").exists());
    }
    config["inputs"]["compiler"] = json!({"kind":"environment","name":"x=y","presence":"absent"});
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_CONFIG: invalid environment name"
    );
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn literal_inputs_choose_the_host_or_filesystem_root_and_reject_components_before_io() {
    let (host, mut config) = fixture();
    let root = host.path();
    let physical = fs::canonicalize(root).unwrap();
    fs::create_dir(root.join("dir")).unwrap();
    fs::write(root.join("dir/..x"), b"source-one").unwrap();
    let reference =
        plan(root, &config, "check.one").unwrap()["inputs"]["source"]["observation"].clone();
    for input in [
        root.join("dir/..x").canonicalize().unwrap(),
        physical.join("./source"),
        "dir//./..x".into(),
    ] {
        config["inputs"]["source"]["path"] = json!(input);
        let candidate = plan(root, &config, "check.one").unwrap();
        assert_eq!(candidate["inputs"]["source"]["observation"], reference);
    }
    for (value, reason) in [
        ("./source", "nonliteral path component"),
        ("dir/../source", "nonliteral path component"),
        ("/../missing", "nonliteral path component"),
        ("../*", "expected a literal path"),
        ("dir/??", "expected a literal path"),
        ("bad\0path", "expected a literal path"),
        ("", "expected a literal path"),
    ] {
        config["inputs"]["source"]["path"] = json!(value);
        assert_eq!(
            plan(root, &config, "check.one").unwrap_err(),
            format!("E_CACHE_PATH: {reason}"),
            "{value:?}"
        );
    }
    std::os::unix::fs::symlink("dir", root.join("alias")).unwrap();
    config["inputs"]["source"]["path"] = json!(physical.join("alias/..x"));
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        format!(
            "symlink path is not allowed: {}",
            physical.join("alias").display()
        )
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn operation_union_preserves_source_receipts_and_rejects_the_first_retired_producer() {
    let (host, mut config) = fixture();
    let root = host.path();
    let registry = ".chrono-harness/operations.json";
    let second = ".chrono-harness/extra.json";
    let original = br#"{"build":["build.project","shared"],"also":"shared"}"#;
    let extra = br#"{"jobs":["shared","build.other"]}"#;
    fs::write(root.join(registry), original).unwrap();
    fs::write(root.join(second), extra).unwrap();
    fs::write(root.join("unavailable-other-input"), b"other").unwrap();
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    config["consumer_operations"]["check.one"] = json!([
        {"registry":registry,"pointer":"/build"},
        {"registry":registry,"pointer":"/also"},
        {"registry":second,"pointer":"/jobs"}
    ]);
    let prepared = plan(root, &config, "check.one").unwrap();
    assert_eq!(prepared["caches"].as_object().unwrap().len(), 2);
    let first_digest = hex::encode(Sha256::digest(original));
    assert_eq!(
        prepared["consumer_operations"],
        json!({
            "status":"declared",
            "operations":["build.other","build.project","shared"],
            "sources":[
                {"registry":registry,"pointer":"/build","sha256":first_digest,"operations":["build.project","shared"]},
                {"registry":registry,"pointer":"/also","sha256":first_digest,"operations":["shared"]},
                {"registry":second,"pointer":"/jobs","sha256":hex::encode(Sha256::digest(extra)),"operations":["build.other","shared"]}
            ]
        })
    );
    let config_path = root.join(".chrono-harness/cache.json");
    fs::write(&config_path, serde_json::to_vec(&config).unwrap()).unwrap();
    fs::remove_file(root.join("compiler")).unwrap();
    let output = ".chrono-harness/state/cache/check/plan.json";
    let reject = |expected: &str| {
        let result = cache_host::invoke(root, output);
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert!(result.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(expected),
            "{result:?}"
        );
        assert!(!root.join(output).exists());
    };
    fs::write(
        root.join(registry),
        br#"{"build":["shared"],"also":"shared"}"#,
    )
    .unwrap();
    reject("check.one does not register producer build.project for cache project");
    fs::write(root.join(second), br#"{"jobs":["shared"]}"#).unwrap();
    reject("check.one does not register producer build.other for cache other");
    fs::write(root.join(registry), br#"{"build":"shared"}"#).unwrap();
    fs::remove_file(root.join(second)).unwrap();
    reject("missing .chrono-harness/operations.json#/also for check.one");
    fs::write(root.join(registry), br#"{"build":["x\n/y",1]}"#).unwrap();
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_CONSUMER: E_CACHE_CONFIG: invalid registered name \"x\\n/y\""
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn duplicate_members_preserve_the_decoded_key_and_the_actual_parser_location() {
    let (host, config) = fixture();
    let root = host.path();
    let source = root.join(".chrono-harness/operations.json");
    let config_path = root.join(".chrono-harness/cache.json");
    fs::write(&config_path, serde_json::to_vec(&config).unwrap()).unwrap();
    let output = ".chrono-harness/state/cache/check/plan.json";
    let reject = |diagnostic: &str| {
        let result = cache_host::invoke(root, output);
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert!(result.stdout.is_empty());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains(diagnostic), "{error}");
        assert!(!root.join(output).exists());
    };
    // Reject ambiguity even off the selected pointer. The key contains the
    // location delimiter and its second spelling uses a Unicode escape.
    fs::write(
        &source,
        r#"{"build":"build.project","unused":{"λ at line 5":1,
"\u03bb at line 5":2}}"#,
    )
    .unwrap();
    reject("duplicate JSON member λ at line 5 at line 2 column ");
    fs::write(&source, b"!").unwrap();
    reject("expected value at line 1 column 1");
    fs::write(&config_path, br#"{"schema":"a","schema":"b"}"#).unwrap();
    reject("duplicate JSON member schema at line 1 column ");
    fs::write(&config_path, br#"{"schema":"chrono-cache/v2"}"#).unwrap();
    reject("missing field `namespace`");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn late_contract_and_binding_faults_stop_at_the_first_registration_phase() {
    let (host, mut config) = fixture();
    let root = host.path();
    cache_host::probe_config(root, &mut config, json!(["exit"]));
    let command = config["inputs"]["compiler"]["command"].clone();
    let output = ".chrono-harness/state/cache/check/plan.json";
    let reject = |config: &Value, diagnostic: &str| {
        fs::write(
            root.join(".chrono-harness/cache.json"),
            serde_json::to_vec(config).unwrap(),
        )
        .unwrap();
        let result = cache_host::invoke(root, output);
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert!(result.stdout.is_empty());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains(diagnostic), "{error}");
        assert!(!root.join(output).exists());
        assert!(!root.join(".chrono-harness/state/cache-probes").exists());
    };
    let artifact = config["artifacts"]["target"].clone();
    config["caches"]["project"]["source_inputs"] = json!([]);
    config["artifacts"]["target"]["path"] = json!("../escape");
    config["inputs"]["compiler"]["inherit"] = json!(["", "A"]);
    let mut invalid = command.clone();
    invalid["env"] = json!({"A":"ok","Z":"N\0UL"});
    config["inputs"]["compiler"]["command"] = invalid;
    let first = config["consumer_operations"]["check.two"][0].clone();
    let bad_path = json!({"registry":"../outside","pointer":"bad"});
    config["consumer_operations"]["check.two"] = json!([first, bad_path, first]);
    reject(&config, "invalid relative path: \"../outside\"");
    config["consumer_operations"]["check.two"] = json!([first, first, bad_path]);
    reject(&config, "invalid operation source for check.two");
    config["consumer_operations"]["check.two"] = json!([first]);
    reject(&config, "invalid command/bounds");
    for (field, value) in [
        ("args", json!(["ok", "bad\0argument"])),
        ("env", json!({"A":"ok","Y=Z":"last"})),
        ("output_limit_bytes", json!(67_108_865)),
        ("timeout_seconds", json!(0)),
    ] {
        let mut changed = command.clone();
        changed[field] = value;
        config["inputs"]["compiler"]["command"] = changed;
        reject(&config, "invalid command/bounds");
    }
    config["inputs"]["compiler"]["command"] = command;
    config["inputs"]["compiler"]["command"]["output_limit_bytes"] = json!(67_108_864);
    reject(&config, "invalid or ambiguous probe environment");
    config["inputs"]["compiler"]["inherit"] = json!([]);
    reject(&config, "artifact target must be relative to the host");
    config["artifacts"]["target"] = artifact;
    reject(
        &config,
        "cache project requires consumers, artifacts and both input classes",
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn plan_receipts_distinguish_selected_json_bytes_source_files_and_planner() {
    let (host, mut config) = fixture();
    let root = host.path();
    config["inputs"]["profile"] = json!({"kind":"json-value","path":"settings","pointer":"/build"});
    let raw = r#"{"build":{"z":1,"a":[true,"λ"]},"other":2}"#.as_bytes();
    fs::write(root.join("settings"), raw).unwrap();
    fs::write(
        root.join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    let output = ".chrono-harness/state/cache/check/plan.json";
    let result = cache_host::invoke(root, output);
    assert!(result.status.success(), "{result:?}");
    let prepared: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(
        prepared,
        serde_json::from_slice::<Value>(&fs::read(root.join(output)).unwrap()).unwrap()
    );
    let input = &prepared["inputs"]["profile"];
    let canonical = r#"{"a":[true,"λ"],"z":1}"#;
    assert_eq!(
        input["observation"]["sha256"],
        hex::encode(Sha256::digest(canonical.as_bytes()))
    );
    assert_eq!(
        input["source_file"],
        json!({"sha256":hex::encode(Sha256::digest(raw)), "length":raw.len()})
    );
    let planner = fs::canonicalize(env!("CARGO_BIN_EXE_chrono-cache-test-cli")).unwrap();
    let bytes = fs::read(&planner).unwrap();
    assert_eq!(prepared["planner"]["executable"], json!(planner));
    assert_eq!(prepared["planner"]["bytes"], bytes.len());
    let version = prepared["planner"]["version"].as_str().unwrap();
    assert!(!version.is_empty());
    for locale in ["en", "zh-CN"] {
        let probe = Command::new(&planner)
            .env("CHRONO_CLI_LOCALE", locale)
            .current_dir(root)
            .arg("--version")
            .output()
            .unwrap();
        assert_eq!(probe.status.code(), Some(0), "{probe:?}");
        assert_eq!(probe.stdout, format!("chrono-cache {version}\n").as_bytes());
        assert!(probe.stderr.is_empty());
    }
    assert_eq!(
        prepared["planner"]["sha256"],
        hex::encode(Sha256::digest(&bytes))
    );
    assert_eq!(
        prepared["planner"]["version"],
        plan(root, &config, "check.one").unwrap()["planner"]["version"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn declarations_preserve_the_first_error_across_sections_and_reference_classes() {
    let (host, mut config) = fixture();
    let reject =
        |c: &Value, error: &str| assert_eq!(plan(host.path(), c, "check.one").unwrap_err(), error);
    config["namespace"] = json!("bad/name");
    config["artifact_registry"] = json!("artifacts.json");
    config["inputs"]["other"] =
        json!({"kind":"environment","name":"BAD=NAME","presence":"present"});
    config["artifacts"]["other-target"]["owner"] = json!("invalid/owner");
    let row = &mut config["caches"]["project"];
    row["owner"] = json!("bad/cache");
    row["producer"] = json!("bad/producer");
    row["save_on_failure"] = json!(true);
    row["artifacts"] = json!(["missing"]);
    row["compatibility_inputs"] = json!(["profile", "profile"]);
    row["source_inputs"] = json!(["source", "source"]);
    reject(
        &config,
        r#"E_CACHE_CONFIG: invalid registered name "bad/name""#,
    );
    config["namespace"] = json!("fixture");
    reject(
        &config,
        "E_CACHE_CONFIG: artifact registry must belong to host .chrono-harness",
    );
    config["artifact_registry"] = json!(".chrono-harness/artifacts.json");
    reject(&config, "E_CACHE_CONFIG: invalid environment name");
    config["inputs"]["other"] = json!({"kind":"literal","value":"unused"});
    reject(
        &config,
        r#"E_CACHE_CONFIG: invalid registered name "invalid/owner""#,
    );
    config["artifacts"]["other-target"]["owner"] = json!("other");
    reject(
        &config,
        "E_CACHE_CONTENT: save_on_failure requires content verification",
    );
    config["caches"]["project"]["save_on_failure"] = json!(false);
    reject(
        &config,
        r#"E_CACHE_CONFIG: invalid registered name "bad/cache""#,
    );
    config["caches"]["project"]["owner"] = json!("project");
    reject(
        &config,
        r#"E_CACHE_CONFIG: invalid registered name "bad/producer""#,
    );
    config["caches"]["project"]["producer"] = json!("build.project");
    reject(&config, "E_CACHE_CONFIG: duplicate reference profile");
    config["caches"]["project"]["compatibility_inputs"] = json!(["compiler"]);
    reject(&config, "E_CACHE_CONFIG: duplicate reference source");
    config["caches"]["project"]["source_inputs"] = json!(["compiler"]);
    reject(
        &config,
        "E_CACHE_CONFIG: missing or repeated input compiler in project",
    );
    config["caches"]["project"]["source_inputs"] = json!(["source"]);
    reject(&config, "E_CACHE_CONFIG: unknown artifact missing");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn selected_caches_share_paths_and_finish_each_row_before_the_next_binding() {
    let (host, mut config) = fixture();
    let root = host.path();
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    fs::write(
        root.join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
    )
    .unwrap();
    let registry = root.join(".chrono-harness/artifacts.json");
    // Only the first selected cache has a binding. Its own missing input wins.
    let first = json!({"path":"out/other","owner":"other","tracked":false});
    fs::write(
        &registry,
        serde_json::to_vec(&json!({"artifacts":[first]})).unwrap(),
    )
    .unwrap();
    let err = plan(root, &config, "check.one").unwrap_err();
    assert!(err.contains("unavailable-other-input"), "{err}");
    fs::write(root.join("unavailable-other-input"), b"other").unwrap();
    for bad in [
        json!([{"path":"out/project","owner":"project"}]),
        json!([{"path":"out/project","owner":"project","tracked":"false"}]),
        json!([{"path":"out/project","owner":"project","tracked":false},
            {"path":"out/project","owner":"wrong","tracked":true}]),
    ] {
        let mut rows = bad.as_array().unwrap().clone();
        rows.push(first.clone());
        fs::write(
            &registry,
            serde_json::to_vec(&json!({"artifacts":rows})).unwrap(),
        )
        .unwrap();
        assert_eq!(
            plan(root, &config, "check.one").unwrap_err(),
            "E_CACHE_ARTIFACT: target requires one matching untracked, nonevidence artifact registration"
        );
    }
    for path in ["out", "out/other/nested"] {
        config["artifacts"]["target"]["path"] = json!(path);
        register_artifacts(root, &config);
        assert_eq!(
            plan(root, &config, "check.one").unwrap_err(),
            "E_CACHE_PATH: selected cache artifacts overlap"
        );
    }
    // Component prefixes are distinct. An earlier output still protects against a later input.
    config["artifacts"]["target"]["path"] = json!("out/other-two");
    register_artifacts(root, &config);
    let both = plan(root, &config, "check.one").unwrap();
    assert_eq!(both["caches"].as_object().unwrap().len(), 2);
    assert_eq!(both["caches"]["other"]["restore_keys"], json!([]));
    assert_eq!(
        both["caches"]["project"]["restore_keys"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(both["inputs"].as_object().unwrap().len(), 4);
    fs::create_dir_all(root.join("out/other")).unwrap();
    fs::write(root.join("out/other/build.json"), br#"{"ok":true}"#).unwrap();
    config["inputs"]["profile"] =
        json!({"kind":"json-value","path":"out/other/build.json","pointer":"/ok"});
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_PATH: registered input profile is inside a selected cache artifact"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn save_policy_changes_the_entry_while_verification_and_freshness_change_compatibility() {
    let (host, mut config) = fixture();
    let root = host.path();
    fs::create_dir(root.join(".git")).unwrap();
    config["require_primary_checkout"] = json!(true);
    config["recover_failed_restores"] = json!(true);
    config["recover_unconfirmed_restores"] = json!(true);
    let base = plan(root, &config, "check.one").unwrap();
    let entry = |c: &Value| plan(root, c, "check.one").unwrap()["caches"]["project"].clone();
    config["caches"]["project"]["verify_contents"] = json!(true);
    let verified = entry(&config);
    assert_ne!(
        base["caches"]["project"]["restore_keys"],
        verified["restore_keys"]
    );
    assert_eq!(verified["content_verification"], "producer-manifest/v1");
    assert!(
        verified.get("save_on_failure").is_none() && verified.get("source_freshness").is_none()
    );
    config["caches"]["project"]["save_on_failure"] = json!(true);
    let mut save = entry(&config);
    assert_eq!(
        save.as_object_mut().unwrap().remove("save_on_failure"),
        Some(json!(true))
    );
    assert_eq!(save, verified);
    config["caches"]["project"]["refresh_sources"] = json!(true);
    let fresh = entry(&config);
    assert_ne!(verified["restore_keys"], fresh["restore_keys"]);
    assert_eq!(
        fresh["source_freshness"],
        "mtime-after-compatible-restore/v1"
    );
    assert_eq!(fresh["save_on_failure"], true);
    assert_eq!(fresh["content_verification"], "producer-manifest/v1");
    fs::write(root.join(".git/commondir"), b"elsewhere").unwrap();
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_OWNERSHIP: this cache transport requires a primary Git checkout"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn plan_excludes_both_probe_executable_and_reported_file_from_outputs() {
    let (host, mut config) = fixture();
    let root = fs::canonicalize(host.path()).unwrap();
    fs::create_dir(root.join("tools")).unwrap();
    let probe = root.join("tools/probe");
    fs::hard_link(env!("CARGO_BIN_EXE_chrono-cache-test-probe"), &probe).unwrap();
    config["inputs"]["compiler"] = json!({"kind":"command","command":{
        "program":probe,"args":["file",root.join("compiler")],"env":{},
        "timeout_seconds":2,"output_limit_bytes":4096},"inherit":[],"result":"file-path"});
    for path in ["tools", "compiler"] {
        config["artifacts"]["target"]["path"] = json!(path);
        register_artifacts(&root, &config);
        let err = plan(&root, &config, "check.one").unwrap_err();
        assert!(
            err.contains(
                "E_CACHE_PATH: registered input compiler is inside a selected cache artifact"
            ),
            "{err}"
        );
    }
    assert_eq!(fs::read(root.join("compiler")).unwrap(), b"compiler-one");
}
