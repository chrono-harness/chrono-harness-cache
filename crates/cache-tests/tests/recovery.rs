#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{expect_cache_true, policy};
#[cfg(not(verus_keep_ghost))]
use chrono_cache::verified_planner as policy;
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(super) use super::cache_host::recover;
#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
fn bind_installed_planner(plan: &mut Value) {
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"));
    plan["planner"]["executable"] = json!(fs::canonicalize(binary).unwrap());
    plan["planner"]["sha256"] = json!(hex::encode(Sha256::digest(fs::read(binary).unwrap())));
    plan["planner"]["bytes"] = json!(fs::metadata(binary).unwrap().len());
}

#[cfg(not(verus_keep_ghost))]
fn recovery_host() -> (Host, Value, Value) {
    let (root, mut config) = fixture();
    fs::create_dir(root.path().join(".git")).unwrap();
    config["require_primary_checkout"] = json!(true);
    let before = plan(root.path(), &config, "check.one").unwrap();
    config["recover_failed_restores"] = json!(true);
    let mut prepared = plan(root.path(), &config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    assert_eq!(before["caches"], prepared["caches"]);
    fs::create_dir_all(root.path().join(".chrono-harness/state/restore")).unwrap();
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    fs::write(
        root.path().join(".chrono-harness/state/restore/plan.json"),
        serde_json::to_vec(&prepared).unwrap(),
    )
    .unwrap();
    fs::create_dir_all(root.path().join("out/project")).unwrap();
    fs::write(root.path().join("out/project/partial"), b"partial archive").unwrap();
    fs::create_dir_all(root.path().join("out/other")).unwrap();
    fs::write(root.path().join("out/other/keep"), b"other consumer").unwrap();
    (root, config, prepared)
}

#[cfg(not(verus_keep_ghost))]
fn adopt_source_refresh(root: &Path, config: &mut Value) -> Value {
    config["caches"]["project"]["refresh_sources"] = json!(true);
    let mut prepared = plan(root, config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    for (path, value) in [
        (".chrono-harness/cache.json", config.clone()),
        (".chrono-harness/state/restore/plan.json", prepared.clone()),
    ] {
        fs::write(root.join(path), serde_json::to_vec(&value).unwrap()).unwrap();
    }
    prepared
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn source_refresh_is_local_to_compatible_hits_and_replay_keeps_later_timestamps() {
    use std::time::{Duration, SystemTime};
    let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1);
    let future = SystemTime::now() + Duration::from_secs(7200);
    for reason in ["compatible", "exact", "skipped", "failure"] {
        let (root, mut config, original) = recovery_host();
        let prepared = adopt_source_refresh(root.path(), &mut config);
        assert_ne!(
            original["caches"]["project"]["restore_keys"],
            prepared["caches"]["project"]["restore_keys"]
        );
        let source = root.path().join("source");
        fs::File::open(&source).unwrap().set_modified(old).unwrap();
        fs::File::open(root.path().join("out/project/partial"))
            .unwrap()
            .set_modified(future)
            .unwrap();
        let compiler = root.path().join("compiler");
        let unchanged = fs::metadata(&compiler).unwrap().modified().unwrap();
        let key = if reason == "exact" {
            prepared["caches"]["project"]["key"]
                .as_str()
                .unwrap()
                .to_owned()
        } else {
            format!(
                "{}another-source",
                prepared["caches"]["project"]["restore_keys"][0]
                    .as_str()
                    .unwrap()
            )
        };
        let outcome = if matches!(reason, "compatible" | "exact") {
            "success"
        } else {
            reason
        };
        let steps =
            json!({"cache_0_restore":{"outcome":outcome,"outputs":{"cache-matched-key":key}}});
        let output = recover(root.path(), &steps);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let changed = fs::metadata(&source).unwrap().modified().unwrap();
        if reason == "compatible" {
            assert!(changed > future);
            assert!(root.path().join("out/project/partial").exists());
            assert_eq!(
                result(root.path())["caches"]["project"]["source_freshness"]["status"],
                "refreshed"
            );
            fs::File::open(&source).unwrap().set_modified(old).unwrap();
            assert!(recover(root.path(), &steps).status.success());
            assert_eq!(fs::metadata(&source).unwrap().modified().unwrap(), old);
        } else {
            assert_eq!(changed, old, "{reason}");
        }
        assert_eq!(fs::read(&source).unwrap(), b"source-one");
        assert_eq!(
            fs::metadata(&compiler).unwrap().modified().unwrap(),
            unchanged
        );
        assert_eq!(
            fs::read(root.path().join("out/other/keep")).unwrap(),
            b"other consumer"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn changed_transitive_member_stops_refresh_before_the_first_source_is_touched() {
    let (host, mut config, _) = recovery_host();
    let root = host.path();
    config["inputs"]["source"] = json!({"kind":"registered-files",
        "registry":".chrono-harness/FILEMAP.json","node":"app","edges":["compile"]});
    let registry = json!({"schema_version":2,"project_edges":[
        {"from":"dep","to":"lib","kind":"compile"},
        {"from":"lib","to":"app","kind":"compile"}],
        "files":[
            {"path":"source","edges":[{"kind":"compile","to":"app"}]},
            {"path":"transitive","edges":[{"kind":"compile","to":"dep"}]}]});
    fs::write(
        root.join(".chrono-harness/FILEMAP.json"),
        registry.to_string(),
    )
    .unwrap();
    fs::write(root.join("transitive"), b"before").unwrap();
    let prepared = adopt_source_refresh(root, &mut config);
    let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1);
    let first = root.join("source");
    fs::File::open(&first).unwrap().set_modified(old).unwrap();
    fs::write(root.join("transitive"), b"after!").unwrap();
    let prefix = prepared["caches"]["project"]["restore_keys"][0]
        .as_str()
        .unwrap();
    let output = recover(
        root,
        &json!({"cache_0_restore":{"outcome":"success",
        "outputs":{"cache-matched-key":format!("{prefix}older-source")}}}),
    );
    assert!(!output.status.success(), "{output:?}");
    let report = result(root);
    let error = report["error"].as_str().unwrap();
    assert!(
        error.contains("current input differs") && error.contains("transitive"),
        "{error}"
    );
    assert_eq!(fs::metadata(first).unwrap().modified().unwrap(), old);
    assert_eq!(
        fs::read(root.join("out/project/partial")).unwrap(),
        b"partial archive"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_source_refresh_rejects_changed_inputs_before_any_mutation() {
    for changed in [false, true] {
        let (root, mut config, _) = recovery_host();
        config["inputs"]["source"] = json!({"kind":"registered-files","registry":".chrono-harness/FILEMAP.json","node":"project:product","edges":["compile"]});
        fs::write(root.path().join(".chrono-harness/FILEMAP.json"), serde_json::to_vec(&json!({"schema_version":2,"project_edges":[],"files":[{"path":"source","edges":[{"kind":"compile","to":"project:product"}]}]})).unwrap()).unwrap();
        let prepared = adopt_source_refresh(root.path(), &mut config);
        if changed {
            fs::write(root.path().join("source"), b"new input after plan").unwrap();
        }
        let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1);
        fs::File::open(root.path().join("source"))
            .unwrap()
            .set_modified(old)
            .unwrap();
        let key = format!(
            "{}older-source",
            prepared["caches"]["project"]["restore_keys"][0]
                .as_str()
                .unwrap()
        );
        let output = recover(
            root.path(),
            &json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":key}}}),
        );
        assert_eq!(
            output.status.success(),
            !changed,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        if changed {
            assert!(
                result(root.path())["error"]
                    .as_str()
                    .unwrap()
                    .contains("current input differs")
            );
            assert_eq!(
                fs::metadata(root.path().join("source"))
                    .unwrap()
                    .modified()
                    .unwrap(),
                old
            );
        } else {
            assert!(
                fs::metadata(root.path().join("source"))
                    .unwrap()
                    .modified()
                    .unwrap()
                    > old
            );
        }
        assert!(root.path().join("out/project/partial").exists());
    }
}

#[cfg(not(verus_keep_ghost))]
fn result(root: &Path) -> Value {
    let pointer: Value = serde_json::from_slice(
        &fs::read(root.join(".chrono-harness/state/restore/recovery.json")).unwrap(),
    )
    .unwrap();
    let raw = fs::read(root.join(pointer["path"].as_str().unwrap())).unwrap();
    assert_eq!(pointer["sha256"], hex::encode(Sha256::digest(&raw)));
    serde_json::from_slice(&raw).unwrap()
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_restore_clears_only_its_registered_artifacts_and_does_not_repeat_after_build() {
    let (root, _, _) = recovery_host();
    let log_dir = ".chrono-harness/state/recovery-logs/";
    fs::write(
        root.path().join(".chrono-harness/logging.json"),
        serde_json::to_vec(&json!({
            "schema":"chrono-runtime-logging/v1","level":"warn","directory":log_dir,
            "max_bytes":8192,"max_files":2,"stderr":false
        }))
        .unwrap(),
    )
    .unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(
        root.path().join("source"),
        root.path().join("out/project/source-alias"),
    )
    .unwrap();
    let steps =
        json!({"cache_0_restore":{"outcome":"failure","conclusion":"success","outputs":{}}});
    let recovered = recover(root.path(), &steps);
    assert!(
        recovered.status.success(),
        "{}",
        String::from_utf8_lossy(&recovered.stderr)
    );
    assert!(!root.path().join("out/project").exists());
    assert_eq!(
        fs::read(root.path().join("out/other/keep")).unwrap(),
        b"other consumer"
    );
    assert_eq!(fs::read(root.path().join("source")).unwrap(), b"source-one");
    let report = result(root.path());
    assert_eq!(report["status"], "recovered");
    let pointer: Value = serde_json::from_slice(&recovered.stdout).unwrap();
    let log = fs::read_dir(root.path().join(log_dir))
        .unwrap()
        .next()
        .unwrap()
        .unwrap();
    let log = fs::read_to_string(log.path()).unwrap();
    let fields = log
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .map(|frame| frame["event"]["new_event"]["values"].clone())
        .find(|values| values["event_id"]["string"] == "cache.restore.recovered")
        .expect("recovery must reach the adopted diagnostics sink");
    assert_eq!(fields["cache_id"]["string"], "project");
    assert_eq!(fields["restore_outcome"]["string"], "failure");
    assert_eq!(
        fields["reason"]["string"],
        report["caches"]["project"]["reason"]
    );
    assert_eq!(fields["action"]["string"], "discarded");
    assert_eq!(fields["report_path"]["string"], pointer["report"]["path"]);
    assert_eq!(
        fields["report_sha256"]["string"],
        pointer["report"]["sha256"]
    );
    assert_eq!(
        report["caches"]["project"]["restore"],
        steps["cache_0_restore"]
    );
    assert_eq!(
        report["caches"]["project"]["artifacts"][0]["status"],
        "removed"
    );
    let original = fs::read(
        root.path()
            .join(report["native_steps"]["path"].as_str().unwrap()),
    )
    .unwrap();
    assert_eq!(serde_json::from_slice::<Value>(&original).unwrap(), steps);
    fs::create_dir_all(root.path().join("out/project")).unwrap();
    fs::write(root.path().join("out/project/new-build"), b"new build").unwrap();
    let replay = recover(root.path(), &steps);
    assert!(replay.status.success());
    assert_eq!(result(root.path()), report);
    assert_eq!(
        fs::read(root.path().join("out/project/new-build")).unwrap(),
        b"new build"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn successful_or_skipped_restore_keeps_outputs_and_missing_observations_fail() {
    for outcome in [
        Some("success"),
        Some("skipped"),
        Some("cancelled"),
        Some("unknown"),
        None,
    ] {
        let (root, _, _) = recovery_host();
        let steps = outcome
            .map(|s| json!({"cache_0_restore":{"outcome":s}}))
            .unwrap_or(json!({}));
        let output = recover(root.path(), &steps);
        let allowed = matches!(outcome, Some("success" | "skipped"));
        assert_eq!(
            output.status.success(),
            allowed,
            "{outcome:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            fs::read(root.path().join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        assert_eq!(
            result(root.path())["status"],
            if allowed { "not-required" } else { "failed" }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn adopt_unconfirmed_recovery(root: &Path, config: &mut Value, original: &Value) {
    config["recover_unconfirmed_restores"] = json!(true);
    let mut prepared = plan(root, config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    assert_eq!(prepared["caches"], original["caches"]);
    assert_eq!(prepared["recovery"]["unconfirmed"], true);
    for (path, value) in [
        (".chrono-harness/cache.json", config.clone()),
        (".chrono-harness/state/restore/plan.json", prepared),
    ] {
        fs::write(root.join(path), serde_json::to_vec(&value).unwrap()).unwrap();
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn unconfirmed_success_discards_partial_outputs_and_retains_original_uncertainty() {
    for matched in [None, Some(""), Some("unregistered-key")] {
        let (root, mut config, prepared) = recovery_host();
        adopt_unconfirmed_recovery(root.path(), &mut config, &prepared);
        let mut restore = json!({"outcome":"success","conclusion":"success","outputs":{}});
        if let Some(key) = matched {
            restore["outputs"]["cache-matched-key"] = json!(key);
        }
        let steps = json!({"cache_0_restore":restore});
        let output = recover(root.path(), &steps);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!root.path().join("out/project").exists(), "{matched:?}");
        assert_eq!(
            fs::read(root.path().join("out/other/keep")).unwrap(),
            b"other consumer"
        );
        assert_eq!(fs::read(root.path().join("source")).unwrap(), b"source-one");
        let report = result(root.path());
        assert_eq!(report["status"], "recovered");
        assert_eq!(report["caches"]["project"]["restore"], restore);
        let reason = if matched == Some("unregistered-key") {
            "incompatible"
        } else {
            "miss-or-unavailable"
        };
        assert_eq!(report["caches"]["project"]["reason"], reason);
        fs::create_dir_all(root.path().join("out/project")).unwrap();
        fs::write(root.path().join("out/project/rebuilt"), b"rebuilt").unwrap();
        assert!(recover(root.path(), &steps).status.success());
        assert_eq!(
            fs::read(root.path().join("out/project/rebuilt")).unwrap(),
            b"rebuilt"
        );
        let original = fs::read(
            root.path()
                .join(report["native_steps"]["path"].as_str().unwrap()),
        )
        .unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(&original).unwrap(),
            json!({"cache_0_restore":restore})
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn unconfirmed_recovery_keeps_matching_hits_and_rejects_missing_or_malformed_observations() {
    for kind in [
        "exact",
        "compatible",
        "skipped",
        "missing",
        "cancelled",
        "malformed",
    ] {
        let (root, mut config, prepared) = recovery_host();
        adopt_unconfirmed_recovery(root.path(), &mut config, &prepared);
        let cache = &prepared["caches"]["project"];
        let mut restore = json!({"outcome":"success","outputs":{}});
        match kind {
            "exact" => restore["outputs"]["cache-matched-key"] = cache["key"].clone(),
            "compatible" => {
                restore["outputs"]["cache-matched-key"] = json!(format!(
                    "{}old-source",
                    cache["restore_keys"][0].as_str().unwrap()
                ))
            }
            "skipped" => restore["outcome"] = json!("skipped"),
            "missing" => restore = Value::Null,
            "cancelled" => restore["outcome"] = json!("cancelled"),
            "malformed" => restore["outputs"]["cache-matched-key"] = json!(123),
            _ => unreachable!(),
        }
        let output = recover(root.path(), &json!({"cache_0_restore":restore}));
        let allowed = matches!(kind, "exact" | "compatible" | "skipped");
        assert_eq!(
            output.status.success(),
            allowed,
            "{kind}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            fs::read(root.path().join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        assert_eq!(
            result(root.path())["status"],
            if allowed { "not-required" } else { "failed" }
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn unconfirmed_recovery_requires_failed_restore_adoption_and_keeps_cold_miss_uncertain() {
    let (root, mut config, prepared) = recovery_host();
    config["recover_unconfirmed_restores"] = json!(true);
    config["recover_failed_restores"] = json!(false);
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("adopted failed-restore recovery")
    );
    config["recover_failed_restores"] = json!(true);
    config["require_primary_checkout"] = json!(false);
    assert!(
        plan(root.path(), &config, "check.one")
            .unwrap_err()
            .contains("primary-checkout")
    );
    config["require_primary_checkout"] = json!(true);
    adopt_unconfirmed_recovery(root.path(), &mut config, &prepared);
    fs::remove_dir_all(root.path().join("out/project")).unwrap();
    let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{}}});
    let output = recover(root.path(), &steps);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "a cold miss without leftover outputs is not a diagnosed restore error"
    );
    let report = result(root.path());
    assert_eq!(report["caches"]["project"]["reason"], "miss-or-unavailable");
    assert_eq!(
        report["caches"]["project"]["artifacts"][0]["status"],
        "absent"
    );
    assert!(!root.path().join("out/project").exists());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn changed_registration_and_symlinked_outputs_preserve_original_failure_without_discard() {
    for alter in ["registration", "output", "unfinished"] {
        let (root, mut config, _) = recovery_host();
        match alter {
            "registration" => {
                config["artifacts"]["target"]["path"] = json!("source");
                fs::write(
                    root.path().join(".chrono-harness/cache.json"),
                    serde_json::to_vec(&config).unwrap(),
                )
                .unwrap();
            }
            "output" => {
                fs::rename(
                    root.path().join("out/project"),
                    root.path().join("out/retained"),
                )
                .unwrap();
                #[cfg(unix)]
                std::os::unix::fs::symlink("retained", root.path().join("out/project")).unwrap();
            }
            "unfinished" => fs::write(
                root.path()
                    .join(".chrono-harness/state/restore/recovery-intent.json"),
                b"original interrupted intent",
            )
            .unwrap(),
            _ => unreachable!(),
        }
        let output = recover(
            root.path(),
            &json!({"cache_0_restore":{"outcome":"failure"}}),
        );
        assert!(!output.status.success(), "{alter}");
        assert_eq!(fs::read(root.path().join("source")).unwrap(), b"source-one");
        assert_eq!(
            fs::read(root.path().join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        if alter != "unfinished" {
            assert_eq!(result(root.path())["status"], "failed");
        }
    }
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn partial_cleanup_failure_retains_each_result_and_refuses_a_second_deletion() {
    let (root, mut config, _) = recovery_host();
    config["artifacts"]["zz-socket"] = json!({
        "owner":"project","path":"out/socket"
    });
    config["caches"]["project"]["artifacts"] = json!(["target", "zz-socket"]);
    register_artifacts(root.path(), &config);
    let mut prepared = plan(root.path(), &config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    fs::write(
        root.path().join(".chrono-harness/state/restore/plan.json"),
        serde_json::to_vec(&prepared).unwrap(),
    )
    .unwrap();
    // A relative socket name keeps the fixture within SUN_LEN even when the
    // registered temporary root is long. Only the child's cwd changes.
    let socket = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-probe"))
        .current_dir(root.path())
        .args(["socket", "out/socket"])
        .output()
        .unwrap();
    assert!(
        socket.status.success(),
        "{}",
        String::from_utf8_lossy(&socket.stderr)
    );
    let steps = json!({"cache_0_restore":{"outcome":"failure"}});
    let failed = recover(root.path(), &steps);
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("neither a regular file"));
    assert!(!root.path().join("out/project").exists());
    assert!(root.path().join("out/socket").exists());
    let original = result(root.path());
    assert_eq!(original["status"], "failed");
    let artifacts = &original["caches"]["project"]["artifacts"];
    assert_eq!(artifacts[0]["status"], "removed");
    assert_eq!(artifacts[1]["status"], "failed");
    fs::create_dir(root.path().join("out/project")).unwrap();
    fs::write(root.path().join("out/project/new-build"), b"new build").unwrap();
    let repeated = recover(root.path(), &steps);
    assert!(!repeated.status.success());
    assert!(String::from_utf8_lossy(&repeated.stderr).contains("previous attempt failed"));
    assert_eq!(result(root.path()), original);
    assert_eq!(
        fs::read(root.path().join("out/project/new-build")).unwrap(),
        b"new build"
    );
}

#[cfg(not(verus_keep_ghost))]
fn verified_host() -> (Host, Value, Value) {
    let (root, mut config, _) = recovery_host();
    config["recover_unconfirmed_restores"] = json!(true);
    config["caches"]["project"]["verify_contents"] = json!(true);
    let mut prepared = plan(root.path(), &config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    fs::write(
        root.path().join(".chrono-harness/cache.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    fs::write(
        root.path().join(".chrono-harness/state/restore/plan.json"),
        serde_json::to_vec(&prepared).unwrap(),
    )
    .unwrap();
    (root, config, prepared)
}

#[cfg(not(verus_keep_ghost))]
fn seal(root: &Path, steps: &Value) -> std::process::Output {
    seal_plan(
        root,
        steps,
        ".chrono-harness/state/restore/plan.json",
        Some("project"),
    )
}

#[cfg(not(verus_keep_ghost))]
fn seal_plan(root: &Path, steps: &Value, plan: &str, cache: Option<&str>) -> std::process::Output {
    let mut command = Command::new(Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli")));
    command.args([
        "seal",
        "--host-root",
        root.to_str().unwrap(),
        "--config",
        ".chrono-harness/cache.json",
        "--plan",
        plan,
        "--steps-env",
        "CACHE_PRODUCER_STEPS",
        "--work",
        "work",
        "--github-output",
        root.join(".chrono-harness/state/restore/seal-output")
            .to_str()
            .unwrap(),
    ]);
    if let Some(cache) = cache {
        command.args(["--cache", cache]);
    }
    command
        .env(
            "CACHE_PRODUCER_STEPS",
            serde_json::to_string(steps).unwrap(),
        )
        .output()
        .unwrap()
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_seal_records_absent_artifacts_without_authorizing_save() {
    for missing in ["target", "second", "both"] {
        let (root, mut config, _) = verified_host();
        config["artifacts"]["second"] = json!({"owner":"project","path":"out/second"});
        config["caches"]["project"]["artifacts"] = json!(["target", "second"]);
        register_artifacts(root.path(), &config);
        let mut prepared = plan(root.path(), &config, "check.one").unwrap();
        bind_installed_planner(&mut prepared);
        for (path, value) in [
            (".chrono-harness/cache.json", &config),
            (".chrono-harness/state/restore/plan.json", &prepared),
        ] {
            fs::write(root.path().join(path), serde_json::to_vec(value).unwrap()).unwrap();
        }
        fs::create_dir_all(root.path().join("out/second")).unwrap();
        fs::write(root.path().join("out/second/keep"), b"compiled output").unwrap();
        let mut absent = serde_json::Map::new();
        for (id, path) in [("target", "out/project"), ("second", "out/second")] {
            if missing == id || missing == "both" {
                fs::remove_dir_all(root.path().join(path)).unwrap();
                absent.insert(id.into(), json!(path));
            }
        }
        let steps = json!({"work":{"outcome":"success"}});
        let output = seal(root.path(), &steps);
        assert!(
            output.status.success(),
            "{missing}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let sealed: Value = serde_json::from_slice(&output.stdout).unwrap();
        let observation = &sealed["observation"]["caches"]["project"];
        assert_eq!(observation["status"], "unavailable");
        assert_eq!(observation["reason"], "artifact-absent");
        assert_eq!(observation["absent_artifacts"], json!(absent));
        assert_eq!(observation["producer_outcome"], "success");
        assert_eq!(
            fs::read(
                root.path()
                    .join(".chrono-harness/state/restore/seal-output")
            )
            .unwrap(),
            b""
        );
        for path in ["out/project", "out/second"] {
            assert!(
                !root
                    .path()
                    .join(path)
                    .join(".chrono-cache-content-v1.json")
                    .exists()
            );
        }
        let rejected = seal(root.path(), &json!({"work":{"outcome":"failure"}}));
        assert!(!rejected.status.success());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("no accepted outcome"));

        // The ordinary complete seal must also release its enrolled plan.
        let plan = ".chrono-harness/state/cache/absent/plan.json";
        let managed = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args([
                "plan",
                "--host-root",
                root.path().to_str().unwrap(),
                "--config",
                ".chrono-harness/cache.json",
                "--consumer",
                "check.one",
                "--plan-output",
                plan,
            ])
            .output()
            .unwrap();
        assert!(
            managed.status.success(),
            "{}",
            String::from_utf8_lossy(&managed.stderr)
        );
        let complete = seal_plan(root.path(), &steps, plan, None);
        assert!(
            complete.status.success(),
            "{}",
            String::from_utf8_lossy(&complete.stderr)
        );
        let completed: Value = serde_json::from_slice(&complete.stdout).unwrap();
        assert_eq!(
            completed["observation"]["caches"]["project"]["status"],
            "unavailable"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_seal_refuses_present_invalid_artifact_roots() {
    for kind in ["file", "symlink"] {
        let (root, _, _) = verified_host();
        let target = root.path().join("out/project");
        fs::remove_dir_all(&target).unwrap();
        if kind == "file" {
            fs::write(&target, b"not a directory").unwrap();
        } else {
            std::os::unix::fs::symlink("other", &target).unwrap();
        }
        let output = seal(root.path(), &json!({"work":{"outcome":"success"}}));
        assert!(!output.status.success(), "{kind}");
        assert!(
            !root
                .path()
                .join("out/other/.chrono-cache-content-v1.json")
                .exists()
        );
        assert!(
            !root
                .path()
                .join(".chrono-harness/state/restore/seal-output")
                .exists()
        );
    }
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn seal_and_recover_share_the_nested_inventory_and_reject_a_socket() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let (root, _, prepared) = verified_host();
    let artifact = root.path().join("out/project");
    let nested = artifact.join("nested");
    fs::create_dir(&nested).unwrap();
    let marker_name = ".chrono-cache-content-v1.json";
    fs::write(artifact.join(marker_name), b"old root manifest").unwrap();
    let nested_marker = nested.join(marker_name);
    fs::write(&nested_marker, b"nested marker").unwrap();
    fs::set_permissions(&nested_marker, fs::Permissions::from_mode(0o754)).unwrap();
    symlink("../absent", nested.join("link")).unwrap();
    let steps = json!({"work":{"outcome":"success"}});
    let create_socket = || {
        let output = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-probe"))
            .current_dir(&artifact)
            .args(["socket", "socket"])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    create_socket();
    let refused = seal(root.path(), &steps);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("unsupported cache content type"));
    assert_eq!(
        fs::read(artifact.join(marker_name)).unwrap(),
        b"old root manifest"
    );
    fs::remove_file(artifact.join("socket")).unwrap();

    let sealed = seal(root.path(), &steps);
    assert!(
        sealed.status.success(),
        "{}",
        String::from_utf8_lossy(&sealed.stderr)
    );
    let manifest: Value =
        serde_json::from_slice(&fs::read(artifact.join(marker_name)).unwrap()).unwrap();
    let files = manifest["files"].as_object().unwrap();
    assert!(!files.contains_key(marker_name));
    assert_eq!(files[""], json!({"kind":"directory"}));
    assert_eq!(files["nested"], json!({"kind":"directory"}));
    assert_eq!(
        files["nested/link"],
        json!({"kind":"symlink","target":"../absent"})
    );
    assert_eq!(
        files[&format!("nested/{marker_name}")],
        json!({
            "kind":"file","bytes":13,"executable":0o110,
            "sha256":hex::encode(Sha256::digest(b"nested marker"))
        })
    );

    create_socket();
    let restore = json!({"cache_0_restore":{"outcome":"success","outputs":{
        "cache-matched-key":prepared["caches"]["project"]["key"]
    }}});
    let recovered = recover(root.path(), &restore);
    assert!(
        recovered.status.success(),
        "{}",
        String::from_utf8_lossy(&recovered.stderr)
    );
    assert_eq!(
        result(root.path())["caches"]["project"]["verification"]["status"],
        "unusable"
    );
    assert!(!artifact.exists());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn verified_hit_requires_producer_seal_and_retains_mismatched_content_before_recovery() {
    for mutation in [
        "none",
        "changed",
        "missing",
        "extra",
        "mode",
        "wrong-producer",
        "wrong-key",
        "malformed-manifest",
        "missing-manifest",
    ] {
        let (root, _, prepared) = verified_host();
        let sealed = seal(root.path(), &json!({"work":{"outcome":"success"}}));
        assert!(
            sealed.status.success(),
            "{}",
            String::from_utf8_lossy(&sealed.stderr)
        );
        let marker = root
            .path()
            .join("out/project/.chrono-cache-content-v1.json");
        match mutation {
            "changed" => {
                fs::write(root.path().join("out/project/partial"), b"altered content").unwrap()
            }
            "missing" => fs::remove_file(root.path().join("out/project/partial")).unwrap(),
            "extra" => fs::write(root.path().join("out/project/extra"), b"unbound output").unwrap(),
            "mode" => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    fs::set_permissions(
                        root.path().join("out/project/partial"),
                        fs::Permissions::from_mode(0o755),
                    )
                    .unwrap();
                }
            }
            "wrong-producer" => {
                let mut value: Value = serde_json::from_slice(&fs::read(&marker).unwrap()).unwrap();
                value["producer"] = json!("other.operation");
                fs::write(&marker, serde_json::to_vec(&value).unwrap()).unwrap();
            }
            "wrong-key" => {
                let mut value: Value = serde_json::from_slice(&fs::read(&marker).unwrap()).unwrap();
                value["key"] = json!("incompatible-source-key");
                fs::write(&marker, serde_json::to_vec(&value).unwrap()).unwrap();
            }
            "malformed-manifest" => fs::write(&marker, b"partial manifest").unwrap(),
            "missing-manifest" => fs::remove_file(&marker).unwrap(),
            _ => (),
        }
        let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":prepared["caches"]["project"]["key"]}}});
        let recovered = recover(root.path(), &steps);
        assert!(
            recovered.status.success(),
            "{mutation}: {}",
            String::from_utf8_lossy(&recovered.stderr)
        );
        let report = result(root.path());
        assert_eq!(
            report["caches"]["project"]["restore"],
            steps["cache_0_restore"]
        );
        assert_eq!(
            report["caches"]["project"]["verification"]["status"],
            if mutation == "none" {
                "matched"
            } else {
                "unusable"
            }
        );
        assert_eq!(root.path().join("out/project").exists(), mutation == "none");
        if mutation != "none" {
            let original = &report["caches"]["project"]["verification"]["original"];
            assert!(
                root.path()
                    .join(original["path"].as_str().unwrap())
                    .is_file()
            );
            // Completed recovery must preserve the output of the subsequent registered build.
            fs::create_dir_all(root.path().join("out/project")).unwrap();
            fs::write(root.path().join("out/project/rebuilt"), b"candidate").unwrap();
            assert!(recover(root.path(), &steps).status.success());
            assert!(root.path().join("out/project/rebuilt").is_file());
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_seal_refuses_failure_and_compatible_restore_checks_original_source_key() {
    let (root, config, prepared) = verified_host();
    let rejected = seal(
        root.path(),
        &json!({"work":{"outcome":"failure","conclusion":"success"}}),
    );
    assert!(!rejected.status.success());
    assert!(
        !root
            .path()
            .join("out/project/.chrono-cache-content-v1.json")
            .exists()
    );
    assert!(
        seal(root.path(), &json!({"work":{"outcome":"success"}}))
            .status
            .success()
    );
    fs::write(root.path().join("source"), b"candidate-source-two").unwrap();
    let mut candidate = plan(root.path(), &config, "check.one").unwrap();
    bind_installed_planner(&mut candidate);
    assert_ne!(
        prepared["caches"]["project"]["key"],
        candidate["caches"]["project"]["key"]
    );
    assert_eq!(
        prepared["caches"]["project"]["restore_keys"],
        candidate["caches"]["project"]["restore_keys"]
    );
    fs::write(
        root.path().join(".chrono-harness/state/restore/plan.json"),
        serde_json::to_vec(&candidate).unwrap(),
    )
    .unwrap();
    let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":prepared["caches"]["project"]["key"]}}});
    assert!(recover(root.path(), &steps).status.success());
    assert_eq!(
        result(root.path())["caches"]["project"]["verification"]["status"],
        "matched"
    );
    assert!(root.path().join("out/project/partial").is_file());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn opted_in_failed_producer_seals_bytes_and_preserves_the_original_failure() {
    for outcome in [
        json!("success"),
        json!("failure"),
        json!("skipped"),
        json!("cancelled"),
        json!("unknown"),
        json!("success\n"),
        json!(""),
        Value::Null,
        json!(true),
    ] {
        let (root, mut config, original) = verified_host();
        config["caches"]["project"]["save_on_failure"] = json!(true);
        let mut prepared = plan(root.path(), &config, "check.one").unwrap();
        bind_installed_planner(&mut prepared);
        assert_eq!(
            original["caches"]["project"]["key"],
            prepared["caches"]["project"]["key"]
        );
        assert_eq!(prepared["caches"]["project"]["save_on_failure"], true);
        for (path, value) in [
            (".chrono-harness/cache.json", &config),
            (".chrono-harness/state/restore/plan.json", &prepared),
        ] {
            fs::write(root.path().join(path), serde_json::to_vec(value).unwrap()).unwrap();
        }
        if outcome == "failure" {
            let github_output = root
                .path()
                .join(".chrono-harness/state/restore/github-output");
            let output = Command::new(Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli")))
                .args([
                    "plan",
                    "--host-root",
                    root.path().to_str().unwrap(),
                    "--config",
                    ".chrono-harness/cache.json",
                    "--consumer",
                    "check.one",
                    "--github-output",
                    github_output.to_str().unwrap(),
                ])
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                fs::read_to_string(github_output)
                    .unwrap()
                    .contains("cache_0_save_on_failure=true\n")
            );
        }
        // conclusion may be rewritten by continue-on-error; only outcome is authoritative.
        let steps = json!({"work":{"outcome":outcome,"conclusion":"success"}});
        let output = seal(root.path(), &steps);
        let accepted = outcome == "success" || outcome == "failure";
        assert_eq!(
            output.status.success(),
            accepted,
            "{outcome}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let marker = root
            .path()
            .join("out/project/.chrono-cache-content-v1.json");
        assert_eq!(marker.exists(), accepted);
        if !accepted {
            continue;
        }
        let sealed: Value = serde_json::from_slice(&output.stdout).unwrap();
        let report = &sealed["observation"];
        assert_eq!(report["caches"]["project"]["producer_step"], "work");
        assert_eq!(report["caches"]["project"]["producer_outcome"], outcome);
        let original_steps = root
            .path()
            .join(report["native_steps"]["path"].as_str().unwrap());
        assert_eq!(
            fs::read(original_steps).unwrap(),
            serde_json::to_vec(&steps).unwrap()
        );
        let restored = recover(
            root.path(),
            &json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":prepared["caches"]["project"]["key"]}}}),
        );
        assert!(
            restored.status.success(),
            "{}",
            String::from_utf8_lossy(&restored.stderr)
        );
        assert_eq!(
            result(root.path())["caches"]["project"]["verification"]["status"],
            "matched"
        );
        assert_eq!(
            fs::read(root.path().join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        assert_eq!(
            prepared["caches"]["project"]["handling"],
            "registered-build-required"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_producer_saving_requires_content_verification() {
    let (_, mut config, _) = verified_host();
    config["caches"]["project"]["save_on_failure"] = json!(true);
    config["caches"]["project"]["verify_contents"] = json!(false);
    let parsed = serde_json::from_value::<chrono_cache::Config>(config).unwrap();
    let error = chrono_cache::validate(&parsed).unwrap_err();
    assert!(
        error.contains("save_on_failure requires content verification"),
        "{error}"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retired_acceptance_registration_and_cli_fail_without_changing_outputs() {
    let (root, mut config, _) = verified_host();
    config["acceptance_fixtures"] = json!({"native-unusable":{
        "method":"remove-producer-manifest/v1","consumer":"check.one","caches":["project"]}});
    assert!(serde_json::from_value::<chrono_cache::Config>(config).is_err());
    let output = Command::new(Path::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli")))
        .args(["acceptance-fixture", "--host-root"])
        .arg(root.path())
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(root.path().join("out/project/partial").is_file());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn regular_file_checks_the_lookup_and_open_handle_before_streaming() {
    use std::cell::RefCell;
    for (fault, expected) in [
        ("lookup", "lookup"),
        ("path-type", "not regular"),
        ("open", "open"),
        ("metadata", "metadata"),
        ("handle-type", "not regular"),
        ("stream", "stream"),
        ("", ""),
    ] {
        let trace = RefCell::new(Vec::new());
        let step = |name: &'static str| {
            trace.borrow_mut().push(name);
            if fault == name {
                Err(name.to_string())
            } else {
                Ok(())
            }
        };
        let result = policy::read_regular(
            step("lookup").map(|_| fault != "path-type"),
            || step("open").map(|_| 42u8),
            |file| {
                assert_eq!(*file, 42);
                step("metadata").map(|_| fault != "handle-type")
            },
            |file| {
                assert_eq!(file, 42);
                step("stream").map(|_| (17, 0u64))
            },
            || "not regular".to_string(),
        );
        if expected.is_empty() {
            assert_eq!(result, Ok((17, 0)));
        } else {
            assert_eq!(result.unwrap_err(), expected);
        }
        let n = match fault {
            "lookup" | "path-type" => 1,
            "open" => 2,
            "metadata" | "handle-type" => 3,
            _ => 4,
        };
        assert_eq!(
            trace.into_inner(),
            &["lookup", "open", "metadata", "stream"][..n]
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn missing_address_or_publication_error_stops_the_manifest_prefix() {
    use policy::content_preflight::{map_manifests, publish_marker};
    use std::cell::RefCell;
    for fault in ["path", "encoding", "prepare", "write", "retain", ""] {
        let trace = RefCell::new(Vec::new());
        let rows = [
            ("first", &1u8, Some("out/a")),
            ("second", &2, (fault != "path").then_some("out/b")),
            ("last", &3, Some("out/c")),
        ];
        let result = map_manifests(&rows, 0u8, |prev, _, data, relative| {
            assert_eq!(prev + 1, *data);
            let stage = |name: &'static str| {
                trace.borrow_mut().push((*data, name));
                if *data == 2 && name == fault {
                    Err(format!("first {name}/λ\0"))
                } else {
                    Ok(())
                }
            };
            let original = publish_marker(
                stage("encoding").map(|_| vec![*data, 0, 255]),
                || stage("prepare").map(|_| relative),
                |path, bytes| {
                    assert_eq!(path, relative);
                    assert_eq!(bytes, &[*data, 0, 255]);
                    stage("write")
                },
                |bytes| {
                    assert_eq!(bytes, &[*data, 0, 255]);
                    stage("retain").map(|_| *data)
                },
            )?;
            Ok((*data, original))
        });
        let mut expected = Vec::new();
        'rows: for id in 1..=3 {
            if id == 2 && fault == "path" {
                break;
            }
            for stage in ["encoding", "prepare", "write", "retain"] {
                expected.push((id, stage));
                if id == 2 && fault == stage {
                    break 'rows;
                }
            }
        }
        assert_eq!(trace.into_inner(), expected);
        match fault {
            "path" => assert_eq!(result.unwrap_err(), "E_CACHE_CONTENT: artifact path"),
            "" => assert_eq!(
                result.unwrap(),
                (3, vec![("first", 1), ("second", 2), ("last", 3)])
            ),
            _ => assert_eq!(result.unwrap_err(), format!("first {fault}/λ\0")),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn save_rebuilt_plan(root: &Path, config: &Value) -> Value {
    register_artifacts(root, config);
    let mut prepared = plan(root, config, "check.one").unwrap();
    bind_installed_planner(&mut prepared);
    for (path, value) in [
        (".chrono-harness/cache.json", config),
        (".chrono-harness/state/restore/plan.json", &prepared),
    ] {
        fs::write(root.join(path), serde_json::to_vec(value).unwrap()).unwrap();
    }
    prepared
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn recovery_preserves_marker_bytes_and_later_matches_cannot_repair_a_bad_row() {
    let marker = ".chrono-cache-content-v1.json";
    for fault in ["none", "malformed", "link", "wrong-artifact", "occupied"] {
        let (host, mut config, _) = verified_host();
        let root = host.path();
        config["artifacts"]["alpha"] = json!({"owner":"project","path":"out/alpha"});
        config["caches"]["project"]["artifacts"] = json!(["target", "alpha"]);
        let prepared = save_rebuilt_plan(root, &config);
        let cache = &prepared["caches"]["project"];
        let first = root.join("out/alpha");
        let last = root.join("out/project");
        fs::create_dir(&first).unwrap();
        fs::write(first.join("binary"), [0, 0xff, 1]).unwrap();
        let sealed = seal(root, &json!({"work":{"outcome":"success"}}));
        assert!(sealed.status.success(), "{sealed:?}");
        let report: Value = serde_json::from_slice(&sealed.stdout).unwrap();
        let read_original = |pointer: &Value| {
            let bytes = fs::read(root.join(pointer["path"].as_str().unwrap())).unwrap();
            assert_eq!(pointer["sha256"], hex::encode(Sha256::digest(&bytes)));
            bytes
        };
        let pointers = &report["observation"]["caches"]["project"]["manifests"];
        assert_eq!(pointers.as_object().unwrap().len(), 2);
        for (id, dir, name, bytes) in [
            ("alpha", &first, "binary", &[0u8, 0xff, 1][..]),
            ("target", &last, "partial", &b"partial archive"[..]),
        ] {
            let raw = fs::read(dir.join(marker)).unwrap();
            assert_eq!(read_original(&pointers[id]), raw);
            let expected = json!({"schema":"producer-manifest/v1","cache":"project",
                "producer":"build.project","key":cache["key"],"artifact_id":id,
                "artifact":cache["artifacts"][id],"files":{"":{"kind":"directory"},
                (name):{"kind":"file","sha256":hex::encode(Sha256::digest(bytes)),
                    "bytes":bytes.len(),"executable":0}}});
            assert_eq!(raw, serde_json::to_vec(&expected).unwrap());
        }
        let file = first.join(marker);
        let other = fs::read(last.join(marker)).unwrap();
        let saved = root.join("saved-marker");
        match fault {
            "malformed" | "occupied" => fs::write(&file, b"bad\0\xff").unwrap(),
            "link" => {
                fs::rename(&file, &saved).unwrap();
                std::os::unix::fs::symlink(&saved, &file).unwrap();
            }
            "wrong-artifact" => fs::write(&file, &other).unwrap(),
            _ => (),
        }
        let raw = fs::read(&file).unwrap();
        let retained = |bytes: &[u8]| {
            root.join(format!(
                ".chrono-harness/state/restore/content-manifest-{}.json",
                hex::encode(Sha256::digest(bytes))
            ))
        };
        if fault == "occupied" {
            fs::write(retained(&raw), b"keep existing").unwrap();
        }
        let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":cache["key"]}}});
        let recovery = recover(root, &steps);
        let report = result(root);
        if fault == "occupied" {
            assert_eq!(recovery.status.code(), Some(2), "{recovery:?}");
            assert_eq!(report["status"], "failed");
            assert_eq!(
                report["error"],
                "E_CACHE_ORIGINAL: retained original differs"
            );
            assert_eq!(fs::read(retained(&raw)).unwrap(), b"keep existing");
            assert!(!retained(&other).exists());
            assert_eq!(fs::read(file).unwrap(), raw);
            assert_eq!(fs::read(last.join(marker)).unwrap(), other);
            continue;
        }
        assert!(recovery.status.success(), "{fault}: {recovery:?}");
        let verification = &report["caches"]["project"]["verification"];
        let expected = if fault == "none" {
            "matched"
        } else {
            "unusable"
        };
        assert_eq!(verification["status"], expected, "{fault}");
        let original: Value =
            serde_json::from_slice(&read_original(&verification["original"])).unwrap();
        assert_eq!(original["matched_key"], cache["key"]);
        let details = &original["artifacts"];
        assert_eq!(details.as_object().unwrap().len(), 2);
        assert_eq!(details["target"]["status"], "matched");
        assert_eq!(
            read_original(&details["target"]["manifest_original"]),
            other
        );
        assert_eq!(details["alpha"]["status"], expected);
        if fault == "link" {
            assert_eq!(
                details["alpha"]["manifest_error"],
                "manifest is not a regular file"
            );
            assert!(details["alpha"].get("manifest_original").is_none());
            assert_eq!(fs::read(saved).unwrap(), raw);
            assert!(!retained(&raw).exists());
        } else {
            assert_eq!(read_original(&details["alpha"]["manifest_original"]), raw);
            assert_eq!(
                details["alpha"]["manifest_error"].is_string(),
                fault == "malformed"
            );
        }
        assert_eq!(first.exists(), fault == "none");
        assert_eq!(last.exists(), fault == "none");
        assert_eq!(
            fs::read(root.join("out/other/keep")).unwrap(),
            b"other consumer"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn seal_rechecks_selected_source_and_compatibility_inputs_before_any_publication() {
    use super::cache_host::seal_command;
    let (host, mut config, _) = verified_host();
    let root = host.path();
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    config["caches"]["other"]["source_inputs"] = json!(["compiler"]);
    config["caches"]["other"]["compatibility_inputs"] = json!(["profile"]);
    config["caches"]["other"]["verify_contents"] = json!(true);
    fs::write(
        root.join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
    )
    .unwrap();
    config["inputs"]["build-mode"] = json!({
        "kind":"json-value","path":"settings.json","pointer":"/mode"
    });
    config["caches"]["project"]["compatibility_inputs"] = json!(["compiler", "build-mode"]);
    let settings = root.join("settings.json");
    fs::write(&settings, br#"{"mode":"dev","notes":0}"#).unwrap();
    save_rebuilt_plan(root, &config);
    fs::write(root.join("out/project/partial"), b"rebuilt output").unwrap();
    let before = fs::read(root.join("out/project/partial")).unwrap();
    let first = root.join("out/other/.chrono-cache-content-v1.json");
    let second = root.join("out/project/.chrono-cache-content-v1.json");
    let flags = root.join("flags");
    fs::write(&flags, b"existing=yes\n").unwrap();
    let plan = ".chrono-harness/state/restore/plan.json";
    let run = |cache| {
        seal_command(root, plan, cache)
            .arg("--github-output")
            .arg(&flags)
            .output()
            .unwrap()
    };
    for (path, input, old, new) in [
        ("source", "source", "source-one", "source-two"),
        ("compiler", "compiler", "compiler-one", "compiler-two"),
        (
            "settings.json",
            "build-mode",
            r#"{"mode":"dev","notes":0}"#,
            r#"{"mode":"release","notes":0}"#,
        ),
    ] {
        fs::write(root.join(path), new).unwrap();
        let rejected = run(None);
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert!(rejected.stdout.is_empty(), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(&format!("seal input {input}")),
            "{rejected:?}"
        );
        assert!(!first.exists() && !second.exists());
        assert!(
            !root
                .join(".chrono-harness/state/restore/seal.json")
                .exists()
        );
        assert_eq!(fs::read(&flags).unwrap(), b"existing=yes\n");
        assert_eq!(fs::read(root.join("out/project/partial")).unwrap(), before);
        fs::write(root.join(path), old).unwrap();
    }
    fs::write(&settings, r#"{ "notes": 1, "mode": "dev" }"#).unwrap();
    fs::write(root.join("source"), b"changed outside selected cache").unwrap();
    let scoped = run(Some("other"));
    assert!(scoped.status.success(), "{scoped:?}");
    assert!(first.is_file() && !second.exists());
    assert_eq!(
        fs::read(&flags).unwrap(),
        b"existing=yes\ncache_0_sealed=true\n"
    );
    fs::write(root.join("source"), b"source-one").unwrap();
    let equivalent = run(Some("project"));
    assert!(equivalent.status.success(), "{equivalent:?}");
    assert!(second.is_file());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn provider_indices_bind_plan_restore_and_scoped_seal_to_the_same_rows() {
    use super::cache_host::{plan_args, seal_command};
    let (host, mut config) = fixture();
    let root = host.path();
    fs::create_dir(root.join(".git")).unwrap();
    config["require_primary_checkout"] = json!(true);
    config["recover_failed_restores"] = json!(true);
    config["recover_unconfirmed_restores"] = json!(true);
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    config["caches"]["other"]["source_inputs"] = json!(["source"]);
    for id in ["project", "other"] {
        config["caches"][id]["verify_contents"] = json!(true);
        fs::create_dir_all(root.join("out").join(id)).unwrap();
        fs::write(root.join("out").join(id).join("data"), id).unwrap();
    }
    fs::write(
        root.join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
    )
    .unwrap();
    fs::write(root.join(".chrono-harness/cache.json"), config.to_string()).unwrap();
    let plan_path = ".chrono-harness/state/restore/plan.json";
    let fields = root.join("fields");
    let plan = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
        .args(plan_args(root, plan_path))
        .arg("--github-output")
        .arg(&fields)
        .output()
        .unwrap();
    assert!(plan.status.success(), "{plan:?}");
    let selected: Value = serde_json::from_slice(&fs::read(root.join(plan_path)).unwrap()).unwrap();
    let text = fs::read_to_string(fields).unwrap();
    assert!(text.starts_with("cache_recovery=discard-failed-host-restores\ncache_content_verification=producer-manifest/v1\n"));
    for (index, id) in [(0, "other"), (1, "project")] {
        let key = selected["caches"][id]["key"].as_str().unwrap();
        let delimiter = format!("chrono_{}", hex::encode(Sha256::digest(key.as_bytes())));
        assert!(text.contains(&format!(
            "cache_{index}_key<<{delimiter}\n{key}\n{delimiter}\n"
        )));
    }
    let steps = json!({"cache_1_restore":{"outcome":"failure","outputs":{}},
                       "cache_0_restore":{"outcome":"skipped"}});
    let recovered = recover(root, &steps);
    assert!(recovered.status.success(), "{recovered:?}");
    let report = result(root);
    assert_eq!(report["status"], "recovered");
    assert!(report["error"].is_null());
    for (id, step, status) in [
        ("other", "cache_0_restore", "not-required"),
        ("project", "cache_1_restore", "discarded"),
    ] {
        assert_eq!(report["caches"][id]["restore"], steps[step]);
        assert_eq!(report["caches"][id]["status"], status);
    }
    assert!(!root.join("out/project").exists());
    assert_eq!(fs::read(root.join("out/other/data")).unwrap(), b"other");
    fs::create_dir(root.join("out/project")).unwrap();
    fs::write(root.join("out/project/rebuilt"), b"new").unwrap();
    let flags = root.join("flags");
    let sealed = seal_command(root, plan_path, Some("project"))
        .args(["--save-after-bootstrap", r#"["other"]"#, "--github-output"])
        .arg(&flags)
        .output()
        .unwrap();
    assert!(sealed.status.success(), "{sealed:?}");
    assert_eq!(fs::read(flags).unwrap(), b"cache_1_sealed=true\n");
    let pointer: Value = serde_json::from_slice(
        &fs::read(root.join(".chrono-harness/state/restore/seal.json")).unwrap(),
    )
    .unwrap();
    let bytes = fs::read(root.join(pointer["path"].as_str().unwrap())).unwrap();
    assert_eq!(pointer["sha256"], hex::encode(Sha256::digest(&bytes)));
    let report: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(report["caches"].as_object().unwrap().len(), 1);
    assert_eq!(report["caches"]["project"]["producer_step"], "build");
    assert!(
        !root
            .join("out/other/.chrono-cache-content-v1.json")
            .exists()
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn seal_keeps_plan_indices_and_does_not_append_flags_after_a_later_failure() {
    use super::cache_host::seal_command;
    let (host, mut config, _) = verified_host();
    let root = host.path();
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    config["caches"]["other"]["source_inputs"] = json!(["source"]);
    config["caches"]["other"]["verify_contents"] = json!(true);
    fs::write(
        root.join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
    )
    .unwrap();
    let prepared = save_rebuilt_plan(root, &config);
    assert_eq!(prepared["caches"].as_object().unwrap().len(), 2);
    let first = root.join("out/other/.chrono-cache-content-v1.json");
    let second = root.join("out/project/.chrono-cache-content-v1.json");
    let output = root.join("flags");
    fs::write(&output, b"existing=yes\n").unwrap();
    let run = |saves: &str, bootstrap: &str, build: &str| {
        seal_command(root, ".chrono-harness/state/restore/plan.json", None)
            .args([
                "--save-caches",
                saves,
                "--save-after-bootstrap",
                bootstrap,
                "--bootstrap",
                "setup",
                "--github-output",
            ])
            .arg(&output)
            .env(
                "CACHE_STEPS",
                json!({"setup":{"outcome":"success"},"build":{"outcome":build}}).to_string(),
            )
            .output()
            .unwrap()
    };
    for (saves, bootstrap) in [
        (r#"["other","other"]"#, "[]"),
        ("[]", r#"["project","project"]"#),
        (r#"["missing"]"#, "[]"),
    ] {
        let rejected = run(saves, bootstrap, "success");
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("invalid cache selection"));
        assert!(!first.exists() && !second.exists());
    }
    let both = r#"["project","other"]"#;
    let failed = run(both, r#"["other"]"#, "failure");
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert!(
        String::from_utf8_lossy(&failed.stderr)
            .contains("step build has no accepted outcome for project")
    );
    assert!(first.is_file() && !second.exists());
    assert_eq!(fs::read(&output).unwrap(), b"existing=yes\n");
    assert!(
        !root
            .join(".chrono-harness/state/restore/seal.json")
            .exists()
    );
    let only_second = run(r#"["project"]"#, "[]", "success");
    assert!(only_second.status.success(), "{only_second:?}");
    let report: Value = serde_json::from_slice(&only_second.stdout).unwrap();
    assert_eq!(
        report["observation"]["caches"].as_object().unwrap().len(),
        1
    );
    assert_eq!(
        report["observation"]["caches"]["project"]["producer_step"],
        "build"
    );
    assert_eq!(
        fs::read(&output).unwrap(),
        b"existing=yes\ncache_1_sealed=true\n"
    );
    let full = run(both, r#"["other"]"#, "success");
    assert!(full.status.success(), "{full:?}");
    let report: Value = serde_json::from_slice(&full.stdout).unwrap();
    assert_eq!(
        report["observation"]["caches"]["other"]["producer_step"],
        "setup"
    );
    assert_eq!(
        fs::read(&output).unwrap(),
        b"existing=yes\ncache_1_sealed=true\ncache_0_sealed=true\ncache_1_sealed=true\n"
    );
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn non_utf8_entries_and_link_targets_stop_before_marker_replacement() {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};
    for link in [false, true] {
        let (host, _, _) = verified_host();
        let artifact = host.path().join("out/project");
        let marker = artifact.join(".chrono-cache-content-v1.json");
        fs::write(&marker, b"previous marker").unwrap();
        let name = std::ffi::OsStr::from_bytes(b"invalid\xff");
        let expected = if link {
            "non-UTF8 cache symlink"
        } else {
            "non-UTF8 cache content path"
        };
        assert_eq!(
            policy::content_name(name.to_str(), link).unwrap_err(),
            expected
        );
        let created = if link {
            symlink(name, artifact.join("link"))
        } else {
            fs::write(artifact.join(name), b"data")
        };
        match created {
            Ok(()) => {
                let output = seal(host.path(), &json!({"work":{"outcome":"success"}}));
                assert_eq!(output.status.code(), Some(2), "{output:?}");
                assert!(
                    String::from_utf8_lossy(&output.stderr).contains(expected),
                    "{output:?}"
                );
            }
            // macOS may reject the invalid bytes at creation (EILSEQ).
            #[cfg(target_os = "macos")]
            Err(error) if error.raw_os_error() == Some(92) => {
                let mut names: Vec<_> = fs::read_dir(&artifact)
                    .unwrap()
                    .map(|entry| entry.unwrap().file_name())
                    .collect();
                names.sort();
                assert_eq!(names, [".chrono-cache-content-v1.json", "partial"]);
            }
            Err(error) => panic!("could not create content fixture: {error}"),
        }
        assert_eq!(fs::read(marker).unwrap(), b"previous marker");
        assert!(
            !host
                .path()
                .join(".chrono-harness/state/restore/seal-output")
                .exists()
        );
    }
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn seal_rejects_bad_options_before_retention_and_preserves_occupied_publication_targets() {
    use super::cache_host::seal_command;
    use std::os::unix::fs::symlink;
    let (host, _, _) = verified_host();
    let root = host.path();
    let directory = root.join(".chrono-harness/state/restore");
    let pointer = directory.join("seal.json");
    let plan = ".chrono-harness/state/restore/plan.json";
    let marker = root.join("out/project/.chrono-cache-content-v1.json");
    let flags = root.join("flags");
    fs::write(&flags, b"existing=1\n").unwrap();
    let names = || {
        let mut files: Vec<_> = fs::read_dir(&directory)
            .unwrap()
            .map(|f| f.unwrap().file_name())
            .collect();
        files.sort();
        files
    };
    let reject = |extra: &[&str], expected: &str| {
        let result = seal_command(root, plan, None)
            .arg("--github-output")
            .arg(&flags)
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert!(result.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(expected),
            "{result:?}"
        );
        assert_eq!(fs::read(&flags).unwrap(), b"existing=1\n");
    };
    let before = names();
    for extra in [
        &["--work", "other"][..],
        &["--consumer", "check.one"],
        &["--cache"],
    ] {
        reject(extra, "invalid or duplicate seal option");
    }
    reject(&["--cache", "absent"], "unknown cache");
    reject(
        &[
            "--save-after-bootstrap",
            r#"["absent"]"#,
            "--cache",
            "absent",
        ],
        "invalid cache selection",
    );
    assert_eq!(names(), before);
    assert!(!marker.exists() && !pointer.exists());
    let original = root.join("original");
    fs::write(&original, b"prior").unwrap();
    symlink(&original, &marker).unwrap();
    reject(&[], "symlink path is not allowed");
    assert_eq!(fs::read(&original).unwrap(), b"prior");
    assert!(marker.is_symlink() && !pointer.exists());
    fs::remove_file(&marker).unwrap();
    fs::create_dir(&pointer).unwrap();
    reject(&[], "publication destination is not a file");
    assert!(marker.is_file() && pointer.is_dir());
    assert!(
        names()
            .iter()
            .any(|name| name.to_str().unwrap().starts_with("producer-seal-"))
    );
}

verus! {
#[cfg(not(verus_keep_ghost))]
fn expect_cache_true(v: bool) { assert!(v); }
#[cfg_attr(not(verus_keep_ghost), test)]
fn only_observed_success_or_opted_in_failure_can_seal() {
    proof {
        reveal_strlit("success"); reveal_strlit("failure");
        reveal_strlit("skipped"); reveal_strlit("cancelled");
        reveal_strlit("success\n"); reveal_strlit("");
        assert("success"@[0] != "failure"@[0]);
        assert("success"@[1] != "skipped"@[1]);
        assert("failure"@[0] != "skipped"@[0]);
        assert("success"@.len() != "cancelled"@.len());
        assert("failure"@.len() != "cancelled"@.len());
        assert("success"@.len() != "success\n"@.len());
        assert("failure"@.len() != "success\n"@.len());
        assert("success"@.len() != ""@.len());
        assert("failure"@.len() != ""@.len());
    }
    expect_cache_true(policy::producer_can_seal(false, Some("success")));
    expect_cache_true(policy::producer_can_seal(true, Some("success")));
    expect_cache_true(!policy::producer_can_seal(false, Some("failure")));
    expect_cache_true(policy::producer_can_seal(true, Some("failure")));
    expect_cache_true(!policy::producer_can_seal(true, Some("skipped")));
    expect_cache_true(!policy::producer_can_seal(true, Some("cancelled")));
    expect_cache_true(!policy::producer_can_seal(true, Some("success\n")));
    expect_cache_true(!policy::producer_can_seal(true, Some("")));
    expect_cache_true(!policy::producer_can_seal(false, None));
    expect_cache_true(!policy::producer_can_seal(true, None));
}
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn seal_and_recovery_recheck_the_operation_source_before_writing_or_discarding() {
    for (raw, reason) in [
        (
            r#"{"build":"retired","build":"build.project"}"#,
            "duplicate JSON member build at line 1 column ",
        ),
        (
            r#"{"build":"retired"}"#,
            "check.one does not register producer build.project for cache project",
        ),
    ] {
        let (host, _, _) = recovery_host();
        let root = host.path();
        let directory = root.join(".chrono-harness/state/restore");
        let before = fs::read(directory.join("plan.json")).unwrap();
        fs::write(root.join(".chrono-harness/operations.json"), raw).unwrap();
        let sealed = seal(root, &json!({"work":{"outcome":"success"}}));
        let restored = recover(root, &json!({"cache_0_restore":{"outcome":"failure"}}));
        for output in [sealed, restored] {
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            assert!(
                String::from_utf8_lossy(&output.stderr).contains(reason),
                "{output:?}"
            );
        }
        assert!(!directory.join("seal-output").exists());
        assert!(!directory.join("seal.json").exists());
        assert_eq!(fs::read(directory.join("plan.json")).unwrap(), before);
        assert_eq!(
            fs::read(root.join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        assert_eq!(
            fs::read(root.join("out/other/keep")).unwrap(),
            b"other consumer"
        );
        let report = result(root);
        assert_eq!(report["status"], "failed");
        assert!(
            report["error"].as_str().unwrap().contains(reason),
            "{report}"
        );
        assert_eq!(report["caches"], json!({}));
    }
}

#[cfg(not(verus_keep_ghost))]
fn refused_recovery(root: &Path, steps: &Value, cause: &str) {
    let out = recover(root, steps);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(cause),
        "{out:?}"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn replay_uses_the_bound_original_and_never_falls_back_to_a_fresh_restore() {
    let (host, _, _) = recovery_host();
    let root = host.path();
    let dir = root.join(".chrono-harness/state/restore");
    let steps = json!({"cache_0_restore":{"outcome":"skipped"}});
    let first = recover(root, &steps);
    assert!(first.status.success(), "{first:?}");
    let mut expected: Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(expected["replayed"], false);
    assert_eq!(expected["observation"]["status"], "not-required");
    let pointer_path = dir.join("recovery.json");
    let pointer = fs::read(&pointer_path).unwrap();
    let reference: Value = serde_json::from_slice(&pointer).unwrap();
    assert_eq!(expected["report"], reference);
    let original = root.join(reference["path"].as_str().unwrap());
    let saved = fs::read(&original).unwrap();
    let intent = fs::read(dir.join("recovery-intent.json")).unwrap();
    let plan = fs::read(dir.join("plan.json")).unwrap();
    let trace = root.join("custody-requests.jsonl");
    fs::write(&trace, b"").unwrap();
    fs::write(root.join("out/project/partial"), b"rebuilt").unwrap();
    expected["replayed"] = json!(true);
    let replay = || {
        let out = recover(root, &steps);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&out.stdout).unwrap(),
            expected
        );
    };
    replay();
    let request: Value = serde_json::from_slice(&fs::read(&trace).unwrap()).unwrap();
    assert_eq!(
        request,
        json!({"operation":"read-original","original":reference})
    );

    // Changed bytes are different inputs even when the plan parses identically.
    let different = "previous recovery belongs to different inputs";
    fs::write(dir.join("plan.json"), [&plan[..], b" "].concat()).unwrap();
    refused_recovery(root, &steps, different);
    fs::write(dir.join("plan.json"), &plan).unwrap();
    let changed = json!({"cache_0_restore":{"outcome":"failure"}});
    refused_recovery(root, &changed, different);
    let bytes = serde_json::to_vec(&changed).unwrap();
    let digest = hex::encode(Sha256::digest(bytes));
    assert!(!dir.join(format!("restore-steps-{digest}.json")).exists());

    // A pointer error stops before the owner, an owner error before JSON decoding.
    fs::write(&trace, b"").unwrap();
    fs::write(&pointer_path, br#"{"path":"a","path":"b"}"#).unwrap();
    refused_recovery(root, &steps, "duplicate JSON member path");
    assert!(fs::read(&trace).unwrap().is_empty());
    fs::write(&pointer_path, &pointer).unwrap();
    fs::rename(&original, dir.join("absent")).unwrap();
    let missing = fs::read(&original).unwrap_err().to_string();
    refused_recovery(root, &steps, &missing);
    fs::write(&original, b"!").unwrap();
    refused_recovery(root, &steps, "original digest differs");
    fs::write(&original, &saved).unwrap();
    let truncate = root.join("unterminated-original");
    fs::write(&truncate, b"").unwrap();
    refused_recovery(root, &steps, "incomplete retained artifact response");
    fs::remove_file(truncate).unwrap();
    replay();
    assert_eq!(fs::read(&pointer_path).unwrap(), pointer);
    assert_eq!(fs::read(&original).unwrap(), saved);
    assert_eq!(fs::read(dir.join("recovery-intent.json")).unwrap(), intent);
    assert_eq!(
        fs::read(root.join("out/project/partial")).unwrap(),
        b"rebuilt"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn intent_and_result_collisions_preserve_the_winner_and_stop_at_different_stages() {
    for name in ["recovery-intent.json", "recovery.json"] {
        let (host, mut config) = fixture();
        let root = host.path();
        fs::create_dir(root.join(".git")).unwrap();
        config["require_primary_checkout"] = json!(true);
        config["recover_failed_restores"] = json!(true);
        let count = root.join("invocations");
        cache_host::probe_config(root, &mut config, json!(["count", count]));
        let prepared = cache_host::invoke(root, ".chrono-harness/state/restore/plan.json");
        assert!(prepared.status.success(), "{prepared:?}");
        let dir = root.join(".chrono-harness/state/restore");
        let artifact = root.join("out/project/partial");
        fs::create_dir_all(artifact.parent().unwrap()).unwrap();
        fs::write(&artifact, b"before").unwrap();
        fs::create_dir(root.join("occupied-members")).unwrap();
        let competitor = root.join("occupied-members").join(name);
        fs::write(&competitor, b"!").unwrap();
        let steps = json!({"cache_0_restore":{"outcome":"failure"}});
        refused_recovery(
            root,
            &steps,
            &format!("E_CACHE_RECOVERY: .chrono-harness/state/restore/{name}:"),
        );
        assert_eq!(fs::read(dir.join(name)).unwrap(), b"!");
        assert_eq!(fs::read(&competitor).unwrap(), b"!");
        if name == "recovery-intent.json" {
            assert_eq!(fs::read(&artifact).unwrap(), b"before");
            let failed = result(root);
            assert_eq!(failed["status"], "failed");
            assert_eq!(failed["caches"]["project"]["status"], "pending");
            assert_eq!(
                failed["caches"]["project"]["artifacts"][0]["status"],
                "pending"
            );
            refused_recovery(root, &steps, "previous attempt failed");
        } else {
            assert!(!artifact.exists());
            let intent: Value =
                serde_json::from_slice(&fs::read(dir.join("recovery-intent.json")).unwrap())
                    .unwrap();
            assert_eq!(intent["caches"]["project"]["status"], "pending");
            fs::create_dir_all(artifact.parent().unwrap()).unwrap();
            fs::write(&artifact, b"after").unwrap();
            refused_recovery(root, &steps, "expected value");
            assert_eq!(fs::read(&artifact).unwrap(), b"after");
        }
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(fs::read(dir.join(name)).unwrap(), b"!");
    }
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn recovery_checks_policy_and_unfinished_intent_before_creating_steps() {
    let (host, _, _) = recovery_host();
    let root = host.path();
    let steps = json!({"cache_0_restore":{"outcome":"failure"}});
    let file = root.join("source");
    let error = fs::symlink_metadata(file.join(".chrono-harness/logging.json")).unwrap_err();
    refused_recovery(&file, &steps, &format!("chrono-cache diagnostics: {error}"));

    let dir = root.join(".chrono-harness/state/restore");
    let policy = root.join(".chrono-harness/retention.json");
    fs::rename(&policy, root.join("saved-policy")).unwrap();
    std::os::unix::fs::symlink(root.join("saved-policy"), &policy).unwrap();
    let intent = dir.join("recovery-intent.json");
    fs::write(&intent, b"unfinished").unwrap();
    refused_recovery(root, &steps, "symlink path is not allowed");
    fs::remove_file(&policy).unwrap();
    refused_recovery(root, &steps, "unfinished original intent");
    assert_eq!(fs::read(&intent).unwrap(), b"unfinished");
    assert!(!dir.join("recovery.json").exists());
    let digest = hex::encode(Sha256::digest(serde_json::to_vec(&steps).unwrap()));
    assert!(!dir.join(format!("restore-steps-{digest}.json")).exists());
    assert_eq!(
        fs::read(root.join("out/project/partial")).unwrap(),
        b"partial archive"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn only_an_advertised_prefix_allows_a_different_source_key() {
    for mode in ["compatible", "exact"] {
        let (host, mut config, _) = recovery_host();
        let root = host.path();
        config["recover_unconfirmed_restores"] = json!(true);
        config["caches"]["project"]["restore"] = json!(mode);
        let plan = save_rebuilt_plan(root, &config);
        let cache = &plan["caches"]["project"];
        let key = cache["key"].as_str().unwrap();
        let prefix = key.rsplit_once('-').unwrap().0;
        let matched = format!("{prefix}-earlier");
        let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":matched}}});
        let out = recover(root, &steps);
        assert!(out.status.success(), "{out:?}");
        let report = result(root);
        let artifact = root.join("out/project/partial");
        if mode == "compatible" {
            assert_eq!(cache["restore_keys"], json!([format!("{prefix}-")]));
            assert_eq!(report["caches"]["project"]["reason"], "compatible");
            assert_eq!(fs::read(&artifact).unwrap(), b"partial archive");
        } else {
            assert_eq!(cache["restore_keys"], json!([]));
            assert_eq!(report["caches"]["project"]["reason"], "incompatible");
            assert!(!artifact.exists());
        }
        assert_eq!(
            fs::read(root.join("out/other/keep")).unwrap(),
            b"other consumer"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn compatible_step(prepared: &Value) -> Value {
    let prefix = prepared["caches"]["project"]["restore_keys"][0]
        .as_str()
        .unwrap();
    json!({"outcome":"success","outputs":{"cache-matched-key":format!("{prefix}older")}})
}

#[test]
#[cfg(all(unix, not(verus_keep_ghost)))]
fn refresh_counts_only_physical_nodes_and_reports_distinct_paths_in_order() {
    use std::time::{Duration, SystemTime};
    let (host, mut config, _) = recovery_host();
    let root = host.path();
    config["inputs"]["settings"] = json!({"kind":"json-value","path":"settings","pointer":"/key"});
    config["inputs"]["again"] = config["inputs"]["source"].clone();
    config["inputs"]["skip"] = json!({"kind":"literal","value":"no file"});
    config["caches"]["project"]["source_inputs"] = json!(["source", "again", "skip", "settings"]);
    config["caches"]["project"]["refresh_sources"] = json!(true);
    config["artifacts"]["absent"] = json!({"owner":"project","path":"out/missing"});
    config["caches"]["project"]["artifacts"] = json!(["target", "absent"]);
    fs::write(root.join("settings"), br#"{"key":7}"#).unwrap();
    let plan = save_rebuilt_plan(root, &config);
    let tree = root.join("out/project");
    fs::create_dir(tree.join("nested")).unwrap();
    fs::write(tree.join("nested/object"), b"object").unwrap();
    std::os::unix::fs::symlink("../other", tree.join("link")).unwrap();
    let now = SystemTime::now();
    let stamp = |seconds| now + Duration::from_secs(seconds);
    for (path, time) in [
        ("out/project/nested/object", stamp(3600)),
        ("out/other/keep", stamp(10800)),
        ("source", stamp(7200)),
        ("settings", SystemTime::UNIX_EPOCH + Duration::from_secs(1)),
    ] {
        fs::File::open(root.join(path))
            .unwrap()
            .set_modified(time)
            .unwrap();
    }
    let modified = |path: &str| fs::metadata(root.join(path)).unwrap().modified().unwrap();
    let source = modified("source");
    let steps = json!({"cache_0_restore":compatible_step(&plan)});
    let output = recover(root, &steps);
    assert!(output.status.success(), "{output:?}");
    let report = result(root);
    let cache = &report["caches"]["project"];
    let refresh = &cache["source_freshness"];
    assert_eq!(cache["status"], "source-times-refreshed");
    assert_eq!(refresh["status"], "refreshed");
    assert_eq!(refresh["artifact_nodes"], 5);
    assert_eq!(refresh["source_files"], 2);
    assert_eq!(
        refresh["sources"],
        json!([
            {"path":"settings","status":"updated"},
            {"path":"source","status":"already-newer"}
        ])
    );
    assert!(modified("settings") > modified("out/project/nested/object"));
    assert_eq!(modified("source"), source);
    assert!(!root.join("out/missing").exists());
    assert_eq!(fs::read(root.join("settings")).unwrap(), br#"{"key":7}"#);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn refresh_preflights_raw_json_and_stops_at_the_first_source_error() {
    use std::time::{Duration, SystemTime};
    for fault in ["json", "directory", "empty"] {
        let (host, mut config, _) = recovery_host();
        let root = host.path();
        let settings = root.join("settings");
        fs::write(&settings, br#"{"key":7,"other":1}"#).unwrap();
        config["inputs"]["settings"] =
            json!({"kind":"json-value","path":"settings","pointer":"/key"});
        config["inputs"]["only"] = json!({"kind":"literal","value":"not a file"});
        config["caches"]["project"]["source_inputs"] = if fault == "empty" {
            json!(["only"])
        } else {
            json!(["source", "settings"])
        };
        let prepared = adopt_source_refresh(root, &mut config);
        let source = root.join("source");
        let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1);
        fs::File::open(&source).unwrap().set_modified(old).unwrap();
        let error = match fault {
            "json" => {
                // Neither the selected value nor file length changes.
                fs::write(&settings, br#"{"key":7,"other":2}"#).unwrap();
                fs::write(&source, b"changed too").unwrap();
                "E_CACHE_FRESHNESS: current input differs from original plan: settings"
            }
            "directory" => {
                fs::remove_file(&settings).unwrap();
                fs::create_dir(&settings).unwrap();
                "E_CACHE_FRESHNESS: input is not a regular file: settings"
            }
            _ => "E_CACHE_FRESHNESS: source refresh needs declared file inputs",
        };
        let before = fs::metadata(&source).unwrap().modified().unwrap();
        let steps = json!({"cache_0_restore":compatible_step(&prepared)});
        refused_recovery(root, &steps, error);
        let report = result(root);
        assert_eq!(report["status"], "failed");
        assert_eq!(report["error"], error);
        refused_recovery(root, &steps, "previous attempt failed");
        assert_eq!(result(root), report);
        assert!(
            report["caches"]["project"]
                .get("source_freshness")
                .is_none()
        );
        assert_eq!(fs::metadata(&source).unwrap().modified().unwrap(), before);
        assert_eq!(
            fs::read(root.join("out/project/partial")).unwrap(),
            b"partial archive"
        );
        assert!(
            !root
                .join(".chrono-harness/state/restore/recovery-intent.json")
                .exists()
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn refresh_requires_disjoint_inputs_and_hands_off_after_discard() {
    use std::time::{Duration, SystemTime};
    let (host, mut config, _) = recovery_host();
    let root = host.path();
    config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
    config["caches"]["other"]["source_inputs"] = json!(["source"]);
    fs::write(
        root.join(".chrono-harness/operations.json"),
        br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
    )
    .unwrap();
    config["inputs"]["middle"] =
        json!({"kind":"file","presence":"present","path":"out/other/keep"});
    config["inputs"]["first"] = json!({"kind":"file","path":"a","presence":"present"});
    config["caches"]["project"]["source_inputs"] = json!(["source", "middle", "first"]);
    config["caches"]["project"]["refresh_sources"] = json!(true);
    fs::write(root.join("a"), b"first").unwrap();
    // A failed restore cannot legitimately remove another cache's input.
    assert_eq!(
        plan(root, &config, "check.one").unwrap_err(),
        "E_CACHE_PATH: registered input middle is inside a selected cache artifact"
    );
    assert_eq!(
        fs::read(root.join("out/other/keep")).unwrap(),
        b"other consumer"
    );
    config["inputs"]["middle"]["path"] = json!("middle");
    fs::write(root.join("middle"), b"other consumer").unwrap();
    let prepared = adopt_source_refresh(root, &mut config);
    let steps = json!({"cache_0_restore":{"outcome":"failure"},
                       "cache_1_restore":compatible_step(&prepared)});
    let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1);
    for name in ["a", "middle", "source"] {
        fs::File::open(root.join(name))
            .unwrap()
            .set_modified(old)
            .unwrap();
    }
    let output = recover(root, &steps);
    assert!(output.status.success(), "{output:?}");
    let report = result(root);
    assert_eq!(report["status"], "recovered");
    assert_eq!(report["caches"]["other"]["status"], "discarded");
    assert!(!root.join("out/other").exists());
    let project = &report["caches"]["project"];
    assert_eq!(project["status"], "source-times-refreshed");
    let refresh = &project["source_freshness"];
    assert_eq!(refresh["status"], "refreshed");
    assert_eq!(refresh["source_files"], 3);
    assert_eq!(
        refresh["sources"],
        json!([
            {"path":"a","status":"updated"},
            {"path":"middle","status":"updated"},
            {"path":"source","status":"updated"}
        ])
    );
    assert!(refresh["apply_elapsed_micros"].is_u64());
    for name in ["a", "middle", "source"] {
        assert!(fs::metadata(root.join(name)).unwrap().modified().unwrap() > old);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn refresh_failure_keeps_the_applied_prefix_and_stops_before_the_next_file() {
    use std::cell::RefCell;
    // Inject the error at the timestamp write, without racing filesystem changes.
    let writes = RefCell::new(Vec::new());
    let error = "fixture write failed: λ";
    let (trace, result) = policy::refresh_files(
        Vec::<String>::new(),
        &["a", "middle", "source"],
        |mut trace, status, count| {
            trace.push(format!("{status} {count}"));
            trace
        },
        &|trace, _, &name: &&str| {
            let observed = policy::refresh_timestamp(
                false,
                |retry| {
                    writes.borrow_mut().push((name.to_owned(), retry));
                    if retry { Err(error.to_owned()) } else { Ok(()) }
                },
                |_| Ok(name != "middle"),
            );
            policy::record_refresh(trace, name, observed, |mut trace, status, cause| {
                trace.push(format!(
                    "{name} {status} {}",
                    cause.map_or("-", String::as_str)
                ));
                trace
            })
        },
        |mut trace, status| {
            trace.push(status.to_owned());
            trace
        },
    );
    assert_eq!(result, Err(error.to_owned()));
    assert_eq!(
        trace,
        [
            "started 3",
            "a updated -",
            "middle failed fixture write failed: λ",
            "failed"
        ]
    );
    assert_eq!(
        writes.into_inner(),
        [
            ("a".to_owned(), false),
            ("middle".to_owned(), false),
            ("middle".to_owned(), true)
        ]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn compatible_refresh_requires_a_matching_producer_manifest_when_enabled() {
    use std::time::{Duration, SystemTime};
    for intact in [true, false] {
        let (host, mut config, _) = verified_host();
        let root = host.path();
        let previous = adopt_source_refresh(root, &mut config);
        let sealed = seal(root, &json!({"work":{"outcome":"success"}}));
        assert!(sealed.status.success(), "{sealed:?}");
        let source = root.join("source");
        fs::write(&source, b"source-two").unwrap();
        let current = save_rebuilt_plan(root, &config);
        let old_key = &previous["caches"]["project"]["key"];
        assert_ne!(*old_key, current["caches"]["project"]["key"]);
        let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":old_key}}});
        let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1);
        fs::File::open(&source).unwrap().set_modified(old).unwrap();
        let artifact = root.join("out/project/partial");
        if !intact {
            fs::write(&artifact, b"different bytes").unwrap();
        }
        let output = recover(root, &steps);
        assert!(output.status.success(), "{output:?}");
        let report = result(root);
        let cache = &report["caches"]["project"];
        assert_eq!(cache["reason"], "compatible");
        let actual = fs::metadata(&source).unwrap().modified().unwrap();
        if intact {
            assert_eq!(cache["verification"]["status"], "matched");
            assert_eq!(cache["status"], "source-times-refreshed");
            assert!(actual > fs::metadata(artifact).unwrap().modified().unwrap());
        } else {
            assert_ne!(cache["verification"]["status"], "matched");
            assert_eq!(cache["status"], "discarded");
            assert!(cache.get("source_freshness").is_none());
            assert!(!artifact.exists());
            assert_eq!(actual, old);
        }
        assert_eq!(fs::read(source).unwrap(), b"source-two");
    }
}
