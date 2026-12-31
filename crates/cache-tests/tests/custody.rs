//! Immediate last-close retirement requires its own Cargo test process.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use crate::policy;
#[cfg(not(verus_keep_ghost))]
use chrono_cache::verified_planner as policy;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
fn expect_cache_true(actual: bool)
    requires actual,
{ if !actual { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn seal_only_appends_original_flags_after_successful_handoff() {
    let handoff = |_state: u8| -> (out: (u8, Result<(), u8>))
        ensures out == (2u8, Ok::<(), u8>(())),
        { (2, Ok(())) };
    let broken_handoff = |_state: u8| -> (out: (u8, Result<(), u8>))
        ensures out == (2u8, Err::<(), u8>(17)),
        { (2, Err(17)) };
    let append = |state: u8, writer: u8| -> (out: (u8, Result<(), u8>))
        ensures out == (writer, if state == 2 { Ok::<(), u8>(()) } else { Err::<(), u8>(19) }),
        { (writer, if state == 2 { Ok(()) } else { Err(19) }) };
    let broken_append = |_state: u8, writer: u8| -> (out: (u8, Result<(), u8>))
        ensures out == (writer, Err::<(), u8>(23)),
        { (writer, Err(23)) };
    expect_cache_true(matches!(policy::publish_seal_outputs(1u8, Err(11), true, broken_handoff, append),
        (1, Err(11))));
    expect_cache_true(matches!(policy::publish_seal_outputs(1u8, Ok(3u8), true, broken_handoff, append),
        (2, Err(17))));
    expect_cache_true(matches!(policy::publish_seal_outputs(1u8, Ok(3u8), true, handoff, broken_append),
        (3, Err(23))));
    expect_cache_true(matches!(policy::publish_seal_outputs(1u8, Ok(3u8), true, handoff, append),
        (3, Ok(()))));
    expect_cache_true(matches!(policy::publish_seal_outputs(2u8, Ok(3u8), false, broken_handoff, append),
        (3, Ok(()))));
}

}

#[cfg(not(verus_keep_ghost))]
#[path = "support/cache_host.rs"]
mod cache_host;

#[cfg(not(verus_keep_ghost))]
use cache_host::{
    attempt_path, fixture, invoke, mock_git, probe_config, recover, seal, seal_command,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::fs;

#[cfg(not(verus_keep_ghost))]
#[test]
fn successful_probe_diagnostics_do_not_change_compatibility() {
    let (host, mut config) = fixture();
    let root = host.path();
    let diagnostic = root.join("diagnostic");
    let compiler = root.join("compiler");
    probe_config(
        root,
        &mut config,
        json!(["diagnostic-file", compiler, diagnostic]),
    );
    config["inputs"]["compiler"]["result"] = json!("file-path");
    fs::write(root.join(".chrono-harness/cache.json"), config.to_string()).unwrap();

    let plan = |case: &str, warning: &str| {
        fs::write(&diagnostic, warning).unwrap();
        invoke(
            root,
            &format!(".chrono-harness/state/cache/{case}/plan.json"),
        )
    };
    let prepare = |case, warning| {
        let result = plan(case, warning);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let a = prepare("a", "first warning\n");
    let b = prepare("b", "different warning length\n");
    let observed_a = &a["inputs"]["compiler"]["observation"];
    let observed_b = &b["inputs"]["compiler"]["observation"];
    assert_eq!(observed_a["file"], observed_b["file"]);
    assert_eq!(observed_a["stdout_sha256"], observed_b["stdout_sha256"]);
    assert_ne!(observed_a["stderr_sha256"], observed_b["stderr_sha256"]);
    assert_ne!(observed_a["stderr_length"], observed_b["stderr_length"]);
    for (receipt, expected) in [(&a, "first warning\n"), (&b, "different warning length\n")] {
        let path = receipt["inputs"]["compiler"]["original"]["path"]
            .as_str()
            .unwrap();
        let process: Value = serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap();
        assert_eq!(process["stderr_bytes"], json!(expected.as_bytes()));
    }
    assert_eq!(a["caches"]["project"]["key"], b["caches"]["project"]["key"]);
    assert_eq!(
        a["caches"]["project"]["restore_keys"],
        b["caches"]["project"]["restore_keys"]
    );

    fs::write(&compiler, b"changed compiler").unwrap();
    let changed = prepare("changed", "first warning\n");
    assert_ne!(
        a["caches"]["project"]["restore_keys"],
        changed["caches"]["project"]["restore_keys"]
    );
    let failed = plan("failed", "failed\n");
    assert_eq!(failed.status.code(), Some(2));
    assert!(failed.stdout.is_empty());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("exit 7"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn seal_rechecks_probe_inputs_without_dispatching_another_probe() {
    use std::os::unix::fs::symlink;

    for change in [
        "environment",
        "executable",
        "selected-file",
        "selected-link",
    ] {
        let (host, mut config) = fixture();
        let root = host.path();
        mock_git(root);
        config["require_primary_checkout"] = json!(true);
        config["recover_failed_restores"] = json!(true);
        config["recover_unconfirmed_restores"] = json!(true);
        config["caches"]["project"]["verify_contents"] = json!(true);
        let tool = root.join("probe");
        fs::copy(env!("CARGO_BIN_EXE_chrono-cache-test-probe"), &tool).unwrap();
        let count = root.join("invocations");
        let selected = root.join("compiler");
        let link = root.join("selected");
        symlink(&selected, &link).unwrap();
        let file_path = change.starts_with("selected");
        probe_config(
            root,
            &mut config,
            if file_path {
                json!(["file", link])
            } else {
                json!(["count", count])
            },
        );
        let compiler = &mut config["inputs"]["compiler"];
        compiler["command"]["program"] = json!(tool);
        compiler["inherit"] = json!(["TEST_SEAL_SDK"]);
        if file_path {
            compiler["result"] = json!("file-path");
        }
        fs::write(root.join(".chrono-harness/cache.json"), config.to_string()).unwrap();
        let plan = ".chrono-harness/state/restore/plan.json";
        let planned = std::process::Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(cache_host::plan_args(root, plan))
            .env("TEST_SEAL_SDK", "original")
            .output()
            .unwrap();
        assert!(planned.status.success(), "{planned:?}");
        let attempt = attempt_path(root, plan);
        let commands = || fs::read_dir(&attempt).unwrap().count();
        let before = commands();
        let artifact = root.join("out/project");
        fs::create_dir_all(&artifact).unwrap();
        fs::write(artifact.join("object"), b"built").unwrap();
        match change {
            "executable" => fs::write(&tool, b"replacement tool").unwrap(),
            "selected-file" => fs::write(&selected, b"changed compiler").unwrap(),
            "selected-link" => {
                let replacement = root.join("another-compiler");
                fs::copy(&selected, &replacement).unwrap();
                fs::remove_file(&link).unwrap();
                symlink(replacement, &link).unwrap();
            }
            _ => {}
        }
        let flags = root.join("flags");
        let rejected = seal_command(root, plan, Some("project"))
            .env(
                "TEST_SEAL_SDK",
                if change == "environment" {
                    "changed"
                } else {
                    "original"
                },
            )
            .arg("--github-output")
            .arg(&flags)
            .output()
            .unwrap();
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert!(rejected.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("seal input compiler"),
            "{rejected:?}"
        );
        assert_eq!(commands(), before);
        assert!(!flags.exists());
        assert!(!artifact.join(".chrono-cache-content-v1.json").exists());
        if !file_path {
            assert_eq!(fs::read(&count).unwrap(), b"x");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovery_and_seal_keep_probe_custody_until_final_consumer_releases() {
    let (root, mut config) = fixture();
    mock_git(root.path());
    config["require_primary_checkout"] = json!(true);
    config["recover_failed_restores"] = json!(true);
    config["recover_unconfirmed_restores"] = json!(true);
    config["caches"]["project"]["verify_contents"] = json!(true);
    let count = root.path().join("invocations");
    probe_config(root.path(), &mut config, json!(["count", count]));
    let output = ".chrono-harness/state/restore/plan.json";
    let run = invoke(root.path(), output);
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let plan: Value = serde_json::from_slice(&run.stdout).unwrap();
    let attempt = attempt_path(root.path(), output);
    let original = plan["inputs"]["compiler"]["original"]["path"]
        .as_str()
        .unwrap();
    let original_bytes = fs::read(root.path().join(original)).unwrap();
    let artifact = root.path().join("out/project");
    fs::create_dir_all(&artifact).unwrap();
    fs::write(artifact.join("corrupt"), b"unusable restore").unwrap();
    let steps = json!({"cache_0_restore":{"outcome":"success","outputs":{"cache-matched-key":plan["caches"]["project"]["key"]}}});
    let recovered = recover(root.path(), &steps);
    assert!(
        recovered.status.success(),
        "{}",
        String::from_utf8_lossy(&recovered.stderr)
    );
    assert!(!artifact.exists(), "{recovered:?}");
    assert_eq!(fs::read(&count).unwrap(), b"x");
    let inventory = cache_host::mock_inventory::Inventory::adopted(root.path())
        .unwrap()
        .unwrap();
    inventory.maintain_at(u64::MAX).unwrap();
    assert!(
        attempt.is_dir(),
        "the seal consumer still needs the original attempt"
    );
    fs::create_dir_all(root.path().join("out/project")).unwrap();
    fs::write(
        root.path().join("out/project/object"),
        b"actual mock build bytes",
    )
    .unwrap();
    let partial = seal(root.path(), output, Some("project"));
    assert!(
        partial.status.success(),
        "{}",
        String::from_utf8_lossy(&partial.stderr)
    );
    inventory.maintain_at(u64::MAX).unwrap();
    assert!(
        attempt.is_dir(),
        "partial seal keeps the plan's whole consumer"
    );
    let replay = recover(root.path(), &steps);
    assert!(replay.status.success(), "{replay:?}");
    let recovered: Value = serde_json::from_slice(&recovered.stdout).unwrap();
    let replay: Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(replay["replayed"], true);
    assert_eq!(replay["report"], recovered["report"]);
    let built = root.path().join("out/project/object");
    assert_eq!(fs::read(&built).unwrap(), b"actual mock build bytes");

    let github_output = root.path().join("github-output");
    let run_seal = || {
        seal_command(root.path(), output, None)
            .arg("--github-output")
            .arg(&github_output)
            .output()
            .unwrap()
    };
    let inventory_file = root.path().join("mock-custody.json");
    let saved_inventory = fs::read(&inventory_file).unwrap();
    let mut records: Value = serde_json::from_slice(&saved_inventory).unwrap();
    records[output]["producer"] = json!("unavailable-cache-plan-owner");
    fs::write(&inventory_file, serde_json::to_vec(&records).unwrap()).unwrap();
    fs::create_dir(&github_output).unwrap();
    let open_error = fs::OpenOptions::new()
        .append(true)
        .open(&github_output)
        .unwrap_err();
    let rejected_output = run_seal();
    assert_eq!(
        rejected_output.status.code(),
        Some(2),
        "{rejected_output:?}"
    );
    assert_eq!(
        String::from_utf8_lossy(&rejected_output.stderr).trim_end(),
        open_error.to_string()
    );
    fs::remove_dir(&github_output).unwrap();
    fs::write(&github_output, b"existing=value\n").unwrap();
    let failed = run_seal();
    let error = String::from_utf8_lossy(&failed.stderr);
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert!(
        error.contains("E_CACHE_ATTEMPT: plan owner missing"),
        "{failed:?}"
    );
    let pointer: Value = serde_json::from_slice(
        &fs::read(root.path().join(".chrono-harness/state/restore/seal.json")).unwrap(),
    )
    .unwrap();
    let report = fs::read(root.path().join(pointer["path"].as_str().unwrap())).unwrap();
    assert_eq!(pointer["sha256"], cache_host::mock_inventory::hash(&report));
    assert_eq!(
        fs::read(&github_output).unwrap(),
        b"existing=value\n",
        "{error}"
    );
    fs::write(&inventory_file, &saved_inventory).unwrap();
    inventory.maintain_at(u64::MAX).unwrap();
    assert!(
        attempt.is_dir(),
        "failed handoff preserves the original attempt"
    );
    assert_eq!(fs::read(&built).unwrap(), b"actual mock build bytes");
    let completed = run_seal();
    assert!(
        completed.status.success(),
        "{}",
        String::from_utf8_lossy(&completed.stderr)
    );
    assert_eq!(fs::read(&count).unwrap(), b"x");
    assert_eq!(
        fs::read(&github_output).unwrap(),
        b"existing=value\ncache_0_sealed=true\n"
    );
    assert_eq!(
        fs::read(root.path().join(original)).unwrap(),
        original_bytes
    );
    let mut originals = Vec::new();
    for (producer, path) in [
        (
            "cache-probe-attempt",
            attempt.strip_prefix(root.path()).unwrap().to_str().unwrap(),
        ),
        ("cache-plan", output),
    ] {
        let status = inventory.producer_status(producer, Some(path)).unwrap();
        assert_eq!(status["records"].as_array().unwrap().len(), 1, "{status}");
        originals.push(status["records"][0]["id"].as_str().unwrap().to_owned());
    }
    inventory.maintain_originals_at(&originals, 0).unwrap();
    assert!(attempt.is_dir() && root.path().join(output).is_file());
    let mut rounds = Vec::new();
    // Two retained outputs, eleven declared physical nodes, and up to four
    // phase/edge transitions per output. The original 25 ms round budget stays
    // unchanged, including rounds that only advance bounded metadata work.
    for _ in 0..(11 + 4 * 2) {
        if originals.is_empty() {
            break;
        }
        let round = inventory
            .maintain_originals_at(&originals, u64::MAX)
            .unwrap();
        for error in round["accounting_errors"].as_array().unwrap() {
            // Nonblocking maintenance may honestly preserve a busy local
            // component. Corruption is not accepted, and the final physical
            // retirement assertions still require all busy work to resolve.
            assert!(
                error["reason"]
                    .as_str()
                    .unwrap()
                    .contains("metadata is busy"),
                "{round}"
            );
            assert!(
                !round["protected"].as_array().unwrap().is_empty(),
                "{round}"
            );
        }
        originals.retain(|id| {
            !round["disposed"]
                .as_array()
                .unwrap()
                .iter()
                .any(|retired| retired["id"].as_str() == Some(id))
        });
        rounds.push(round);
    }
    fs::write(
        root.path().join("maintenance.json"),
        serde_json::to_vec(&rounds).unwrap(),
    )
    .unwrap();
    assert!(
        !attempt.exists(),
        "confirmed terminal originals retire after consumer release: {rounds:?}"
    );
    assert!(
        !root.path().join(output).exists(),
        "the released plan retires through its own finite policy"
    );
    // Reusing an entirely retired address creates a different attempt. A stale
    // plan must not qualify that later generation, even with equal semantic keys.
    let next = invoke(root.path(), output);
    assert!(
        next.status.success(),
        "{}",
        String::from_utf8_lossy(&next.stderr)
    );
    let next_plan: Value = serde_json::from_slice(&next.stdout).unwrap();
    assert_eq!(plan["caches"], next_plan["caches"]);
    assert_ne!(
        plan["inputs"]["compiler"]["original"]["attempt_id"],
        next_plan["inputs"]["compiler"]["original"]["attempt_id"]
    );
    fs::write(root.path().join(output), serde_json::to_vec(&plan).unwrap()).unwrap();
    let stale = seal(root.path(), output, None);
    assert!(!stale.status.success());
    assert!(
        String::from_utf8_lossy(&stale.stderr)
            .contains("original digest or attempt identity differs"),
        "{}",
        String::from_utf8_lossy(&stale.stderr)
    );
    assert_eq!(fs::read(&count).unwrap(), b"xx");
}
