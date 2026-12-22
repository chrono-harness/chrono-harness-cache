//! The release build uses the cache process's own plan, replay, error and journal.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
#[path = "../../cache/src/verified_text.rs"]
mod text;
#[cfg(not(verus_keep_ghost))]
use chrono_cache::verified_planner::text::exec_same_text;
#[cfg(verus_keep_ghost)]
use text::exec_same_text;

verus! {
fn plan_matches(wanted: &String, version: &String, consumer: &String, operations: &[String], key: &String) -> (valid: bool)
    ensures valid == (version@ == wanted@ && consumer@ == "build"@ && operations@.len() == 1
        && operations@[0]@ == "build.cache"@ && key@ != ""@),
{
    *version == *wanted && *consumer == "build".to_string() && operations.len() == 1
        && operations[0] == "build.cache".to_string() && *key != "".to_string()
}

fn rejected_unknown(code: i32, error_size: u64) -> (valid: bool)
    ensures valid == (code == 2 && error_size > 0),
{ code == 2 && error_size > 0 }

fn release_matches(checkout: &str, workflow_sha: &str, packaged: &str, plan: &str, replay: &str) -> (valid: bool)
    ensures valid == (checkout@ == workflow_sha@ && packaged@ == plan@ && packaged@ == replay@),
{
    exec_same_text(checkout, workflow_sha)
        && exec_same_text(packaged, plan)
        && exec_same_text(packaged, replay)
}

fn receipt_matches(code: i64, joined: bool, pid: u64, launch_pid: u64, digest: &String, launch_digest: &String, expected: &String, observed: &String) -> (valid: bool)
    ensures valid == (code == 0 && joined && pid > 0 && pid == launch_pid
        && digest@ == launch_digest@ && expected@ == observed@),
{ code == 0 && joined && pid > 0 && pid == launch_pid && *digest == *launch_digest && *expected == *observed }

fn planned_event(producer: &String, event: &String) -> (valid: bool)
    ensures valid == (producer@ == "chrono-cache"@ && event@ == "cache.plan.prepared"@),
{ *producer == "chrono-cache".to_string() && *event == "cache.plan.prepared".to_string() }

fn same_replay(first: &[u8], replay: &[u8], inputs: usize) -> (valid: bool)
    ensures valid == (inputs == 2 && first@ == replay@),
{
    if inputs != 2 || first.len() != replay.len() { return false; }
    let mut i = 0;
    while i < first.len()
        invariant first.len() == replay.len(), i <= first.len(), forall|j: int| 0 <= j < i ==> first@[j] == replay@[j],
        decreases first.len() - i,
    {
        if first[i] != replay[i] { return false; }
        i += 1;
    }
    assert(first@ =~= replay@);
    true
}

fn expect_release(condition: bool)
    requires condition,
{
    if !condition { panic!("release observation differs"); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_observer_rejects_different_inputs_and_processes() {
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("build"); reveal_strlit("other"); reveal_strlit("build.cache");
        reveal_strlit("key"); reveal_strlit(""); reveal_strlit("chrono-cache"); reveal_strlit("cache.plan.prepared");
        assert("key"@.len() != ""@.len());
        assert("key"@.len() != "other"@.len());
        assert("other"@.len() != "chrono-cache"@.len());
        assert("build"@[0] != "other"@[0]);
    }
    let build = "build".to_string();
    let wrong = "other".to_string();
    let op = "build.cache".to_string();
    let ops = [op];
    let key = "key".to_string();
    expect_release(plan_matches(&key, &key, &build, &ops, &key));
    expect_release(!plan_matches(&key, &wrong, &build, &ops, &key));
    expect_release(!plan_matches(&key, &key, &wrong, &ops, &key));
    expect_release(!plan_matches(&key, &key, &build, &ops, &"".to_string()));
    expect_release(rejected_unknown(2, 1));
    expect_release(!rejected_unknown(0, 1));
    expect_release(!rejected_unknown(2, 0));
    expect_release(receipt_matches(0, true, 7, 7, &key, &key, &key, &key));
    expect_release(!receipt_matches(0, true, 7, 8, &key, &key, &key, &key));
    expect_release(!receipt_matches(0, false, 7, 7, &key, &key, &key, &key));
    expect_release(!receipt_matches(0, true, 7, 7, &key, &wrong, &key, &key));
    expect_release(!receipt_matches(0, true, 7, 7, &key, &key, &key, &wrong));
    expect_release(planned_event(&"chrono-cache".to_string(), &"cache.plan.prepared".to_string()));
    expect_release(!planned_event(&wrong, &"cache.plan.prepared".to_string()));
    expect_release(release_matches("key", "key", "other", "other", "other"));
    expect_release(!release_matches("key", "other", "key", "key", "key"));
    expect_release(!release_matches("key", "key", "key", "other", "key"));
    expect_release(!release_matches("key", "key", "key", "key", "other"));
}

fn deployed_check() -> &'static str { include_str!("../../../check.sh") }
fn native_recipe() -> &'static str { include_str!("../../../.chrono-harness/ci/native-check.json") }

/// Compare each complete source argument, including its ordering in the compiler receipt.
fn source_arguments(actual: &[&str], expected: &[&str]) -> (matches: bool)
    ensures matches == (actual.len() == expected.len() && forall|i: int| 0 <= i < expected.len()
        ==> actual@[i]@ == expected@[i]@),
{
    if actual.len() != expected.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), actual.len() == expected.len(),
            forall|j: int| 0 <= j < i ==> actual@[j]@ == expected@[j]@,
        decreases expected.len() - i,
    {
        if !exec_same_text(actual[i], expected[i]) { return false; }
        i += 1;
    }
    true
}

fn cache_registration() -> &'static str { include_str!("../../../.chrono-harness/ci/check.json") }

fn deployed_cache_action() -> &'static str { include_str!("../../../.github/actions/native-check/action.yml") }

fn native_workflow() -> (source: &'static str) { include_str!("../../../.github/workflows/check.yml") }

fn deployed_release() -> &'static str { include_str!("../../../.github/workflows/release.yml") }

/// The release tag contributes everything before the first prerelease separator.
fn version_end(bytes: &[u8]) -> (end: usize)
    ensures end <= bytes.len(),
        end < bytes.len() ==> bytes@[end as int] == 45,
        forall |i:int| 0 <= i < end ==> bytes@[i] != 45,
{
    let mut end = 0;
    while end < bytes.len()
        invariant end <= bytes.len(), forall |i:int| 0 <= i < end ==> bytes@[i] != 45,
        decreases bytes.len() - end,
    {
        if bytes[end] == 45 { return end; }
        end += 1;
    }
    end
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use serde_json::Value;
    use sha2::{Digest, Sha256};

    #[test]
    fn source_and_publish_use_the_same_release_verifier() {
        let workflow: serde_yaml::Value = serde_yaml::from_str(deployed_release()).unwrap();
        let revision = |job: &str| {
            let mut pins = workflow["jobs"][job]["steps"]
                .as_sequence()
                .unwrap()
                .iter()
                .filter_map(|step| {
                    step["uses"]
                        .as_str()?
                        .strip_prefix("chrono-harness/chrono-harness-host-release@")
                });
            let pin = pins.next().expect("missing release verifier");
            assert!(pins.next().is_none());
            assert_eq!(pin.len(), 40, "invalid {job} verifier revision {pin}");
            assert!(
                pin.bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            );
            assert!(pin.bytes().any(|b| b != b'0'));
            pin
        };
        assert_eq!(revision("source"), revision("publish"));
    }
    use std::{
        env,
        error::Error,
        fs,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    fn text(value: &Value) -> Result<String> {
        Ok(value
            .as_str()
            .ok_or("expected string in release observation")?
            .to_owned())
    }

    fn document(path: &Path) -> Result<Value> {
        Ok(serde_json::from_slice(&fs::read(path)?)?)
    }

    type Run<'a> = dyn FnMut(&mut Command) -> Result<(i32, Vec<u8>)> + 'a;

    fn success(cmd: &mut Command, code: i32) -> Result<()> {
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        Ok(())
    }

    fn core_version(event: &str, tag: &str, run: &mut Run<'_>) -> Result<String> {
        let raw = if exec_same_text(event, "push") {
            tag.strip_prefix('v').unwrap_or(tag).to_owned()
        } else {
            let mut cmd = Command::new("cargo");
            cmd.stderr(Stdio::inherit()).args([
                "metadata",
                "--locked",
                "--no-deps",
                "--format-version",
                "1",
                "--manifest-path",
                "crates/cache/Cargo.toml",
            ]);
            let (code, stdout) = run(&mut cmd)?;
            success(&mut cmd, code)?;
            let packages: Value = serde_json::from_slice(&stdout)?;
            let cache = packages["packages"]
                .as_array()
                .ok_or("missing packages")?
                .iter()
                .find(|p| p["name"] == "chrono-cache")
                .ok_or("missing chrono-cache")?;
            text(&cache["version"])?
        };
        Ok(raw[..version_end(raw.as_bytes())].to_owned())
    }

    fn plan(binary: &Path, host: &Path, consumer: &str) -> Command {
        let mut cmd = Command::new(binary);
        cmd.stderr(Stdio::inherit())
            .args(["plan", "--host-root"])
            .arg(host)
            .args([
                "--config",
                ".chrono-harness/cache.json",
                "--consumer",
                consumer,
            ]);
        cmd
    }

    fn plans(binary: &Path, host: &Path, run: &mut Run<'_>) -> Result<()> {
        for pass in ["first.json", "replay.json"] {
            let mut cmd = plan(binary, host, "build");
            cmd.args([
                "--plan-output",
                ".chrono-harness/state/cache/release/plan.json",
            ]);
            let (code, stdout) = run(&mut cmd)?;
            fs::write(host.join(pass), stdout)?;
            success(&mut cmd, code)?;
        }
        Ok(())
    }

    fn file_key(packaged: &Path, run: &mut Run<'_>) -> Result<()> {
        let mut cmd = Command::new("cargo");
        cmd.stderr(Stdio::inherit())
            .env("CHRONO_CACHE_RELEASE_BINARY", packaged)
            .args([
                "test",
                "--quiet",
                "--release",
                "--locked",
                "--manifest-path",
                "crates/cache-tests/Cargo.toml",
                "--test",
                "keys",
                "file_key_uses_the_raw_file_bytes_and_namespace",
                "--",
                "--exact",
            ])
            .stdout(Stdio::inherit());
        let (code, _) = run(&mut cmd)?;
        success(&mut cmd, code)
    }

    fn prepare_probes(config: &Path) -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let program = env::split_paths(&env::var_os("PATH").ok_or("missing PATH")?)
            .map(|dir| dir.join("uname"))
            .find(|file| {
                file.metadata()
                    .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
            })
            .ok_or("uname missing")?;
        fs::copy(
            "crates/cache-tests/tests/fixtures/retention.json",
            config.join("retention.json"),
        )?;
        let path = config.join("cache.json");
        let mut doc = document(&path)?;
        for (key, arg) in [("lock", "-s"), ("manifest", "-m")] {
            doc["inputs"][key] = serde_json::json!({"kind":"command","command":{"program":program,"args":[arg],"env":{},"timeout_seconds":10,"output_limit_bytes":4096},"inherit":[],"result":"stdout"});
        }
        fs::write(path, format!("{doc:#}\n"))?;
        fs::write(
            config.join("logging.json"),
            concat!(
                r#"{"schema":"chrono-runtime-logging/v1","level":"debug","directory":".chrono-harness/logs/","max_bytes":1048576,"max_files":2,"keep_seconds":3600,"stderr":false}"#,
                "\n"
            ),
        )?;
        Ok(())
    }

    pub(super) fn build() -> Result<()> {
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        let binary =
            PathBuf::from(env::var_os("CARGO_TARGET_DIR").ok_or("missing CARGO_TARGET_DIR")?)
                .join("release/chrono-cache");
        let host = temp.join("cache-host");
        let config = host.join(".chrono-harness");
        fs::create_dir_all(&config)?;
        for file in fs::read_dir(".github/fixtures/cache-plan")? {
            let file = file?;
            if file.path().extension().is_some_and(|ext| ext == "json") {
                fs::copy(file.path(), config.join(file.file_name()))?;
            }
        }
        for file in ["Cargo.lock", "Cargo.toml"] {
            fs::copy(Path::new("crates/cache").join(file), host.join(file))?;
        }
        let run = &mut |cmd: &mut Command| -> Result<_> {
            let out = cmd.output()?;
            Ok((
                out.status.code().ok_or("child terminated by signal")?,
                out.stdout,
            ))
        };
        let mut cmd = plan(&binary, &host, "build");
        let (code, stdout) = run(&mut cmd)?;
        fs::write(host.join("plan.json"), stdout)?;
        success(&mut cmd, code)?;
        let version = core_version(
            &env::var("GITHUB_EVENT_NAME")?,
            &env::var("GITHUB_REF_NAME").unwrap_or_default(),
            run,
        )?;
        let (unknown, _) = run(plan(&binary, &host, "unknown")
            .stdout(Stdio::inherit())
            .stderr(fs::File::create(host.join("error"))?))?;
        prepare_probes(&config)?;
        plans(&binary, &host, run)?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        let packaged = dist.join(format!("chrono-cache-{}", env::var("PLATFORM")?));
        fs::copy(&binary, &packaged)?;
        file_key(&packaged, run)?;
        let mut git = Command::new("git");
        let (code, stdout) = run(git.args(["rev-parse", "HEAD"]).stderr(Stdio::inherit()))?;
        success(&mut git, code)?;
        check(
            &version,
            &host,
            unknown,
            &packaged,
            std::str::from_utf8(&stdout)?.trim_end_matches('\n'),
            &env::var("GITHUB_SHA")?,
        )
    }

    pub(super) fn check(
        version: &String,
        host: &Path,
        code: i32,
        packaged: &Path,
        checkout: &str,
        workflow_sha: &str,
    ) -> Result<()> {
        let plan = document(&host.join("plan.json"))?;
        let operations: Vec<String> =
            serde_json::from_value(plan["consumer_operations"]["operations"].clone())?;
        if !plan_matches(
            version,
            &text(&plan["planner"]["version"])?,
            &text(&plan["consumer"])?,
            &operations,
            &text(&plan["caches"]["cargo"]["key"])?,
        ) {
            return Err("release plan differs".into());
        }
        if !rejected_unknown(code, fs::metadata(host.join("error"))?.len()) {
            return Err("unknown consumer observation differs".into());
        }
        let first = fs::read(host.join("first.json"))?;
        let replay = fs::read(host.join("replay.json"))?;
        let parsed: Value = serde_json::from_slice(&first)?;
        let inputs = parsed["inputs"]
            .as_object()
            .ok_or("missing replay inputs")?;
        if !same_replay(&first, &replay, inputs.len()) {
            return Err("replayed output or input count differs".into());
        }
        for input in ["lock", "manifest"] {
            let original = &inputs.get(input).ok_or("missing input")?["original"];
            let path = host.join(text(&original["path"])?);
            let bytes = fs::read(&path)?;
            let receipt: Value = serde_json::from_slice(&bytes)?;
            let launch = document(
                &path
                    .parent()
                    .ok_or("missing receipt directory")?
                    .join("launch.json"),
            )?;
            if !receipt_matches(
                receipt["exit_code"].as_i64().ok_or("missing exit")?,
                receipt["owned_work_joined"]
                    .as_bool()
                    .ok_or("missing ownership")?,
                receipt["child_pid"].as_u64().ok_or("missing PID")?,
                launch["child_pid"].as_u64().ok_or("missing launch PID")?,
                &text(&receipt["sha256"])?,
                &text(&launch["sha256"])?,
                &text(&original["sha256"])?,
                &hex::encode(Sha256::digest(&bytes)),
            ) {
                return Err(format!("{input} process receipt differs").into());
            }
        }
        let mut found = false;
        for entry in fs::read_dir(host.join(".chrono-harness/logs"))? {
            let path = entry?.path();
            if path.extension().is_some_and(|ext| ext == "jsonl") {
                for event in
                    serde_json::Deserializer::from_slice(&fs::read(path)?).into_iter::<Value>()
                {
                    let event = event?;
                    if let (Some(p), Some(e)) =
                        (event["producer"].as_str(), event["event"].as_str())
                    {
                        found |= planned_event(&p.to_owned(), &e.to_owned());
                    }
                }
            }
        }
        if !found {
            return Err("missing prepared event".into());
        }
        let digest = hex::encode(Sha256::digest(fs::read(packaged)?));
        if !release_matches(
            checkout,
            workflow_sha,
            &digest,
            &text(&plan["planner"]["sha256"])?,
            &text(&parsed["planner"]["sha256"])?,
        ) {
            return Err("release checkout or packaged planner identity differs".into());
        }
        println!("release_observation source={checkout} planner_sha256={digest} version={version}");
        Ok(())
    }

    #[test]
    fn split_verification_binds_every_compiler_input_in_order() {
        assert!(deployed_check().contains(" .chrono-harness/ci/native-check.json "));
        let recipe: Value = serde_json::from_str(native_recipe()).unwrap();
        let admissions = recipe["managed"]["compiler"]["roots"].as_array().unwrap();
        let product = [
            "verify.cache-planner",
            "crates/cache/src/verified_planner.rs",
            "crates/cache/src/archive.rs",
            "crates/cache/src/main.rs",
            "crates/cache/src/files.rs",
            "crates/cache/src/../examples/prepare-cargo.rs",
            "crates/cache/src/record_stage.rs",
            "crates/cache/src/zip_records.rs",
            "crates/cache/src/cli.rs",
            "crates/cache/src/retention.rs",
            "crates/cache/src/verified_cli.rs",
            "crates/cache/src/prepare_cargo.rs",
            "crates/cache/src/verified_content.rs",
            "crates/cache/src/attempt.rs",
            "crates/cache/src/recovery.rs",
            "crates/cache/src/probe.rs",
            "crates/cache/src/verified_text.rs",
            "crates/cache/src/document.rs",
            "crates/cache/src/content.rs",
            "crates/cache/src/lib.rs",
        ];
        let tests = [
            "verify.cache-planner-tests",
            "crates/cache-tests/tests/verified_planner.rs",
            "crates/cache-tests/tests/../../cache/src/verified_planner.rs",
            "crates/cache-tests/tests/../../cache/src/archive.rs",
            "crates/cache-tests/tests/../../cache/src/main.rs",
            "crates/cache-tests/tests/../../cache/src/files.rs",
            "crates/cache-tests/tests/../../cache/src/../examples/prepare-cargo.rs",
            "crates/cache-tests/tests/../../cache/src/record_stage.rs",
            "crates/cache-tests/tests/../../cache/src/zip_records.rs",
            "crates/cache-tests/tests/../../cache/src/cli.rs",
            "crates/cache-tests/tests/../../cache/src/retention.rs",
            "crates/cache-tests/tests/../../cache/src/verified_cli.rs",
            "crates/cache-tests/tests/../../cache/src/prepare_cargo.rs",
            "crates/cache-tests/tests/../../cache/src/verified_content.rs",
            "crates/cache-tests/tests/../../cache/src/attempt.rs",
            "crates/cache-tests/tests/../../cache/src/recovery.rs",
            "crates/cache-tests/tests/../../cache/src/probe.rs",
            "crates/cache-tests/tests/../../cache/src/verified_text.rs",
            "crates/cache-tests/tests/../../cache/src/document.rs",
            "crates/cache-tests/tests/../../cache/src/content.rs",
            "crates/cache-tests/tests/../../cache/src/lib.rs",
            "crates/cache-tests/tests/continuity.rs",
            "crates/cache-tests/tests/keys.rs",
            "crates/cache-tests/tests/support/probe.rs",
            "crates/cache-tests/tests/recovery.rs",
            "crates/cache-tests/tests/custody.rs",
            "crates/cache-tests/tests/support/cache_host.rs",
            "crates/cache-tests/tests/support/mock_inventory.rs",
            "crates/cache-tests/tests/support/mock_owner.rs",
        ];
        assert_eq!(admissions.len(), 2);
        for (root, expected) in admissions
            .iter()
            .zip([product.as_slice(), tests.as_slice()])
        {
            let argv = std::iter::once(root["operation"].as_str().unwrap())
                .chain(
                    root["sources"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|path| path.as_str().unwrap()),
                )
                .collect::<Vec<_>>();
            assert!(source_arguments(&argv, expected), "{argv:?}");
        }
    }

    #[test]
    fn generated_cache_action_runs_the_registered_restores_and_saves() {
        let registration: Value = serde_json::from_str(cache_registration()).unwrap();
        let persistent = &registration["persistent_cache"];
        let restore = persistent["restore_action"].as_str().unwrap();
        let save = persistent["save_action"].as_str().unwrap();
        let job = &persistent["jobs"]["check"];
        let mut expected = vec![restore; job["caches"].as_array().unwrap().len()];
        expected.extend(vec![save; job["save_caches"].as_array().unwrap().len()]);
        let action: serde_yaml::Value = serde_yaml::from_str(deployed_cache_action()).unwrap();
        let steps = action["runs"]["steps"].as_sequence().unwrap();
        let actual: Vec<_> = steps
            .iter()
            .filter_map(|step| step["uses"].as_str())
            .collect();
        assert!(source_arguments(&actual, &expected), "{actual:?}");
    }

    #[test]
    fn macos_check_builds_through_the_cache_before_running_native_proofs() {
        let workflow: serde_yaml::Value = serde_yaml::from_str(native_workflow()).unwrap();
        let job = &workflow["jobs"]["check"];
        assert_eq!(job["runs-on"].as_str(), Some("macos-15"));
        let steps = job["steps"].as_sequence().unwrap();
        let commands: Vec<_> = steps
            .iter()
            .filter_map(|step| {
                if let Some(action) = step["uses"].as_str() {
                    return Some(action.split('@').next().unwrap());
                }
                step["run"].as_str()
            })
            .collect();
        let build = commands
            .iter()
            .position(|step| *step == "$/.github/actions/native-check")
            .unwrap();
        assert!(source_arguments(
            &commands[..6],
            &[
                "actions/checkout",
                "chrono-harness/chrono-harness-cache",
                "chrono-harness/chrono-harness-ci",
                "chrono-harness/chrono-harness-runner",
                "chrono-harness/chrono-harness-host-bootstrap",
                "jdx/mise-action"
            ]
        ));
        assert!(
            commands[6].contains(".chrono-harness/ci/prepare-cargo \"$CHRONO_CACHE_EXECUTABLE\" \"$CHRONO_RUNNER_EXECUTABLE\"")
        );
        assert_eq!(build, 7);
        assert_eq!(commands.get(build + 1), Some(&"./check.sh verify"));
        assert_eq!(commands.get(build + 2), Some(&"actions/upload-artifact"));
        assert!(commands.last().unwrap().contains("debug/incremental"));
    }

    #[test]
    fn plan_version_and_replay_stop_before_publication() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        for (event, tag, expected) in [
            ("push", "v1.2.3-rc.1-more", "1.2.3"),
            ("pull_request", "", "2.0.1"),
        ] {
            let mut invoked = false;
            let version = core_version(event, tag, &mut |cmd| {
                invoked = true;
                assert_eq!(cmd.get_program(), "cargo");
                assert_eq!(
                    cmd.get_args().collect::<Vec<_>>(),
                    [
                        "metadata",
                        "--locked",
                        "--no-deps",
                        "--format-version",
                        "1",
                        "--manifest-path",
                        "crates/cache/Cargo.toml"
                    ]
                );
                Ok((0,br#"{"packages":[{"name":"other","version":"1"},{"name":"chrono-cache","version":"2.0.1"}]}"#.to_vec()))
            })?;
            assert_eq!(version, expected);
            assert_eq!(invoked, event != "push");
        }
        let mut calls = vec![];
        let failed = plans(Path::new("binary"), tmp.path(), &mut |cmd| {
            assert_eq!(cmd.get_program(), "binary");
            calls.push(cmd.get_args().map(|a| a.to_owned()).collect::<Vec<_>>());
            Ok((if calls.len() == 2 { 7 } else { 0 }, b"raw\n".to_vec()))
        });
        assert!(failed.is_err());
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0], calls[1]);
        assert_eq!(
            calls[0],
            [
                "plan",
                "--host-root",
                tmp.path().to_str().unwrap(),
                "--config",
                ".chrono-harness/cache.json",
                "--consumer",
                "build",
                "--plan-output",
                ".chrono-harness/state/cache/release/plan.json"
            ]
        );
        assert_eq!(fs::read(tmp.path().join("first.json"))?, b"raw\n");
        assert_eq!(fs::read(tmp.path().join("replay.json"))?, b"raw\n");
        let package = tmp.path().join("chrono-cache-platform");
        assert!(
            file_key(&package, &mut |cmd| {
                assert_eq!(cmd.get_program(), "cargo");
                assert_eq!(
                    cmd.get_args().collect::<Vec<_>>(),
                    [
                        "test",
                        "--quiet",
                        "--release",
                        "--locked",
                        "--manifest-path",
                        "crates/cache-tests/Cargo.toml",
                        "--test",
                        "keys",
                        "file_key_uses_the_raw_file_bytes_and_namespace",
                        "--",
                        "--exact"
                    ]
                );
                assert_eq!(
                    cmd.get_envs().next().unwrap(),
                    (
                        "CHRONO_CACHE_RELEASE_BINARY".as_ref(),
                        Some(package.as_os_str())
                    )
                );
                Ok((3, Vec::new()))
            })
            .is_err()
        );
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().skip(1).eq(["--build"]) {
        return native::build();
    }
    let [_, version, host, code, packaged, checkout, workflow_sha]: [String; 7] = std::env::args()
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "expected version, host, unknown-consumer exit, packaged binary, checkout and workflow SHA")?;
    native::check(
        &version,
        std::path::Path::new(&host),
        code.parse()?,
        std::path::Path::new(&packaged),
        &checkout,
        &workflow_sha,
    )
}
