//! Independent attempt judgments and Rust behavior at the IO boundary.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{expect_cache_true, policy};
#[cfg(not(verus_keep_ghost))]
use chrono_cache::verified_planner as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn request_identity_keeps_full_text_and_missing_distinct() {
    proof {
        reveal_strlit("attempt"); reveal_strlit("attempt\0"); reveal_strlit("Attempt");
        assert("attempt"@.len() != "attempt\0"@.len());
        assert("attempt"@[0] != "Attempt"@[0]);
    }
    expect_cache_true(policy::same_attempt("attempt", Some("attempt")));
    expect_cache_true(!policy::same_attempt("attempt", Some("attempt\0")));
    expect_cache_true(!policy::same_attempt("attempt", Some("Attempt")));
    expect_cache_true(!policy::same_attempt("attempt", None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn custody_needs_original_terminal_publication_and_finished_consumer() {
    expect_cache_true(policy::accept_original(true, true, true));
    expect_cache_true(!policy::accept_original(false, true, true));
    expect_cache_true(!policy::accept_original(true, false, true));
    expect_cache_true(!policy::accept_original(true, true, false));
    expect_cache_true(!policy::accept_original(false, false, false));
    expect_cache_true(policy::release_custody(true, true, true, true));
    expect_cache_true(!policy::release_custody(false, true, true, true));
    expect_cache_true(!policy::release_custody(true, false, true, true));
    expect_cache_true(!policy::release_custody(true, true, false, true));
    expect_cache_true(!policy::release_custody(true, true, true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_bound_terminal_attempts_replay() {
    expect_cache_true(policy::replay_attempt(true, true));
    expect_cache_true(!policy::replay_attempt(true, false));
    expect_cache_true(!policy::replay_attempt(false, true));
    expect_cache_true(!policy::replay_attempt(false, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn all_terminal_process_facts_are_required() {
    expect_cache_true(policy::confirmed_probe(true, 0, None, true));
    expect_cache_true(policy::confirmed_probe(true, 7, None, true));
    expect_cache_true(policy::confirmed_probe(true, i32::MAX, None, true));
    expect_cache_true(policy::confirmed_probe(true, -1, Some(9), true));
    expect_cache_true(!policy::confirmed_probe(false, 0, None, true));
    expect_cache_true(!policy::confirmed_probe(true, -1, None, true));
    expect_cache_true(!policy::confirmed_probe(true, i32::MIN, None, true));
    expect_cache_true(!policy::confirmed_probe(true, 0, None, false));
    expect_cache_true(!policy::confirmed_probe(false, -1, None, true));
    expect_cache_true(!policy::confirmed_probe(false, 0, None, false));
    expect_cache_true(!policy::confirmed_probe(true, -1, None, false));
    expect_cache_true(!policy::confirmed_probe(false, -1, None, false));
    expect_cache_true(!policy::confirmed_probe(false, -1, Some(9), true));
    expect_cache_true(!policy::confirmed_probe(true, -1, Some(9), false));
}



#[cfg(not(verus_keep_ghost))]
fn expect_cache_true(actual: bool)
    requires actual,
{ assert!(actual); }
}

#[cfg(not(verus_keep_ghost))]
mod behavior {
    use super::super::cache_host::{attempt_path, invoke, mock_git, plan_args, probe_config, seal};
    use super::super::*;

    #[test]
    fn new_attempt_preserves_the_first_error_and_records_failed_probes() {
        use super::policy::start_cache_attempt;
        use std::cell::RefCell;
        let stages = ["digest", "start", "begin", "write", "inputs", "finish"];
        for stop in [
            "admission",
            "retired",
            "digest",
            "start",
            "begin",
            "write",
            "inputs",
            "finish",
            "unknown",
            "ok",
        ] {
            let seen = RefCell::new(Vec::new());
            let step = |name: &'static str| {
                seen.borrow_mut().push(name);
                if name == stop {
                    Err(name.to_owned())
                } else {
                    Ok(())
                }
            };
            let admission = match stop {
                "admission" => Err(stop.to_owned()),
                "retired" => Ok(false),
                _ => Ok(true),
            };
            let result = start_cache_attempt(
                "attempt",
                admission,
                || step("digest").map(|()| "identity".to_owned()),
                || step("start").map(|()| 41),
                |hash| {
                    assert_eq!(hash, "identity");
                    step("begin").map(|()| 7)
                },
                |state, hash, time| {
                    assert_eq!((state, hash.as_str(), time), (7, "identity", 41));
                    (8, step("write"))
                },
                |state| {
                    assert_eq!(state, 8);
                    (9, stop == "unknown", step("inputs").map(|()| 17))
                },
                || step("finish").map(|()| 42),
            );
            match stop {
                "admission" | "retired" => {
                    assert!(seen.borrow().is_empty());
                    let error = if stop == "retired" {
                        "E_CACHE_ATTEMPT: original unavailable or released; no redispatch; original attempt"
                    } else {
                        stop
                    };
                    assert_eq!(result.unwrap_err(), error);
                }
                "inputs" | "unknown" | "ok" => {
                    assert_eq!(*seen.borrow(), stages);
                    let value = if stop == "inputs" {
                        Err(stop.to_owned())
                    } else {
                        Ok(17)
                    };
                    assert_eq!(
                        result.unwrap(),
                        (9, "identity".into(), stop != "unknown", value, 42)
                    );
                }
                _ => {
                    let index = stages.iter().position(|name| *name == stop).unwrap();
                    assert_eq!(*seen.borrow(), &stages[..=index]);
                    assert_eq!(result.unwrap_err(), stop);
                }
            }
        }
    }

    #[test]
    fn reserved_member_propagates_each_error_before_the_next_operation() {
        use super::policy::retention_service::write_reserved;
        use std::cell::RefCell;
        let stages = ["reserve", "open", "write", "sync"];
        for end in 0..=stages.len() {
            let seen = RefCell::new(Vec::new());
            let step = |index| {
                seen.borrow_mut().push(stages[index]);
                if index == end {
                    Err(stages[index])
                } else {
                    Ok(())
                }
            };
            let result = write_reserved(
                b"\0x",
                |length| {
                    assert_eq!(length, 2);
                    step(0).map(|()| "reserved")
                },
                |target| {
                    assert_eq!(target, "reserved");
                    step(1).map(|()| 23)
                },
                |file, raw| {
                    assert_eq!(file, 23);
                    assert_eq!(raw, b"\0x");
                    step(2).map(|()| 24)
                },
                |file| {
                    assert_eq!(file, 24);
                    step(3)
                },
            );
            assert_eq!(*seen.borrow(), &stages[..(end + 1).min(stages.len())]);
            assert_eq!(result, stages.get(end).map_or(Ok(()), |name| Err(*name)));
        }
    }

    #[test]
    fn an_engine_error_after_a_recorded_invocation_counts_as_dispatched() {
        let mut recorded = None;
        let (invoked, result) = super::policy::dispatch_probe(
            Ok(37),
            |command| {
                recorded = Some(*command);
                Ok(())
            },
            |command| Err::<(), _>(command),
        );
        assert_eq!(recorded, Some(37));
        assert!(invoked);
        assert_eq!(result, Err(37));
    }

    #[test]
    fn occupied_intent_invocation_and_result_stop_on_the_correct_side_of_dispatch() {
        for member in [
            "intent.json.writing",
            "compiler/invocation.json.writing",
            "result.json.writing",
        ] {
            let (root, mut config) = fixture();
            let count = root.path().join("invocations");
            probe_config(root.path(), &mut config, json!(["count", count]));
            let output = ".chrono-harness/state/cache/conflict/plan.json";
            let attempt = attempt_path(root.path(), output);
            let conflict = root.path().join("occupied-members").join(member);
            fs::create_dir_all(conflict.parent().unwrap()).unwrap();
            fs::write(&conflict, b"preserve").unwrap();
            let run = invoke(root.path(), output);
            assert_eq!(run.status.code(), Some(2), "{run:?}");
            assert!(run.stdout.is_empty() && !root.path().join(output).exists());
            assert_eq!(fs::read(attempt.join(member)).unwrap(), b"preserve");
            let error = String::from_utf8_lossy(&run.stderr);
            let owner = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
                .unwrap()
                .unwrap();
            let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
            let status = owner
                .producer_status("cache-probe-attempt", Some(relative))
                .unwrap();
            let row = &status["records"][0];
            if member.starts_with("compiler/") {
                let original = value(&attempt.join("compiler/error.json"));
                assert_eq!(original["engine_invoked"], false);
                assert_eq!(original["completion"], "not-dispatched");
                assert!(error.contains("compiler/error.json"), "{error}");
                assert!(!attempt.join("compiler/launch.json").exists());
                assert_eq!(value(&attempt.join("result.json"))["terminal"], true);
                assert_eq!(row["phase"], "released");
                assert!(!count.exists());
            } else {
                assert_eq!(row["phase"], "publishing");
                assert_eq!(row["outcome"]["completion"], "not-established");
                assert!(row["role"].as_str().unwrap().starts_with("cache-plan:"));
                assert!(!attempt.join("result.json").exists());
                if member.starts_with("intent") {
                    assert!(!attempt.join("intent.json").exists());
                    assert!(!attempt.join("compiler").exists());
                    assert!(!count.exists());
                } else {
                    assert!(error.contains("result publication"), "{error}");
                    assert_eq!(fs::read(&count).unwrap(), b"x");
                    assert_eq!(
                        value(&attempt.join("compiler/process.json"))["exit_code"],
                        0
                    );
                }
                let retry = invoke(root.path(), output);
                assert_eq!(retry.status.code(), Some(2));
                assert!(String::from_utf8_lossy(&retry.stderr).contains("unknown original result"));
                assert_eq!(count.exists(), member.starts_with("result"));
                if count.exists() {
                    assert_eq!(fs::read(&count).unwrap(), b"x");
                }
            }
        }
    }

    #[test]
    fn replay_reads_only_the_exact_request_and_preserves_the_first_error() {
        use super::policy::{existing_attempt, read_attempt_result};
        let blocked = || -> Result<Option<u8>, &str> { panic!("unexpected status") };
        assert_eq!(
            existing_attempt(Ok(Some(7)), || panic!("enrollment"), blocked),
            Ok(Some(7))
        );
        assert_eq!(
            existing_attempt(Err("owner"), || panic!("enrollment"), blocked),
            Err("owner")
        );
        assert_eq!(
            existing_attempt(Ok(None), || Err("enrollment"), blocked),
            Err("enrollment")
        );
        assert_eq!(existing_attempt(Ok(None), || Ok(false), blocked), Ok(None));
        assert_eq!(
            existing_attempt(Ok(None), || Ok(true), || Err::<Option<u8>, _>("status")),
            Err("status")
        );
        let no_read = || -> Result<u8, String> { panic!("unexpected result read") };
        let wrong = "E_CACHE_ATTEMPT: original request differs; preserve run";
        assert_eq!(
            read_attempt_result("run", "run2", None, || panic!("digest"), no_read).unwrap_err(),
            wrong
        );
        assert_eq!(
            read_attempt_result("run", "run", None, || Err("digest".into()), no_read).unwrap_err(),
            "digest"
        );
        for key in [None, Some("hash\0")] {
            assert_eq!(
                read_attempt_result("run", "run", key, || Ok("hash".into()), no_read).unwrap_err(),
                wrong
            );
        }
        assert_eq!(
            read_attempt_result(
                "run",
                "run",
                Some("hash"),
                || Ok("hash".into()),
                || Err::<u8, _>("result".into())
            )
            .unwrap_err(),
            "result"
        );
    }

    #[test]
    fn replay_stops_at_each_failed_operation_and_releases_only_consumed_errors() {
        use super::policy::replay_cache_attempt;
        let plan = 7;
        let run = |bound, terminal, phase: &str, refreshed: &str, failed: bool, stop: &str| {
            let mut events = Vec::new();
            let step = |events: &mut Vec<&'static str>, name: &'static str| {
                events.push(name);
                if stop == name {
                    Err(name.to_string())
                } else {
                    Ok(())
                }
            };
            let (_, result) = replay_cache_attempt(
                &mut events,
                "dir",
                bound,
                terminal,
                phase,
                (!failed).then_some(&plan),
                failed,
                failed.then_some("probe error"),
                |s| {
                    let r = step(s, "maintain");
                    (s, r)
                },
                |s| {
                    let r = step(s, "status").map(|()| refreshed.to_owned());
                    (s, r)
                },
                |s| {
                    let r = step(s, "publish").map(|()| stop != "unavailable");
                    (s, r)
                },
                |s| {
                    let r = step(s, "verify").map(|()| stop != "different");
                    (s, r)
                },
                |s| {
                    let r = step(s, "consume");
                    (s, r)
                },
                |s| {
                    let r = step(s, "release");
                    (s, r)
                },
            );
            (events, result.copied())
        };
        let order = [
            "maintain", "status", "publish", "verify", "consume", "release",
        ];
        for (i, stop) in order.iter().enumerate() {
            let (seen, result) = run(true, true, "sealing", "publishing", true, stop);
            assert_eq!(seen, &order[..=i]);
            assert_eq!(result.unwrap_err(), *stop);
        }
        for (bound, terminal) in [(false, true), (true, false)] {
            let (seen, result) = run(bound, terminal, "sealing", "publishing", true, "");
            assert!(seen.is_empty());
            assert_eq!(
                result.unwrap_err(),
                "E_CACHE_ATTEMPT: original result unknown or unbound; no redispatch; original dir"
            );
        }
        let (seen, result) = run(true, true, "sealing", "sealing", false, "");
        assert_eq!(seen, &order[..2]);
        assert_eq!(
            result.unwrap_err(),
            "E_CACHE_ATTEMPT: original sealing unfinished; no redispatch; original dir"
        );
        let (seen, result) = run(true, true, "publishing", "", true, "unavailable");
        assert_eq!(seen, ["publish"]);
        assert_eq!(
            result.unwrap_err(),
            "E_CACHE_ATTEMPT: unfinished publication unavailable"
        );
        let (seen, result) = run(true, true, "released", "", true, "different");
        assert_eq!(seen, ["verify"]);
        assert_eq!(
            result.unwrap_err(),
            "E_CACHE_ATTEMPT: original publication unverified; preserve dir"
        );
        assert_eq!(
            run(true, true, "sealing", "publishing", true, ""),
            (order.to_vec(), Err("probe error".into()))
        );
        assert_eq!(
            run(true, true, "sealing", "released", false, ""),
            (vec!["maintain", "status", "verify", "consume"], Ok(7))
        );
        assert_eq!(
            run(true, true, "publishing", "", false, ""),
            (order[2..5].to_vec(), Ok(7))
        );
        assert_eq!(
            run(true, true, "released", "", false, ""),
            (order[3..5].to_vec(), Ok(7))
        );
    }

    #[test]
    fn replay_rechecks_retained_request_depth_and_exact_published_bytes_without_redispatch() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        let output = ".chrono-harness/state/cache/replay/plan.json";
        let first = invoke(root.path(), output);
        assert!(first.status.success(), "{first:?}");
        let attempt = attempt_path(root.path(), output);
        let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
        let path = attempt.join("result.json");
        let original = fs::read(&path).unwrap();
        let saved = fs::read(root.path().join(output)).unwrap();
        let owner = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        let row = owner
            .update(|records| Ok(records[relative].clone()))
            .unwrap();
        let set_outcome = |outcome: &Value, phase: &str| {
            owner
                .update(|records| {
                    let record = records.get_mut(relative).unwrap();
                    record["outcome"] = outcome.clone();
                    record["phase"] = json!(phase);
                    Ok(())
                })
                .unwrap()
        };
        let reject = |message: &str| {
            let run = invoke(root.path(), output);
            assert_eq!(run.status.code(), Some(2), "{run:?}");
            assert!(run.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&run.stderr).contains(message),
                "{run:?}"
            );
            assert_eq!(fs::read(&count).unwrap(), b"x");
            assert_eq!(fs::read(root.path().join(output)).unwrap(), saved);
        };
        let mut nested = row["outcome"].clone();
        for _ in 0..8 {
            nested = json!({"original":nested});
        }
        set_outcome(&json!({"original":nested}), "released");
        fs::remove_file(&path).unwrap();
        reject("original request differs");
        set_outcome(
            &json!({"request_sha256":null,"original":row["outcome"]}),
            "released",
        );
        reject("original request differs");
        set_outcome(&nested, "released");
        reject("unknown original result");
        let mut changed: Value = serde_json::from_slice(&original).unwrap();
        changed["request_sha256"] = json!("not-this-request");
        fs::write(&path, serde_json::to_vec(&changed).unwrap()).unwrap();
        reject("original result unknown or unbound");
        let mut altered = original.clone();
        altered.push(b' ');
        fs::write(&path, &altered).unwrap();
        reject("original publication unverified");
        assert_eq!(fs::read(&path).unwrap(), altered);
        fs::write(&path, &original).unwrap();
        for phase in ["released", "publishing"] {
            set_outcome(&nested, phase);
            let replay = invoke(root.path(), output);
            assert!(replay.status.success(), "{replay:?}");
            assert_eq!(replay.stdout, first.stdout);
            assert_eq!(fs::read(&path).unwrap(), original);
            assert_eq!(fs::read(&count).unwrap(), b"x");
            let status = owner
                .producer_status("cache-probe-attempt", Some(relative))
                .unwrap();
            assert_eq!(status["records"][0]["phase"], "released");
        }
    }

    #[test]
    fn only_selected_commands_get_an_attempt_and_an_occupied_address_is_preserved() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        let file = config["inputs"]["compiler"].clone();
        probe_config(root.path(), &mut config, json!(["count", count]));
        let command = config["inputs"]["compiler"].clone();
        config["inputs"]["compiler"] = file;
        config["inputs"]["other"] = command.clone();
        let output = ".chrono-harness/state/cache/named/plan.json";
        let registration = root.path().join(".chrono-harness/cache.json");
        fs::write(&registration, serde_json::to_vec(&config).unwrap()).unwrap();
        let unselected = invoke(root.path(), ".chrono-harness/state/cache/plain/plan.json");
        assert!(unselected.status.success(), "{unselected:?}");
        assert!(!count.exists());
        assert!(
            !root
                .path()
                .join(".chrono-harness/state/cache-probes")
                .exists()
        );

        config["inputs"]["source"] = command;
        fs::write(&registration, serde_json::to_vec(&config).unwrap()).unwrap();
        let occupied = attempt_path(root.path(), output);
        fs::create_dir_all(&occupied).unwrap();
        fs::write(occupied.join("keep"), b"original").unwrap();
        let blocked = invoke(root.path(), output);
        assert_eq!(blocked.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&blocked.stderr).contains("original unavailable or released")
        );
        assert!(blocked.stdout.is_empty() && !root.path().join(output).exists());
        assert_eq!(fs::read(occupied.join("keep")).unwrap(), b"original");
        assert!(!occupied.join("intent.json").exists() && !count.exists());

        let first = plan(root.path(), &config, "check.one").unwrap();
        let second = plan(root.path(), &config, "check.one").unwrap();
        let original = |v: &Value| {
            v["inputs"]["source"]["original"]["path"]
                .as_str()
                .unwrap()
                .to_owned()
        };
        assert_ne!(original(&first), original(&second));
        for value in [&first, &second] {
            assert!(root.path().join(original(value)).is_file());
        }
        assert_eq!(fs::read(&count).unwrap(), b"xx");
    }

    #[test]
    fn exact_plan_attempt_reentry_does_not_dispatch_another_probe() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        let args = plan_args(root.path(), ".chrono-harness/state/cache/one/plan.json");
        let binary = env!("CARGO_BIN_EXE_chrono-cache-test-cli");
        let first = Command::new(binary).args(&args).output().unwrap();
        assert!(
            first.status.success(),
            "{}",
            String::from_utf8_lossy(&first.stderr)
        );
        let second = Command::new(binary).args(&args).output().unwrap();
        assert!(
            second.status.success(),
            "{}",
            String::from_utf8_lossy(&second.stderr)
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(first.stdout, second.stdout);
        config["namespace"] = json!("changed-request");
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let changed = Command::new(binary).args(&args).output().unwrap();
        assert!(!changed.status.success());
        assert!(String::from_utf8_lossy(&changed.stderr).contains("original request differs"));
        assert_eq!(fs::read(&count).unwrap(), b"x");
    }

    #[test]
    fn replacing_the_host_directory_at_the_same_path_refuses_attempt_replay() {
        use std::os::unix::fs::MetadataExt;
        let (host, mut config) = fixture();
        let root = host.path();
        let count = root.join("invocations");
        probe_config(root, &mut config, json!(["count", count]));
        let output = ".chrono-harness/state/cache/identity/plan.json";
        let first = invoke(root, output);
        assert!(first.status.success(), "{first:?}");
        let attempt = attempt_path(root, output);
        let intent = value(&attempt.join("intent.json"));
        let original = fs::read(attempt.join("result.json")).unwrap();
        let before = fs::metadata(root).unwrap();
        assert_eq!(
            intent["request"]["host_identity"],
            format!("{}:{}:directory", before.dev(), before.ino())
        );

        // Keep the old inode alive. Move all entries, including the retained
        // owner state, so the path, request fields and receipt bytes stay fixed.
        let parked = Host::new();
        let old = parked.path().join("original");
        fs::rename(root, &old).unwrap();
        fs::create_dir(root).unwrap();
        for entry in fs::read_dir(&old).unwrap() {
            let entry = entry.unwrap();
            fs::rename(entry.path(), root.join(entry.file_name())).unwrap();
        }
        assert_ne!(fs::metadata(root).unwrap().ino(), before.ino());
        let refused = invoke(root, output);
        assert_eq!(refused.status.code(), Some(2), "{refused:?}");
        assert!(refused.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&refused.stderr).contains("original request differs"),
            "{refused:?}"
        );
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), original);
        assert_eq!(value(&attempt.join("intent.json")), intent);
        assert_eq!(fs::read(&count).unwrap(), b"x");
    }

    fn value(path: &Path) -> Value {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }
    fn requests(log: &Path) -> Vec<Value> {
        fs::read_to_string(log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect()
    }

    #[test]
    fn plan_reuses_the_canonical_owner_until_eof_and_reaps_it_before_returning() {
        let (host, mut config) = fixture();
        // Host::new uses a path containing "..". prepare also opens the
        // canonical root, while publication still has the caller's spelling.
        let root = host.path();
        let count = root.join("invocations");
        probe_config(root, &mut config, json!(["count", count]));
        let events = root.join("custody-lifecycle");
        let log = root.join("custody-requests.jsonl");
        fs::write(&events, b"").unwrap();
        let output = ".chrono-harness/state/cache/session/plan.json";
        let args = plan_args(root, output);
        for round in 0..2 {
            fs::write(&log, b"").unwrap();
            let reply = chrono_cache::dispatch(&args).unwrap();
            assert_eq!(
                serde_json::from_str::<Value>(&reply).unwrap(),
                value(&root.join(output))
            );
            let trace = requests(&log);
            assert!(
                trace
                    .iter()
                    .filter(|q| q["fact"]["action"] == "adoption")
                    .count()
                    > 1
            );
            assert!(trace.iter().any(|q| q["operation"] == "dependencies"));
            let life = fs::read_to_string(&events).unwrap();
            let lines: Vec<_> = life.lines().collect();
            assert_eq!(lines.len(), 2 * (round + 1), "{life}");
            let child: libc::pid_t = lines[round * 2]
                .strip_prefix("open ")
                .unwrap()
                .parse()
                .unwrap();
            assert!(child > 0);
            assert_eq!(lines[round * 2 + 1], format!("eof {child}"));
            // SAFETY: no status is requested. Only query this mock's PID.
            let waited = unsafe { libc::waitpid(child, std::ptr::null_mut(), libc::WNOHANG) };
            let err = std::io::Error::last_os_error();
            assert_eq!(waited, -1, "owner {child} was not joined");
            assert_eq!(err.raw_os_error(), Some(libc::ECHILD));
            assert_eq!(fs::read(&count).unwrap(), b"x");
        }
    }

    #[test]
    fn missing_owner_or_declined_adoption_stops_before_the_first_probe() {
        use std::os::unix::process::CommandExt;
        for mode in ["spawn", "decline-adoption", "reject-adoption"] {
            let (host, mut config) = fixture();
            let root = host.path();
            let count = root.join("invocations");
            probe_config(root, &mut config, json!(["count", count]));
            let log = root.join("custody-requests.jsonl");
            fs::write(&log, b"").unwrap();
            let output = ".chrono-harness/state/cache/refused/plan.json";
            let run = if mode == "spawn" {
                Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
                    .arg0(root.join("launcher"))
                    .env("PATH", root)
                    .args(plan_args(root, output))
                    .output()
                    .unwrap()
            } else {
                fs::write(root.join(mode), b"").unwrap();
                invoke(root, output)
            };
            assert_eq!(run.status.code(), Some(2), "{mode}: {run:?}");
            assert!(run.stdout.is_empty() && !count.exists() && !root.join(output).exists());
            if mode == "spawn" {
                assert!(requests(&log).is_empty());
                assert!(
                    run.stderr.starts_with(b"start retained-artifacts-v1: "),
                    "{run:?}"
                );
            } else {
                assert_eq!(
                    requests(&log),
                    [json!({"operation":"inventory","fact":{
                    "action":"adoption","producers":["cache-plan","cache-probe-attempt"]}})]
                );
                let message = if mode == "decline-adoption" {
                    "E_CACHE_ATTEMPT: host must adopt retention/v2 for cache probe originals\n"
                } else {
                    "fixture adoption refused\n"
                };
                assert_eq!(run.stderr, message.as_bytes(), "{mode}");
            }
        }
    }

    #[test]
    fn declined_final_original_stops_before_binding_and_preserves_the_exact_plan() {
        let (host, mut config) = fixture();
        let root = host.path();
        let count = root.join("调用-λ");
        probe_config(root, &mut config, json!(["count", count]));
        let policy = root.join(".chrono-harness/retention.json");
        let mut rules = value(&policy);
        rules["producers"]["cache-plan"] = json!([".chrono-harness/state/other/"]);
        fs::write(&policy, serde_json::to_vec(&rules).unwrap()).unwrap();
        let log = root.join("custody-requests.jsonl");
        let output = ".chrono-harness/state/cache/publish/plan.json";
        for _ in 0..2 {
            fs::write(&log, b"").unwrap();
            let run = invoke(root, output);
            assert_eq!(run.status.code(), Some(2), "{run:?}");
            assert_eq!(
                run.stderr,
                b"E_CACHE_ATTEMPT: cache-plan scope must be adopted\n"
            );
            assert!(run.stdout.is_empty() && !root.join(output).exists());
            let result = value(&attempt_path(root, output).join("result.json"));
            let bytes = serde_json::to_vec(&result["plan"]).unwrap();
            let digest = hex::encode(Sha256::digest(&bytes));
            let text = String::from_utf8(bytes).unwrap();
            assert!(text.contains("调用-λ"));
            let trace = requests(&log);
            assert_eq!(
                trace.last().unwrap(),
                &json!({"operation":"inventory","fact":{
                "action":"final-original","producer":"cache-plan","path":output,"text":text,
                "outcome":{"kind":"cache-plan","completion":"confirmed","plan_sha256":digest}}})
            );
            assert!(!trace.iter().any(|q| q["operation"]=="dependencies" || q["fact"]["action"]=="published"));
            assert_eq!(fs::read(&count).unwrap(), b"x");
        }
    }

    #[test]
    fn refused_resume_reports_the_stored_probe_error_before_the_publication_error() {
        for mode in ["exit", "count"] {
            let (host, mut config) = fixture();
            let root = host.path();
            let count = root.join("invocations");
            probe_config(root, &mut config, json!([mode, count]));
            let output = ".chrono-harness/state/cache/resume/plan.json";
            let attempt = attempt_path(root, output);
            let relative = attempt.strip_prefix(root).unwrap().to_str().unwrap();
            fs::write(root.join("interrupt-seal"), b"").unwrap();
            let first = invoke(root, output);
            assert_eq!(first.status.code(), Some(2), "{first:?}");
            assert!(
                String::from_utf8_lossy(&first.stderr).contains("fixture publication interrupted")
            );
            let raw = fs::read(attempt.join("result.json")).unwrap();
            let stored: Value = serde_json::from_slice(&raw).unwrap();
            assert_eq!(stored["terminal"], true);
            let prefix = if mode == "exit" {
                let original = stored["error"].as_str().unwrap();
                assert!(original.contains("exit 7"));
                format!("{original}; ")
            } else {
                assert!(stored["error"].is_null());
                String::new()
            };
            let log = root.join("custody-requests.jsonl");
            fs::write(&log, b"").unwrap();
            let replay = invoke(root, output);
            assert_eq!(replay.status.code(), Some(2), "{replay:?}");
            assert_eq!(replay.stderr,format!("{prefix}E_CACHE_ATTEMPT: terminal publication: fixture resume refused; original {relative}/result.json\n").as_bytes());
            assert_eq!(
                requests(&log).last().unwrap()["fact"],
                json!({
                "action":"resume-sealed","producer":"cache-probe-attempt","path":relative,
                "outcome":{"request_sha256":stored["request_sha256"],"result":"result.json","completion":"confirmed"}})
            );
            assert!(replay.stdout.is_empty() && !root.join(output).exists());
            assert_eq!(fs::read(attempt.join("result.json")).unwrap(), raw);
            assert_eq!(fs::read(&count).unwrap(), b"x");
        }
    }

    #[test]
    fn multi_probe_plan_handoff_requires_the_whole_sealed_attempt() {
        let (root, mut config) = fixture();
        let policy_path = root.path().join(".chrono-harness/retention.json");
        let mut policy = value(&policy_path);
        // Exercise a supported short accounting round, without changing any
        // size limits. Success must not depend on fitting the tree in one round.
        policy["max_millis_per_round"] = json!(1);
        fs::write(&policy_path, serde_json::to_vec(&policy).unwrap()).unwrap();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        for n in 0..6 {
            let id = format!("probe-{n}");
            config["inputs"][&id] = config["inputs"]["compiler"].clone();
            config["caches"]["project"]["compatibility_inputs"]
                .as_array_mut()
                .unwrap()
                .push(json!(id));
        }
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let output = ".chrono-harness/state/cache/multi-probe/plan.json";
        let first = invoke(root.path(), output);
        assert!(
            first.status.success(),
            "{}",
            String::from_utf8_lossy(&first.stderr)
        );
        assert_eq!(fs::read(&count).unwrap(), b"xxxxxxx");
        let plan: Value = serde_json::from_slice(&first.stdout).unwrap();
        let attempt = attempt_path(root.path(), output);
        let receipt = fs::read(attempt.join("result.json")).unwrap();
        let result = value(&attempt.join("result.json"));
        assert_eq!(result["terminal"], true);
        assert_eq!(result["error"], Value::Null);
        assert_eq!(result["plan"], plan);
        let state = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
        let status = state
            .producer_status("cache-probe-attempt", Some(relative))
            .unwrap();
        assert_eq!(status["records"][0]["phase"], "released", "{status}");
        let intent = value(&attempt.join("intent.json"));
        assert_eq!(intent["request"]["attempt"], relative);
        assert_eq!(intent["request"]["plan_output"], output);
        assert_eq!(intent["request"]["consumer"], "check.one");
        assert_eq!(intent["completion"], "unknown");
        assert!(intent["updated"].is_u64() && result["updated"].is_u64());
        let request = intent["request_sha256"].as_str().unwrap();
        assert_eq!(request.len(), 64);
        assert_eq!(result["request_sha256"], request);
        assert_eq!(
            status["records"][0]["outcome"],
            json!({
                "request_sha256": request, "completion":"confirmed", "result":"result.json"
            })
        );
        let mut originals = 0;
        for input in plan["inputs"].as_object().unwrap().values() {
            if input["declaration"]["kind"] != "command" {
                continue;
            }
            originals += 1;
            let original = input["original"]["path"].as_str().unwrap();
            let raw = fs::read(root.path().join(original)).unwrap();
            assert!(
                state
                    .published_tree_member(
                        "cache-probe-attempt",
                        relative,
                        original,
                        &hex::encode(Sha256::digest(&raw)),
                        raw.len() as u64
                    )
                    .unwrap()
            );
            let process: Value = serde_json::from_slice(&raw).unwrap();
            assert_eq!(process["exit_code"], 0);
            assert!(process["failure"].is_null());
            assert_eq!(process["owned_work_joined"], true);
            assert_eq!(input["original"]["attempt_id"], status["records"][0]["id"]);
            let invocation = value(&root.path().join(original).with_file_name("invocation.json"));
            assert_eq!(invocation["executable_sha256"], process["sha256"]);
            assert_eq!(invocation["command"]["program"], process["executable"]);
            assert_eq!(
                invocation["command"]["args"].as_array().unwrap(),
                &process["argv"].as_array().unwrap()[1..]
            );
            let launch = value(&root.path().join(original).with_file_name("launch.json"));
            for field in ["child_pid", "launcher_pid", "executable", "sha256"] {
                assert_eq!(launch[field], process[field], "{field}");
            }
        }
        assert_eq!(originals, 7);
        let replay = invoke(root.path(), output);
        assert!(
            replay.status.success(),
            "{}",
            String::from_utf8_lossy(&replay.stderr)
        );
        assert_eq!(replay.stdout, first.stdout);
        assert_eq!(fs::read(&count).unwrap(), b"xxxxxxx");
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), receipt);
    }

    #[test]
    fn failed_sealing_keeps_the_probe_error_original_and_recovery_root() {
        let (root, mut config) = fixture();
        let policy_path = root.path().join(".chrono-harness/retention.json");
        let mut policy = value(&policy_path);
        policy["max_manifest_nodes"] = json!(16);
        for limits in policy["terminal_limits"]
            .as_object_mut()
            .unwrap()
            .values_mut()
        {
            limits["max_count"] = json!(16);
        }
        fs::write(&policy_path, serde_json::to_vec(&policy).unwrap()).unwrap();
        let output = ".chrono-harness/state/cache/seal-error/plan.json";
        let attempt = attempt_path(root.path(), output);
        let count = root.path().join("invocations");
        probe_config(
            root.path(),
            &mut config,
            json!(["seal-failure", count, attempt.join("compiler")]),
        );
        let first = invoke(root.path(), output);
        assert_eq!(first.status.code(), Some(2));
        let error = String::from_utf8_lossy(&first.stderr);
        assert!(error.contains("exit 7"), "{error}");
        assert!(error.contains("tree identity manifest capacity"), "{error}");
        assert!(!root.path().join(output).exists());
        let receipt = fs::read(attempt.join("result.json")).unwrap();
        let result = value(&attempt.join("result.json"));
        assert_eq!(result["terminal"], true);
        assert!(result["plan"].is_null());
        assert!(result["error"].as_str().unwrap().contains("exit 7"));
        let process = value(&attempt.join("compiler/process.json"));
        assert_eq!(process["exit_code"], 7);
        assert_eq!(process["stderr"], "original probe failure\n");
        assert_eq!(process["owned_work_joined"], true);
        let state = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        let intent = value(&attempt.join("intent.json"));
        let original = state
            .rooted_original(
                "cache-probe-attempt",
                intent["consumer_role"].as_str().unwrap(),
            )
            .unwrap()
            .unwrap();
        assert_eq!(original.2, "sealing");
        state
            .maintain_originals(std::slice::from_ref(&original.0))
            .unwrap();
        let log = root.path().join("custody-requests.jsonl");
        let refused_id = root.path().join("reject-maintenance");
        let expected =
            json!({"operation":"inventory","fact":{"action":"maintain","ids":[original.0]}});
        fs::write(&log, b"").unwrap();
        fs::write(&refused_id, &original.0).unwrap();
        let refused = invoke(root.path(), output);
        assert_eq!(refused.status.code(), Some(2));
        assert_eq!(
            refused.stderr,
            format!("fixture maintenance refused for {}\n", original.0).as_bytes()
        );
        let trace = requests(&log);
        assert_eq!(trace.last(), Some(&expected));
        assert_eq!(
            trace
                .iter()
                .filter(|q| q["fact"]["action"] == "maintain")
                .count(),
            1
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), receipt);

        // A refusal for an unrelated ID does not block this attempt.
        fs::write(&refused_id, b"unrelated-attempt").unwrap();
        fs::write(&log, b"").unwrap();
        let replay = invoke(root.path(), output);
        assert_eq!(replay.status.code(), Some(2));
        let trace = requests(&log);
        let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
        assert_eq!(
            &trace[trace.len() - 2..],
            &[
                expected,
                json!({"operation":"inventory","fact":{
            "action":"status","producer":"cache-probe-attempt","path":relative}})
            ]
        );
        assert_eq!(
            replay.stderr,
            format!(
                "E_CACHE_ATTEMPT: original sealing unfinished; no redispatch; original {relative}\n"
            )
            .as_bytes()
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), receipt);
        assert!(
            state
                .rooted_original(
                    "cache-probe-attempt",
                    intent["consumer_role"].as_str().unwrap()
                )
                .unwrap()
                .is_some()
        );
    }

    #[test]
    fn plan_rejects_missing_changed_and_other_attempt_original_binding() {
        for field in ["path", "sha256", "attempt_id"] {
            let (root, mut config) = fixture();
            let count = root.path().join("invocations");
            probe_config(root.path(), &mut config, json!(["count", count]));
            let output = ".chrono-harness/state/cache/binding/plan.json";
            let run = invoke(root.path(), output);
            assert!(
                run.status.success(),
                "{}",
                String::from_utf8_lossy(&run.stderr)
            );
            let original: Value = serde_json::from_slice(&run.stdout).unwrap();
            for changed in [Value::Null, json!("another-attempt")] {
                let mut plan = original.clone();
                plan["inputs"]["compiler"]["original"][field] = changed;
                fs::write(root.path().join(output), serde_json::to_vec(&plan).unwrap()).unwrap();
                let rejected = seal(root.path(), output, None);
                assert!(!rejected.status.success());
                assert!(
                    String::from_utf8_lossy(&rejected.stderr).contains("E_CACHE_ATTEMPT"),
                    "{}",
                    String::from_utf8_lossy(&rejected.stderr)
                );
                assert_eq!(fs::read(&count).unwrap(), b"x");
            }
        }
    }

    #[test]
    fn resolve_spawn_and_nonzero_errors_preserve_distinct_original_facts() {
        for mode in ["resolve", "spawn", "exit"] {
            let (root, mut config) = fixture();
            probe_config(root.path(), &mut config, json!(["exit"]));
            if mode != "exit" {
                let executable = root.path().join("unlaunchable");
                if mode == "spawn" {
                    fs::write(&executable, b"not executable").unwrap();
                }
                config["inputs"]["compiler"]["command"]["program"] = json!(executable);
                fs::write(
                    root.path().join(".chrono-harness/cache.json"),
                    serde_json::to_vec(&config).unwrap(),
                )
                .unwrap();
            }
            let output = ".chrono-harness/state/cache/errors/plan.json";
            let run = invoke(root.path(), output);
            assert!(!run.status.success());
            let attempt = attempt_path(root.path(), output);
            assert!(attempt.join("intent.json").is_file());
            let result = value(&attempt.join("result.json"));
            if mode == "exit" {
                let process = value(&attempt.join("compiler/process.json"));
                assert_eq!(process["exit_code"], 7);
                assert_eq!(process["stderr"], "original probe failure\n");
                assert_eq!(result["terminal"], true);
            } else {
                let error = value(&attempt.join("compiler/error.json"));
                assert!(error["returned_task_identity"].is_null());
                assert!(error["terminal_result"].is_null());
                assert_eq!(error["engine_invoked"], mode == "spawn");
                assert_eq!(error["launch_original"].is_object(), mode == "spawn");
                assert_eq!(result["terminal"], mode == "resolve");
                assert!(!attempt.join("compiler/process.json").exists());
            }
            let repeated = invoke(root.path(), output);
            assert!(!repeated.status.success());
            assert_eq!(value(&attempt.join("result.json")), result);
        }
    }

    #[test]
    fn missing_adopted_probe_policy_refuses_dispatch() {
        for mode in ["absent", "limits"] {
            let (root, mut config) = fixture();
            let count = root.path().join("invocations");
            probe_config(root.path(), &mut config, json!(["count", count]));
            let path = root.path().join(".chrono-harness/retention.json");
            if mode == "absent" {
                fs::remove_file(path).unwrap();
            } else {
                let mut policy = value(&path);
                policy["terminal_limits"]
                    .as_object_mut()
                    .unwrap()
                    .remove("cache-probe-attempt");
                fs::write(path, serde_json::to_vec(&policy).unwrap()).unwrap();
            }
            let run = invoke(root.path(), ".chrono-harness/state/cache/policy/plan.json");
            assert!(!run.status.success());
            assert!(String::from_utf8_lossy(&run.stderr).contains("E_CACHE_ATTEMPT"));
            assert!(!count.exists());
        }
    }

    #[test]
    #[cfg(unix)]
    fn environment_error_is_not_dispatched_and_original_error_replays() {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["inputs"]["compiler"]["inherit"] = json!(["CACHE_TEST_INVALID_TEXT"]);
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let output = ".chrono-harness/state/cache/environment/plan.json";
        let run = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(plan_args(root.path(), output))
            .env("CACHE_TEST_INVALID_TEXT", OsString::from_vec(vec![255]))
            .output()
            .unwrap();
        assert!(!run.status.success());
        let attempt = attempt_path(root.path(), output);
        let error = value(&attempt.join("compiler/error.json"));
        assert_eq!(error["engine_invoked"], false);
        assert_eq!(error["completion"], "not-dispatched");
        assert_eq!(value(&attempt.join("result.json"))["terminal"], true);
        let replay = invoke(root.path(), output);
        assert!(!replay.status.success());
        assert!(String::from_utf8_lossy(&replay.stderr).contains(error["error"].as_str().unwrap()));
        assert!(!count.exists());
    }

    #[test]
    fn failed_original_reentry_finishes_interrupted_reference_release() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["exit", count]));
        let output = ".chrono-harness/state/cache/failed-reentry/plan.json";
        let first = invoke(root.path(), output);
        assert!(!first.status.success());
        let attempt = attempt_path(root.path(), output);
        let receipt = fs::read(attempt.join("result.json")).unwrap();
        assert_eq!(value(&attempt.join("result.json"))["terminal"], true);
        let intent = value(&attempt.join("intent.json"));
        let role = intent["consumer_role"].as_str().unwrap();
        let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
        let inventory = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        // Model the exact interruption boundary: the actual sealed failure
        // exists, but its existing plan-root release has not completed. Never
        // fabricate a terminal result or execute another probe to recover it.
        inventory
            .reference_paths(role, &[relative.to_owned()])
            .unwrap();
        inventory.maintain_at(u64::MAX).unwrap();
        assert!(
            attempt.is_dir(),
            "the pending recovery root protects its original"
        );
        let replay = invoke(root.path(), output);
        assert_eq!(replay.status.code(), first.status.code());
        assert_eq!(replay.stderr, first.stderr);
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), receipt);
        assert!(
            inventory
                .rooted_original("cache-probe-attempt", role)
                .unwrap()
                .is_none(),
            "replay must release the recovery root before physical cleanup"
        );
        let mut rounds = Vec::new();
        for _ in 0..19 {
            rounds.push(inventory.maintain_at(u64::MAX).unwrap());
        }
        assert!(
            !attempt.exists(),
            "replay must finish the same failed attempt's root release: {rounds:?}"
        );
    }

    #[test]
    fn shared_probe_observes_inherited_values_once_and_seal_rechecks_launch() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["caches"]["other"]["consumers"] = json!(["check.other", "check.one"]);
        config["caches"]["other"]["source_inputs"] = json!(["source"]);
        config["inputs"]["compiler"]["command"]["env"] = json!({"FIXED":"fixed"});
        config["inputs"]["compiler"]["inherit"] =
            json!(["CACHE_EMPTY", "CACHE_MISSING", "CACHE_PRIVATE"]);
        config["inputs"]["profile"] =
            json!({"kind":"environment","name":"CACHE_MISSING","presence":"absent"});
        fs::write(
            root.path().join(".chrono-harness/operations.json"),
            br#"{"build":["build.project","build.other"],"other":"build.other"}"#,
        )
        .unwrap();
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let output = ".chrono-harness/state/cache/shared/plan.json";
        let private = "selected-private-value";
        let run = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(plan_args(root.path(), output))
            .env("CACHE_EMPTY", "")
            .env_remove("CACHE_MISSING")
            .env("CACHE_PRIVATE", private)
            .output()
            .unwrap();
        assert!(run.status.success(), "{run:?}");
        assert!(!String::from_utf8_lossy(&run.stdout).contains(private));
        let plan: Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(plan["caches"].as_object().unwrap().len(), 2);
        assert_eq!(
            plan["inputs"]["profile"]["observation"],
            json!({"presence":"absent"})
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        let dir = attempt_path(root.path(), output).join("compiler");
        let env = json!({"FIXED":"fixed","CACHE_EMPTY":"","CACHE_PRIVATE":private});
        assert_eq!(value(&dir.join("invocation.json"))["command"]["env"], env);
        assert_eq!(value(&dir.join("process.json"))["environment"], env);
        let identity = |bytes: &[u8]| json!({"sha256":hex::encode(Sha256::digest(bytes)), "length":bytes.len()});
        assert_eq!(
            plan["inputs"]["compiler"]["observation"]["environment"],
            json!({"FIXED":identity(b"fixed"),"CACHE_EMPTY":identity(b""),"CACHE_PRIVATE":identity(private.as_bytes())})
        );
        let raw = fs::read(dir.join("process.json")).unwrap();
        assert_eq!(
            plan["inputs"]["compiler"]["original"]["sha256"],
            hex::encode(Sha256::digest(&raw))
        );
        let launch = dir.join("launch.json");
        let mut changed = value(&launch);
        changed["child_pid"] = json!(0);
        fs::write(&launch, serde_json::to_vec(&changed).unwrap()).unwrap();
        let rejected = seal(root.path(), output, None);
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("receipt differs from launch"),
            "{rejected:?}"
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        assert_eq!(fs::read(dir.join("process.json")).unwrap(), raw);
    }

    #[test]
    fn mismatched_launch_cannot_publish_a_plan_or_retry_a_successful_exit() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["inputs"]["compiler"]["command"]["env"] = json!({"CACHE_TEST_MISMATCH_LAUNCH":"1"});
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let output = ".chrono-harness/state/cache/mismatch/plan.json";
        let run = invoke(root.path(), output);
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        assert!(
            String::from_utf8_lossy(&run.stderr).contains("receipt differs from launch"),
            "{run:?}"
        );
        let attempt = attempt_path(root.path(), output);
        let process = value(&attempt.join("compiler/process.json"));
        assert_eq!(process["exit_code"], 0);
        assert!(process["child_pid"].as_u64().unwrap() > 0);
        assert_eq!(value(&attempt.join("compiler/launch.json"))["child_pid"], 0);
        let result = value(&attempt.join("result.json"));
        assert_eq!(result["terminal"], false);
        assert!(result["plan"].is_null());
        let repeated = invoke(root.path(), output);
        assert_eq!(repeated.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&repeated.stderr).contains("unknown"));
        assert!(!root.path().join(output).exists());
        assert_eq!(value(&attempt.join("result.json")), result);
        assert_eq!(fs::read(&count).unwrap(), b"x");
    }

    #[test]
    #[cfg(unix)]
    fn inherited_first_error_survives_error_receipt_conflict_and_stops_source_inputs() {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["inputs"]["source"] = config["inputs"]["compiler"].clone();
        config["inputs"]["compiler"]["inherit"] = json!(["CACHE_BAD_Z", "CACHE_BAD_A"]);
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let member = "compiler/error.json.writing";
        let conflict = root.path().join("occupied-members").join(member);
        fs::create_dir_all(conflict.parent().unwrap()).unwrap();
        fs::write(&conflict, b"preserve").unwrap();
        let output = ".chrono-harness/state/cache/first/plan.json";
        let run = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(plan_args(root.path(), output))
            .env("CACHE_BAD_A", OsString::from_vec(vec![254]))
            .env("CACHE_BAD_Z", OsString::from_vec(vec![255]))
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(2));
        let error = String::from_utf8_lossy(&run.stderr);
        assert!(
            error.contains("environment CACHE_BAD_Z") && !error.contains("environment CACHE_BAD_A"),
            "{error}"
        );
        assert!(error.contains("error publication:"), "{error}");
        let attempt = attempt_path(root.path(), output);
        assert_eq!(fs::read(attempt.join(member)).unwrap(), b"preserve");
        assert_eq!(value(&attempt.join("result.json"))["terminal"], true);
        for absent in ["compiler/invocation.json", "compiler/error.json", "source"] {
            assert!(!attempt.join(absent).exists(), "{absent}");
        }
        assert!(!count.exists() && !root.path().join(output).exists());
    }

    #[test]
    fn process_receipt_publication_failure_keeps_acquired_original_and_unknown() {
        let (root, mut config) = fixture();
        let output = ".chrono-harness/state/cache/receipt/plan.json";
        let attempt = attempt_path(root.path(), output);
        probe_config(
            root.path(),
            &mut config,
            json!(["receipt-conflict", attempt.join("compiler/process.json")]),
        );
        let run = invoke(root.path(), output);
        assert!(!run.status.success());
        assert!(String::from_utf8_lossy(&run.stderr).contains("original receipt publication"));
        let process = value(&attempt.join("compiler/process.json.writing"));
        assert_eq!(process["exit_code"], 0);
        assert_eq!(process["stdout"], "original observed output\n");
        assert_eq!(process["owned_work_joined"], true);
        assert_eq!(value(&attempt.join("result.json"))["terminal"], false);
        let replay = invoke(root.path(), output);
        assert!(!replay.status.success());
        assert!(String::from_utf8_lossy(&replay.stderr).contains("unknown"));
        let inventory = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        inventory.maintain_at(u64::MAX).unwrap();
        assert!(attempt.join("compiler/process.json.writing").is_file());
    }

    #[test]
    fn custody_walk_deduplicates_only_adjacent_equals_and_stops_on_the_exact_error() {
        use super::policy::{check_attempt, visit_attempts};
        use std::cell::RefCell;
        let paths = ["a", "a", "a-1", "a-1", "b"];
        for release in [false, true] {
            for fail in ["", "membership", "binding", "owner", "read", "release"] {
                let trace = RefCell::new(Vec::new());
                let observed = visit_attempts(&paths, release, |path, final_consumer| {
                    assert_eq!(final_consumer, release);
                    let stage = |name: &str| {
                        trace.borrow_mut().push(format!("{path}/{name}"));
                        if path == "a-1" && name == fail {
                            Err(format!("first {name}/λ\0"))
                        } else {
                            Ok(())
                        }
                    };
                    check_attempt(
                        path != "a-1" || fail != "binding",
                        true,
                        stage("membership").map(|()| true),
                        final_consumer,
                        || stage("owner").map(|()| Some(path.to_string())),
                        |id| {
                            assert_eq!(id, path);
                            stage("read").map(|()| 17u8)
                        },
                        |lease| {
                            assert_eq!(lease, 17);
                            stage("release")
                        },
                    )
                });
                let mut expected = Vec::new();
                let mut error = None;
                'walk: for path in ["a", "a-1", "b"] {
                    for step in ["membership", "owner", "read", "release"] {
                        if step == "release" && !release {
                            continue;
                        }
                        expected.push(format!("{path}/{step}"));
                        if path == "a-1" && fail == "binding" {
                            error = Some("E_CACHE_ATTEMPT: original plan publication differs or is unfinished".to_owned());
                            break 'walk;
                        }
                        if path == "a-1" && fail == step {
                            error = Some(format!("first {step}/λ\0"));
                            break 'walk;
                        }
                    }
                }
                assert_eq!(observed.err(), error);
                assert_eq!(trace.into_inner(), expected);
            }
        }
    }

    #[test]
    fn rejected_dependency_handoff_keeps_every_original_and_final_seal_releases_once() {
        let (root, mut config) = fixture();
        mock_git(root.path());
        config["require_primary_checkout"] = json!(true);
        config["recover_failed_restores"] = json!(true);
        config["recover_unconfirmed_restores"] = json!(true);
        config["caches"]["project"]["verify_contents"] = json!(true);
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["inputs"]["source"] = config["inputs"]["compiler"].clone();
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();

        let output = ".chrono-harness/state/restore/plan.json";
        let log = root.path().join("custody-requests.jsonl");
        fs::write(&log, b"").unwrap();
        let refusal = root.path().join("reject-dependencies");
        fs::write(&refusal, b"reject").unwrap();
        let blocked = invoke(root.path(), output);
        assert_eq!(blocked.status.code(), Some(2), "{blocked:?}");
        assert!(blocked.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&blocked.stderr).contains("fixture dependency binding refused"),
            "{blocked:?}"
        );
        let attempt = attempt_path(root.path(), output);
        let relative = attempt.strip_prefix(root.path()).unwrap().to_str().unwrap();
        let receipt = fs::read(attempt.join("result.json")).unwrap();
        let raw = fs::read(root.path().join(output)).unwrap();
        let plan: Value = serde_json::from_slice(&raw).unwrap();
        let inventory = root.path().join("mock-custody.json");
        let role = value(&inventory)[relative]["role"].clone();
        assert!(role.as_str().unwrap().starts_with("cache-plan:"));
        assert!(value(&inventory)[output]["dependencies"].is_null());
        let plan_id = value(&inventory)[output]["id"].as_str().unwrap().to_owned();
        let paths = ["compiler", "source"].map(|input| format!("{relative}/{input}/process.json"));
        assert_eq!(fs::read(&count).unwrap(), b"xx");
        fs::rename(&refusal, root.path().join("rejected-dependencies")).unwrap();
        let replay = invoke(root.path(), output);
        assert!(replay.status.success(), "{replay:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&replay.stdout).unwrap(),
            plan
        );
        assert_eq!(fs::read(root.path().join(output)).unwrap(), raw);
        assert_eq!(fs::read(attempt.join("result.json")).unwrap(), receipt);
        fs::create_dir_all(root.path().join("out/project")).unwrap();
        fs::write(root.path().join("out/project/object"), b"mock producer").unwrap();
        let completed = seal(root.path(), output, None);
        assert!(completed.status.success(), "{completed:?}");
        assert_eq!(fs::read(&count).unwrap(), b"xx");
        assert!(value(&inventory)[relative]["role"].is_null());

        let published = json!({"action":"published","path":output,
            "sha256":hex::encode(Sha256::digest(&raw)),"length":raw.len()});
        let mut events = Vec::new();
        for line in fs::read_to_string(log).unwrap().lines() {
            let q: Value = serde_json::from_str(line).unwrap();
            let fact = &q["fact"];
            if q["operation"] == "dependencies" {
                assert_eq!(q["path"], output);
                assert_eq!(q["originals"], json!(paths));
                events.push("bind");
            } else if fact["action"] == "published" && fact["path"] == output {
                assert_eq!(fact, &published);
                events.push("published");
            } else if fact["action"] == "release-role" {
                if fact["role"] == role {
                    events.push("release attempt");
                } else {
                    assert_eq!(
                        fact["role"],
                        format!("consumer:publication-recheck:{plan_id}")
                    );
                    events.push("release plan");
                }
            } else if fact["action"] == "member"
                && fact["member"] == format!("{relative}/result.json")
            {
                events.push("result");
            }
        }
        // The retry reads back the retained result before validating the two
        // process originals for publication. Both belong to the same attempt.
        assert_eq!(
            events,
            [
                "result",
                "published",
                "bind",
                "result",
                "result",
                "published",
                "bind",
                "result",
                "published",
                "release plan",
                "result",
                "release attempt"
            ]
        );
    }

    #[test]
    fn seal_rebuild_precedes_custody_and_the_first_bad_launch_stops_the_walk() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        config["inputs"]["source"] = config["inputs"]["compiler"].clone();
        fs::write(
            root.path().join(".chrono-harness/cache.json"),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let output = ".chrono-harness/state/cache/validation/plan.json";
        let first = invoke(root.path(), output);
        assert!(first.status.success(), "{first:?}");
        let attempt = attempt_path(root.path(), output);
        let launch = attempt.join("compiler/launch.json");
        let mut mismatched = value(&launch);
        mismatched["child_pid"] = json!(0);
        fs::write(&launch, serde_json::to_vec(&mismatched).unwrap()).unwrap();
        // A later, independent IO failure must not win or cause a release.
        fs::rename(
            attempt.join("source/process.json"),
            attempt.join("source/saved.json"),
        )
        .unwrap();
        let log = root.path().join("custody-requests.jsonl");
        fs::write(&log, b"").unwrap();
        let file = root.path().join(output);
        let raw = fs::read(&file).unwrap();
        let plan: Value = serde_json::from_slice(&raw).unwrap();
        for (key, error) in [
            ("consumer", "consumer missing"),
            (
                "execution",
                "plan differs from current registration or host",
            ),
        ] {
            let mut changed = plan.clone();
            changed[key] = Value::Null;
            fs::write(&file, serde_json::to_vec(&changed).unwrap()).unwrap();
            let rejected = seal(root.path(), output, None);
            assert_eq!(rejected.status.code(), Some(2));
            assert!(
                String::from_utf8_lossy(&rejected.stderr).contains(error),
                "{rejected:?}"
            );
        }
        assert!(
            !fs::read_to_string(&log)
                .unwrap()
                .contains("validate-launch")
        );
        fs::write(&file, raw).unwrap();
        let rejected = seal(root.path(), output, None);
        assert_eq!(rejected.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains("receipt differs from launch"),
            "{rejected:?}"
        );
        let trace = fs::read_to_string(&log).unwrap();
        assert_eq!(trace.matches("validate-launch").count(), 1);
        assert!(!trace.contains("release-role"));
        assert_eq!(fs::read(&count).unwrap(), b"xx");
        assert!(
            !root
                .path()
                .join(".chrono-harness/state/cache/validation/seal.json")
                .exists()
        );
    }

    #[test]
    fn plan_handoff_failure_reuses_original_attempt_and_independent_keys_match() {
        let (root, mut config) = fixture();
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        let output = ".chrono-harness/state/cache/handoff/plan.json";
        let target = root.path().join(output);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(&target, b"conflicting publication").unwrap();
        let first = invoke(root.path(), output);
        assert!(!first.status.success());
        assert!(
            String::from_utf8_lossy(&first.stderr).contains("addressed original bytes mismatch")
        );
        let result = value(&attempt_path(root.path(), output).join("result.json"));
        assert_eq!(result["terminal"], true);
        assert!(result["plan"].is_object());
        fs::remove_file(target).unwrap(); // fixture owns the rejected destination
        let repaired = invoke(root.path(), output);
        assert!(
            repaired.status.success(),
            "{}",
            String::from_utf8_lossy(&repaired.stderr)
        );
        assert_eq!(fs::read(&count).unwrap(), b"x");
        let second = invoke(
            root.path(),
            ".chrono-harness/state/cache/independent/plan.json",
        );
        assert!(
            second.status.success(),
            "{}",
            String::from_utf8_lossy(&second.stderr)
        );
        let first: Value = serde_json::from_slice(&repaired.stdout).unwrap();
        let second: Value = serde_json::from_slice(&second.stdout).unwrap();
        assert_eq!(first["caches"], second["caches"]);
        assert_ne!(
            first["inputs"]["compiler"]["original"],
            second["inputs"]["compiler"]["original"]
        );
    }

    #[cfg(unix)]
    struct Owner(Option<std::thread::JoinHandle<std::io::Result<std::process::Output>>>);
    #[cfg(unix)]
    impl Drop for Owner {
        fn drop(&mut self) {
            if let Some(task) = self.0.take() {
                let _ = task.join();
            }
        }
    }
    #[cfg(unix)]
    impl Owner {
        fn join(mut self) -> std::process::Output {
            self.0.take().unwrap().join().unwrap().unwrap()
        }
    }

    #[cfg(unix)]
    fn present(path: &Path) {
        use std::os::fd::AsRawFd;
        let directory = fs::File::open(path.parent().unwrap()).unwrap();
        #[cfg(target_os = "macos")]
        unsafe {
            let queue = libc::kqueue();
            assert!(queue >= 0);
            let change = libc::kevent {
                ident: directory.as_raw_fd() as _,
                filter: libc::EVFILT_VNODE,
                flags: libc::EV_ADD | libc::EV_CLEAR,
                fflags: libc::NOTE_WRITE,
                data: 0,
                udata: std::ptr::null_mut(),
            };
            assert_eq!(
                libc::kevent(queue, &change, 1, std::ptr::null_mut(), 0, std::ptr::null()),
                0
            );
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while !path.exists() {
                let remaining = deadline
                    .checked_duration_since(std::time::Instant::now())
                    .unwrap();
                let timeout = libc::timespec {
                    tv_sec: remaining.as_secs() as _,
                    tv_nsec: remaining.subsec_nanos() as _,
                };
                let mut event = std::mem::zeroed();
                assert_eq!(
                    libc::kevent(queue, std::ptr::null(), 0, &mut event, 1, &timeout),
                    1
                );
            }
            libc::close(queue);
        }
        #[cfg(target_os = "linux")]
        unsafe {
            use std::os::unix::ffi::OsStrExt;
            let queue = libc::inotify_init1(libc::IN_CLOEXEC);
            assert!(queue >= 0);
            let name =
                std::ffi::CString::new(path.parent().unwrap().as_os_str().as_bytes()).unwrap();
            assert!(
                libc::inotify_add_watch(queue, name.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO)
                    >= 0
            );
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while !path.exists() {
                let remaining = deadline
                    .checked_duration_since(std::time::Instant::now())
                    .unwrap();
                let mut event = libc::pollfd {
                    fd: queue,
                    events: libc::POLLIN,
                    revents: 0,
                };
                assert_eq!(libc::poll(&mut event, 1, remaining.as_millis() as _), 1);
                let mut bytes = [0u8; 4096];
                assert!(libc::read(queue, bytes.as_mut_ptr().cast(), bytes.len()) > 0);
            }
            libc::close(queue);
        }
    }

    // Synchronize on acquired file bytes with one native blocking filesystem event.
    // This is a fixture acquisition barrier, not a production completion watcher.
    #[cfg(unix)]
    fn acquired(path: &Path, expected: &[u8]) {
        #[cfg(target_os = "macos")]
        unsafe {
            use std::os::fd::AsRawFd;
            let file = fs::File::open(path).unwrap();
            let queue = libc::kqueue();
            assert!(queue >= 0);
            let change = libc::kevent {
                ident: file.as_raw_fd() as _,
                filter: libc::EVFILT_VNODE,
                flags: libc::EV_ADD | libc::EV_CLEAR,
                fflags: libc::NOTE_WRITE,
                data: 0,
                udata: std::ptr::null_mut(),
            };
            assert_eq!(
                libc::kevent(queue, &change, 1, std::ptr::null_mut(), 0, std::ptr::null()),
                0
            );
            if fs::read(path).unwrap() != expected {
                let mut event = std::mem::zeroed();
                let timeout = libc::timespec {
                    tv_sec: 5,
                    tv_nsec: 0,
                };
                assert_eq!(
                    libc::kevent(queue, std::ptr::null(), 0, &mut event, 1, &timeout),
                    1
                );
            }
            libc::close(queue);
        }
        #[cfg(target_os = "linux")]
        unsafe {
            use std::os::unix::ffi::OsStrExt;
            let queue = libc::inotify_init1(libc::IN_CLOEXEC);
            assert!(queue >= 0);
            let name = std::ffi::CString::new(path.as_os_str().as_bytes()).unwrap();
            assert!(libc::inotify_add_watch(queue, name.as_ptr(), libc::IN_MODIFY) >= 0);
            if fs::read(path).unwrap() != expected {
                let mut event = libc::pollfd {
                    fd: queue,
                    events: libc::POLLIN,
                    revents: 0,
                };
                assert_eq!(libc::poll(&mut event, 1, 5000), 1);
            }
            libc::close(queue);
        }
        assert_eq!(fs::read(path).unwrap(), expected);
    }

    #[cfg(unix)]
    fn interrupted_live_attempt(while_live: impl FnOnce(&Path, &mut Value, &str)) {
        use std::{
            io::{Read, Write},
            os::unix::net::{UnixListener, UnixStream},
        };
        let (root, mut config) = fixture();
        let socket_directory = tempfile::tempdir_in("/tmp").unwrap();
        // Reuse the CLI's bounded adopted log sink for actual phase observations.
        fs::write(
            root.path().join(".chrono-harness/logging.json"),
            serde_json::to_vec(&json!({
                "schema":"chrono-runtime-logging/v1", "level":"debug",
                "directory":".chrono-harness/state/cache-stage-logs/",
                "max_bytes":1048576, "max_files":2, "stderr":false
            }))
            .unwrap(),
        )
        .unwrap();
        let socket = socket_directory.path().join("ready.sock");
        // Keep the native socket address within sockaddr_un on macOS.
        let listener = UnixListener::bind(&socket).unwrap();
        probe_config(root.path(), &mut config, json!(["live", socket]));
        let output = ".chrono-harness/state/cache/live/plan.json";
        let args = plan_args(root.path(), output);
        let actual_root = root.path().to_owned();
        let notify_socket = socket.clone();
        let began = std::time::Instant::now();
        let mut stages = Vec::new();
        use std::os::unix::process::ExitStatusExt;
        let child = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .current_dir(&actual_root)
            .env_clear()
            .args(&args)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let business_pid = child.id();
        let owner = Owner(Some(std::thread::spawn(move || {
            let result = child.wait_with_output();
            // Use the same native channel for early completion. Its bounded
            // notification cannot block while the caller joins the original.
            if let Ok(mut terminal) = UnixStream::connect(notify_socket) {
                let _ = terminal.write_all(b"ended");
            }
            result
        })));
        let (mut connection, _) = listener.accept().unwrap();
        connection
            .set_read_timeout(Some(std::time::Duration::from_secs(5)))
            .unwrap();
        let mut ready = [0; 5];
        connection.read_exact(&mut ready).unwrap();
        if &ready != b"ready" {
            panic!("process completed before handshake: {:?}", owner.join());
        }
        stages.push(("ready", began.elapsed()));
        let attempt = attempt_path(root.path(), output);
        let intent = value(&attempt.join("compiler/intent.json"));
        assert!(intent["task_identity"].is_null());
        present(&attempt.join("compiler/launch.json"));
        let launch = value(&attempt.join("compiler/launch.json"));
        assert!(launch["child_pid"].as_u64().unwrap() > 0);
        acquired(&attempt.join("compiler/stdout"), b"live stdout");
        acquired(&attempt.join("compiler/stderr"), b"live stderr");
        assert!(!attempt.join("compiler/process.json").exists());
        stages.push(("originals acquired", began.elapsed()));
        while_live(root.path(), &mut config, output);
        stages.push(("while_live returned", began.elapsed()));
        let inventory = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        stages.push(("maintenance adopted", began.elapsed()));
        let maintenance = inventory.maintain_at(u64::MAX).unwrap();
        stages.push(("maintenance returned", began.elapsed()));
        assert!(attempt.join("compiler/stdout").is_file());
        let signalled = unsafe { libc::kill(business_pid as _, libc::SIGKILL) };
        let signal_error = (signalled != 0).then(std::io::Error::last_os_error);
        let released = connection.write_all(b"x");
        let result = owner.join();
        stages.push(("original joined", began.elapsed()));
        eprintln!(
            "live interruption stages (wall elapsed from original dispatch): {stages:?}; \
             maintenance: {maintenance}; signal: {signal_error:?}; release: {released:?}; \
             original exit: {}, signal: {:?}, failure: {:?}; stdout: {}; stderr: {}",
            result.status.code().unwrap_or(-1),
            result.status.signal(),
            result.status.code(),
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
        );
        let mut logs = fs::read_dir(root.path().join(".chrono-harness/state/cache-stage-logs"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect::<Vec<_>>();
        logs.sort();
        for log in logs {
            eprintln!(
                "cache live phase log {}: {}",
                log.display(),
                String::from_utf8_lossy(&fs::read(&log).unwrap())
            );
        }
        assert_eq!(
            signalled,
            0,
            "signal: {signal_error:?}; original exit: {}, signal: {:?}, failure: {:?}",
            result.status.code().unwrap_or(-1),
            result.status.signal(),
            result.status.code()
        );
        released.unwrap();
        assert_eq!(result.status.signal(), Some(libc::SIGKILL));
        assert!(!attempt.join("result.json").exists());
        let after = invoke(root.path(), output);
        assert!(!after.status.success());
        assert!(String::from_utf8_lossy(&after.stderr).contains("no redispatch"));
        inventory.maintain_at(u64::MAX).unwrap();
        assert_eq!(
            fs::read(attempt.join("compiler/stdout")).unwrap(),
            b"live stdout"
        );
    }

    #[test]
    #[cfg(unix)]
    fn live_originals_survive_launcher_interruption_without_redispatch() {
        interrupted_live_attempt(|root, _, output| {
            let repeated = invoke(root, output);
            assert!(!repeated.status.success());
            assert!(String::from_utf8_lossy(&repeated.stderr).contains("unknown"));
        });
    }

    #[test]
    #[cfg(unix)]
    fn independent_address_makes_progress_while_original_is_live() {
        interrupted_live_attempt(|root, config, _| {
            let original_config = config.clone();
            let count = root.join("independent-invocations");
            probe_config(root, config, json!(["count", count]));
            let began = std::time::Instant::now();
            let independent = invoke(
                root,
                ".chrono-harness/state/cache/independent-live/plan.json",
            );
            eprintln!(
                "independent plan wall elapsed: {:?}; status: {}; stdout: {}; stderr: {}",
                began.elapsed(),
                independent.status,
                String::from_utf8_lossy(&independent.stdout),
                String::from_utf8_lossy(&independent.stderr),
            );
            assert!(
                independent.status.success(),
                "{}",
                String::from_utf8_lossy(&independent.stderr)
            );
            assert_eq!(fs::read(&count).unwrap(), b"x");
            fs::write(
                root.join(".chrono-harness/cache.json"),
                serde_json::to_vec(&original_config).unwrap(),
            )
            .unwrap();
        });
    }

    #[test]
    fn unregistered_plan_handoff_failure_keeps_the_original_attempt_root() {
        let (root, mut config) = fixture();
        mock_git(root.path());
        config["require_primary_checkout"] = json!(true);
        config["recover_failed_restores"] = json!(true);
        config["recover_unconfirmed_restores"] = json!(true);
        config["caches"]["project"]["verify_contents"] = json!(true);
        let count = root.path().join("invocations");
        probe_config(root.path(), &mut config, json!(["count", count]));
        let output = ".chrono-harness/state/restore/plan.json";
        let mut args = plan_args(root.path(), output);
        args.truncate(args.len() - 2); // stdout-only API/CLI has no plan publisher
        let run = Command::new(env!("CARGO_BIN_EXE_chrono-cache-test-cli"))
            .args(args)
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        let plan: Value = serde_json::from_slice(&run.stdout).unwrap();
        let original = Path::new(
            plan["inputs"]["compiler"]["original"]["path"]
                .as_str()
                .unwrap(),
        );
        let attempt = original
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_str()
            .unwrap();
        fs::create_dir_all(root.path().join(output).parent().unwrap()).unwrap();
        fs::write(root.path().join(output), &run.stdout).unwrap();
        fs::create_dir_all(root.path().join("out/project")).unwrap();
        fs::write(
            root.path().join("out/project/object"),
            b"mock producer output",
        )
        .unwrap();
        let completed = seal(root.path(), output, None);
        assert!(!completed.status.success());
        assert!(
            String::from_utf8_lossy(&completed.stderr)
                .contains("consumer plan publication not bound"),
            "{}",
            String::from_utf8_lossy(&completed.stderr)
        );
        let inventory = crate::cache_host::mock_inventory::Inventory::adopted(root.path())
            .unwrap()
            .unwrap();
        let role = format!(
            "cache-plan:{}",
            hex::encode(Sha256::digest(attempt.as_bytes()))
        );
        assert!(
            inventory
                .rooted_original("cache-probe-attempt", &role)
                .unwrap()
                .is_some(),
            "a failed consumer handoff must retain the attempt's recovery obligation"
        );
        inventory.maintain_at(u64::MAX).unwrap();
        assert!(root.path().join(attempt).is_dir());
        assert_eq!(fs::read(count).unwrap(), b"x");
    }
}
