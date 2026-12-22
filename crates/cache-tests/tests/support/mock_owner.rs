//! The cache test drives a deterministic custodian and an explicitly selected Rust probe.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the selected member gets a competing writer. A failed injection
/// must not silently turn the conflict case into an ordinary reservation.
pub fn reserve_member<T, E, F: FnOnce(&T) -> Result<(), E>>(target: T, occupied: bool, create: F)
    -> (reply: Result<T, E>)
    requires occupied ==> create.requires((&target,)),
    ensures if !occupied { reply == Ok::<T, E>(target) } else {
        exists|placed: Result<(), E>| #[trigger] create.ensures((&target,), placed)
            && match placed {
                Err(e) => reply == Err::<T, E>(e),
                Ok(()) => reply == Ok::<T, E>(target),
            }
    },
{
    if occupied { create(&target)?; }
    Ok(target)
}
}

#[cfg(not(verus_keep_ghost))]
mod mock_inventory;
#[cfg(not(verus_keep_ghost))]
use mock_inventory::{Inventory, hash, member_bytes};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{self, BufRead, Write},
    path::{Path, PathBuf},
    process::Command,
};

#[cfg(not(verus_keep_ghost))]
type Reply = Result<Value, String>;
#[cfg(not(verus_keep_ghost))]
fn text<'a>(q: &'a Value, key: &str) -> Result<&'a str, String> {
    q[key]
        .as_str()
        .ok_or_else(|| format!("missing fixture field {key}"))
}
#[cfg(not(verus_keep_ghost))]
fn length(q: &Value, key: &str) -> Result<u64, String> {
    q[key]
        .as_u64()
        .ok_or_else(|| format!("missing fixture integer {key}"))
}
#[cfg(not(verus_keep_ghost))]
fn fact(i: &Inventory, q: &Value) -> Reply {
    let path = q["path"].as_str().unwrap_or("");
    let producer = q["producer"].as_str().unwrap_or("");
    let policy: Value = serde_json::from_slice(
        &fs::read(i.root.join(".chrono-harness/retention.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    match text(q, "action")? {
        "adoption" if i.root.join("decline-adoption").is_file() => Ok(Value::Null),
        "adoption" if i.root.join("reject-adoption").is_file() => {
            Err("fixture adoption refused".into())
        }
        "adoption" => Ok(
            json!({"cache-probe-attempt":policy["terminal_limits"]["cache-probe-attempt"].is_object(),"cache-plan":policy["terminal_limits"]["cache-plan"].is_object()}),
        ),
        "rooted" => Ok(json!(i.rooted_original(producer, text(q, "role")?)?)),
        "enrolled" => i.update(|r| Ok(json!(r.contains_key(path)))),
        "status" => i.producer_status(producer, Some(path)),
        "maintain" => {
            let ids: Vec<String> =
                serde_json::from_value(q["ids"].clone()).map_err(|e| e.to_string())?;
            i.maintain_originals(&ids)
        }
        "resume-sealed" if i.root.join("interrupt-seal").is_file() => {
            Err("fixture resume refused".into())
        }
        "resume-sealed" => {
            i.seal(path, &q["outcome"])?;
            Ok(json!(true))
        }
        "published" => i.update(|rows| {
            Ok(json!(
                rows.get(path).is_some_and(|r| r["sha256"] == q["sha256"])
                    && member_bytes(&i.root, path, text(q, "sha256")?, length(q, "length")?)
            ))
        }),
        "member" => Ok(json!(i.published_tree_member(
            producer,
            path,
            text(q, "member")?,
            text(q, "sha256")?,
            length(q, "length")?
        )?)),
        "consume" => i.update(|r| {
            if r.values().any(|v| v["id"] == q["id"]) {
                Ok(Value::Null)
            } else {
                Err("missing mock reader".into())
            }
        }),
        "release-role" => {
            i.reference_paths(text(q, "role")?, &[])?;
            Ok(Value::Null)
        }
        "final-original" => {
            if !policy["producers"][producer]
                .as_array()
                .is_some_and(|paths| {
                    paths
                        .iter()
                        .any(|p| p.as_str().is_some_and(|prefix| path.starts_with(prefix)))
                })
            {
                return Ok(json!(false));
            }
            let data = text(q, "text")?.as_bytes();
            let actual = i.root.join(path);
            if actual.exists() && fs::read(&actual).map_err(|e| e.to_string())? != data {
                return Err("addressed original bytes mismatch".into());
            }
            fs::write(&actual, data).map_err(|e| e.to_string())?;
            i.update(|r|{r.entry(path.to_owned()).or_insert_with(||json!({"id":hash(path.as_bytes()),"producer":producer,"phase":"released","sha256":hash(data)}));Ok(json!(true))})
        }
        other => Err(format!("unknown fixture fact {other}")),
    }
}
#[cfg(not(verus_keep_ghost))]
fn execute(root: &Path, q: &Value) -> Reply {
    use std::os::unix::process::ExitStatusExt;
    let command = &q["command"];
    let program = text(command, "program")?;
    let args = command["args"]
        .as_array()
        .ok_or("missing fixture args")?
        .iter()
        .map(|x| x.as_str().ok_or("fixture arg"))
        .collect::<Result<Vec<_>, _>>()?;
    let env = command["env"]
        .as_object()
        .ok_or("missing fixture environment")?;
    let dir = root.join(text(q, "path")?).join(text(q, "member")?);
    let stdout = dir.join("stdout");
    let stderr = dir.join("stderr");
    let mut child = Command::new(program)
        .args(&args)
        .env_clear()
        .envs(env.iter().map(|(k, v)| (k, v.as_str().unwrap())))
        .current_dir(root)
        .stdin(std::process::Stdio::null())
        .stdout(fs::File::create(&stdout).map_err(|e| e.to_string())?)
        .stderr(fs::File::create(&stderr).map_err(|e| e.to_string())?)
        .spawn()
        .map_err(|e| e.to_string())?;
    let child_pid = child.id();
    let launcher_pid = std::process::id();
    // Publish a conflicting launch before the response, without racing the child.
    let launch_pid = if env.contains_key("CACHE_TEST_MISMATCH_LAUNCH") {
        0
    } else {
        child_pid
    };
    let launch = json!({"schema":"chrono-process-launch/v1","launcher_pid":launcher_pid,"child_pid":launch_pid,"executable":program,"sha256":q["expected_sha256"]});
    let staged = dir.join("launch.json.writing");
    fs::write(&staged, serde_json::to_vec(&launch).unwrap()).map_err(|e| e.to_string())?;
    fs::rename(staged, dir.join("launch.json")).map_err(|e| e.to_string())?;
    // These two programmed replies exercise the declared limit and timeout contract.
    let sleep = args.first() == Some(&"sleep");
    if sleep {
        child.kill().map_err(|e| e.to_string())?;
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    let mut stdout = fs::read(stdout).map_err(|e| e.to_string())?;
    let stderr = fs::read(stderr).map_err(|e| e.to_string())?;
    let limit = length(command, "output_limit_bytes")? as usize;
    let failure = if sleep {
        Some("process timed out")
    } else if stdout.len() > limit {
        stdout.truncate(limit);
        Some("process output limit exceeded")
    } else {
        None
    };
    let mut argv = vec![program];
    argv.extend(args);
    Ok(
        json!({"argv":argv,"cwd":root,"environment":env,"executable":program,"sha256":q["expected_sha256"],"exit_code":status.code().unwrap_or(-1),"exit_signal":status.signal(),"owned_work_joined":true,"failure":failure,
              "stdout":String::from_utf8_lossy(&stdout),"stderr":String::from_utf8_lossy(&stderr),"stdout_sha256":hash(&stdout),"stderr_sha256":hash(&stderr),"stdout_bytes":stdout,"stderr_bytes":stderr,"child_pid":child_pid,"launcher_pid":launcher_pid}),
    )
}
#[cfg(not(verus_keep_ghost))]
fn answer(i: &Inventory, q: Value) -> Reply {
    let path = q["path"].as_str().unwrap_or("");
    match text(&q, "operation")? {
        "inventory" => fact(i, &q["fact"]),
        "begin-directory" => {
            fs::create_dir(i.root.join(path)).map_err(|e| e.to_string())?;
            let id = format!("mock-{}-{}", std::process::id(), hash(path.as_bytes()));
            i.update(|r|{r.insert(path.into(),json!({"id":id,"producer":q["producer"],"role":q["reference"],"phase":"publishing","outcome":q["intent"]}));Ok(json!({"adopted":true,"id":id}))})
        }
        "create-directory-member" => {
            fs::create_dir(i.root.join(path).join(text(&q, "name")?)).map_err(|e| e.to_string())?;
            Ok(Value::Null)
        }
        "reserve-directory-file" => {
            let name = text(&q, "name")?;
            let target = i.root.join(path).join(name);
            // Model a competing writer winning after the directory was admitted.
            let occupied = i.root.join("occupied-members").join(name);
            let target = reserve_member(target, occupied.is_file(), |member| {
                fs::hard_link(occupied, member).map_err(|e| e.to_string())
            })?;
            Ok(json!(target))
        }
        "execute-retained" => execute(&i.root, &q),
        "validate-launch" => {
            let receipt = i.root.join(text(&q["original"], "path")?);
            let raw = fs::read(&receipt).map_err(|e| e.to_string())?;
            if hash(&raw) != q["original"]["sha256"] {
                return Err("changed process original".into());
            }
            let process: Value = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
            let launch: Value = serde_json::from_slice(
                &fs::read(receipt.with_file_name("launch.json")).map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())?;
            if process["child_pid"] != launch["child_pid"]
                || process["launcher_pid"] != launch["launcher_pid"]
            {
                return Err("receipt differs from launch".into());
            }
            // Recovery has checked for old results by the time it validates
            // the launch. Give a competing writer the selected slot now.
            for name in ["recovery-intent.json", "recovery.json"] {
                let occupied = i.root.join("occupied-members").join(name);
                let target = i.root.join(".chrono-harness/state/restore").join(name);
                reserve_member(target, occupied.is_file(), |member| {
                    fs::hard_link(occupied, member).map_err(|e| e.to_string())
                })?;
            }
            Ok(Value::Null)
        }
        "seal-directory" if i.root.join("interrupt-seal").is_file() => {
            Err("fixture publication interrupted".into())
        }
        "seal-directory" => {
            i.seal(path, &q["outcome"])?;
            Ok(Value::Null)
        }
        "dependencies" if i.root.join("reject-dependencies").is_file() => {
            Err("fixture dependency binding refused".into())
        }
        "dependencies" => i.update(|r| {
            let dependencies = q["originals"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|p| {
                    let member = Path::new(p.as_str()?);
                    r.iter()
                        .find(|(path, _)| member.starts_with(path.as_str()))
                        .map(|(_, row)| row["id"].clone())
                })
                .collect::<Vec<_>>();
            if let Some(row) = r.get_mut(path) {
                row["dependencies"] = json!(dependencies);
            }
            Ok(Value::Null)
        }),
        "read-original" => {
            let reference = &q["original"];
            let raw = fs::read(i.root.join(text(reference, "path")?)).map_err(|e| e.to_string())?;
            if hash(&raw) != reference["sha256"] {
                return Err("original digest differs".into());
            }
            String::from_utf8(raw)
                .map(Value::String)
                .map_err(|e| e.to_string())
        }
        other => Err(format!("unhandled fixture request {other}")),
    }
}
#[cfg(not(verus_keep_ghost))]
fn diagnostics(root: &Path) {
    // A controlled CLI peer records the exact request and waits for EOF.
    // The normal live-attempt fixture below still streams each event as it arrives.
    if let Ok(mode) = std::env::var("CACHE_DIAGNOSTIC_PEER") {
        use std::io::Read;
        let args: Vec<_> = std::env::args().skip(1).collect();
        let ready = match mode.as_str() {
            "refuse" => r#"{"ready":false}"#,
            "extra" => r#"{"ready":true,"unexpected":1}"#,
            "malformed" => "not-json",
            _ => r#"{"ready":true}"#,
        };
        println!("{ready}");
        io::stdout().flush().unwrap();
        let mut input = String::new();
        io::stdin().read_to_string(&mut input).unwrap();
        fs::write(
            root.join("peer.json"),
            serde_json::to_vec(&json!({
                "args":args, "input":input
            }))
            .unwrap(),
        )
        .unwrap();
        std::process::exit(match mode.as_str() {
            "override" => 2,
            "unexpected" => 7,
            "refuse" | "extra" | "malformed" => 0,
            "mirror" => {
                let last: Value = serde_json::from_str(input.lines().last().unwrap()).unwrap();
                last["exit_code"].as_i64().unwrap().try_into().unwrap()
            }
            _ => panic!("unexpected diagnostic fixture {mode}"),
        });
    }
    let policy: Value =
        serde_json::from_slice(&fs::read(root.join(".chrono-harness/logging.json")).unwrap())
            .unwrap();
    let dir = root.join(policy["directory"].as_str().unwrap());
    fs::create_dir_all(&dir).unwrap();
    let mut log = fs::File::create(dir.join(format!("mock-{}.jsonl", std::process::id()))).unwrap();
    println!("{{\"ready\":true}}");
    io::stdout().flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        writeln!(log, "{line}").unwrap();
        let q: Value = serde_json::from_str(&line).unwrap();
        if let Some(status) = q["exit_code"].as_u64() {
            std::process::exit(status as i32);
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    if args.get(1).is_some_and(|a| a == "cli-events-v1") {
        diagnostics(&PathBuf::from(&args[2]));
        return;
    }
    assert_eq!(
        &args[1..],
        [std::ffi::OsString::from("retained-artifacts-v1")]
    );
    let i = Inventory::adopted(&std::env::current_dir().unwrap())
        .unwrap()
        .unwrap();
    let lifecycle = i.root.join("custody-lifecycle");
    let mut events = lifecycle
        .is_file()
        .then(|| fs::OpenOptions::new().append(true).open(lifecycle).unwrap());
    if let Some(log) = &mut events {
        writeln!(log, "open {}", std::process::id()).unwrap();
    }
    let trace = i.root.join("custody-requests.jsonl");
    let mut trace = trace
        .is_file()
        .then(|| fs::OpenOptions::new().append(true).open(trace).unwrap());
    let mut output = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if let Some(log) = trace.as_mut() {
            writeln!(log, "{line}").unwrap();
        }
        let request: Value = serde_json::from_str(&line).unwrap();
        let incomplete = request["operation"] == "read-original"
            && i.root.join("unterminated-original").is_file();
        let result = answer(&i, request);
        if serde_json::to_writer(&mut output, &result).is_err()
            || (!incomplete && writeln!(output).is_err())
            || output.flush().is_err()
            || incomplete
        {
            return;
        }
    }
    if let Some(log) = &mut events {
        writeln!(log, "eof {}", std::process::id()).unwrap();
    }
}
