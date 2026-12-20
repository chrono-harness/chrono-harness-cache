//! Keep the caller's PID, typed argument bytes and business events in one diagnostics session.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn finish_if_open<S, E, F: FnOnce(S, u8) -> Result<u8, E>>(
    sink: Option<S>, code: u8, finish: F,
) -> (out: Result<u8, E>)
    requires sink matches Some(service) ==> finish.requires((service, code)),
    ensures match sink {
        None => out == Ok::<u8, E>(code),
        Some(service) => finish.ensures((service, code), out),
    },
{
    match sink {
        Some(service) => finish(service, code),
        None => Ok(code),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{retention::installed, verified_planner::cli as decision};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsString,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, Command, Stdio},
    sync::{Arc, Mutex},
};

#[cfg(not(verus_keep_ghost))]
struct Sink {
    child: Child,
    writer: Option<ChildStdin>,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Sink {
    // verus-boundary 7562533f82f235602114dba025cc9a0b83f85d36bfcf51bc430f945687563e82 Drop the native pipe and wait for the diagnostics child.
    fn drop(&mut self) {
        self.writer.take();
        let _ = self.child.wait();
    }
}
#[cfg(not(verus_keep_ghost))]
impl Sink {
    // verus-boundary ef440f2207d28fd51fe70a45af5383847a0f84dad61f2af2c73a148d252f1185 Spawn the diagnostics process, attach its pipes and read its ready frame.
    fn open(root: &Path, operation: &str) -> io::Result<Self> {
        let mut child = Command::new(installed("chrono-diagnostics"))
            .arg("cli-events-v1")
            .arg(root)
            .arg("chrono-cache")
            .arg(operation)
            .arg(std::process::id().to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let writer = child.stdin.take();
        let reader = child.stdout.take().unwrap();
        let sink = Self { child, writer };
        let mut ready = String::new();
        BufReader::new(reader).read_line(&mut ready)?;
        if !serde_json::from_str::<Value>(&ready).is_ok_and(|r| r == json!({"ready":true})) {
            return Err(io::Error::other("diagnostics did not open its CLI log"));
        }
        Ok(sink)
    }
    // verus-boundary 69d0f1971565015d74a76c639a339b9ae29b72574c3de32307d058b5a3531326 Encode the event to the diagnostics pipe and flush the complete frame.
    fn event(&mut self, message: Value) -> io::Result<()> {
        let input = self
            .writer
            .as_mut()
            .ok_or_else(|| io::Error::other("diagnostics closed"))?;
        serde_json::to_writer(&mut *input, &message)?;
        input.write_all(b"\n")?;
        input.flush()
    }
    // verus-boundary 39104bd01ff5febef86b09209f9a78bd281de2c46afa462ba2cdabf2556d326b Wait on the child and supply its status to diagnostics_exit.
    fn finish(mut self, exit: u8) -> io::Result<u8> {
        self.event(json!({"exit_code":exit}))?;
        self.writer.take();
        decision::diagnostics_exit(exit, self.child.wait()?.code())
            .map_err(|status| io::Error::other(format!("unexpected diagnostics status {status:?}")))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2cf43e4d76963b2ba8f21699ef92abca9d5ff72009a187d80ba43e7a1d653717 Read the locale from the host environment.
fn chinese() -> bool {
    std::env::var_os("CHRONO_CLI_LOCALE").is_some_and(|value| value == "zh-CN")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 02a3f922c728911c9e73a8ddc967afcd6637a14abc2829903dac6adce439b841 Render localized command errors without translating JSON diagnostics.
fn guidance(error: &str) -> &str {
    if !chinese() || error.starts_with('{') {
        return error;
    }
    match error {
        "expected chrono-cache plan" => "缺少命令或未知命令。请运行 chrono-cache --help。",
        "expected index-digest --host-root DIR GLOB..." => {
            "用法：index-digest --host-root DIR GLOB..."
        }
        "expected file-key --host-root DIR PREFIX FILE" => {
            "用法：file-key --host-root DIR PREFIX FILE"
        }
        "invalid file-key prefix" => "file-key 前缀无效，请检查前缀和换行符。",
        "patterns select no tracked file" => "模式没有匹配受 Git 跟踪的文件。",
        "plan requires host-root/config/consumer" => {
            "plan 需要 --host-root、--config 和 --consumer。"
        }
        "plan requires unique host-root/config/consumer and optional github-output" => {
            "plan 参数必须成对出现且不能重复。请运行 chrono-cache --help。"
        }
        _ => error,
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0bee4ff28081afe4cefc165890d8834e85c91bc7c33b1bdd61b7139e6b24ac6c Render usage and recovery instructions for the current host locale.
fn help() -> String {
    let (intro, recovery) = if chinese() {
        (
            "规划、恢复和封存构建缓存。",
            "归档和记录命令从标准输入读取 JSON。失败时退出 2。请核对输入和原始错误。",
        )
    } else {
        (
            "Plan, restore and seal build caches.",
            "Archive and record commands read JSON on stdin. On exit 2 check the inputs and original error.",
        )
    };
    format!(
        "{intro}
chrono-cache plan --host-root DIR --config FILE --consumer ID [--plan-output FILE] [--github-output FILE]
chrono-cache recover --host-root DIR --config FILE --plan FILE --steps-env NAME
chrono-cache seal --host-root DIR --config FILE --plan FILE --steps-env NAME --work ID --github-output FILE
chrono-cache file-key --host-root DIR PREFIX FILE
chrono-cache index-digest --host-root DIR GLOB...
chrono-cache pack-files --host-root DIR --output ARCHIVE
chrono-cache unpack-files --archive ARCHIVE --output DIRECTORY
chrono-cache install-groups --stage STAGED --host-root LIVE [--try-lock]
chrono-cache stage-records --host-root DIR --stage-parent DIRECTORY
chrono-cache combine-record-batches --host-root DIR --stage-parent DIRECTORY
chrono-cache unpack-zip-records --archive FILE --stage-parent DIR
chrono-cache prepare-cargo-v1 CACHE RUNNER
{recovery}
CHRONO_CLI_LOCALE=en|zh-CN\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2ea9f23675a3b056898749002e551888da69f4bf31e45f78868a6de35ddaf0fd Pass OS arguments to argument and help_request and connect output and finish_business to the native tracing and stdio sinks.
fn drive(args: &[OsString], sink: &mut Option<Sink>) -> io::Result<u8> {
    let mut decoded = Vec::with_capacity(args.len());
    for (index, arg) in args.iter().enumerate() {
        match decision::argument(index, arg.to_str(), arg.as_encoded_bytes()) {
            Ok(Some(value)) => decoded.push(value.to_owned()),
            Ok(None) => {}
            Err((argv_index, argument_index, bytes)) => {
                if let Some(log) = sink.as_mut() {
                    log.event(json!({"invalid_argument":{"argv_index":argv_index,"bytes":bytes}}))?;
                } else {
                    let error = json!({"schema":"chrono-error/v1","error":{"type":"chrono_cache::cli","code":"E_USAGE","message":"arguments must be valid UTF-8.","context":{"argv_index":argv_index,"argument_index":argument_index,"argument_bytes":bytes},"source":null}});
                    eprintln!("{error}");
                }
                return Ok(2);
            }
        }
    }
    let run = || {
        let (written, result) = decision::output(
            Ok(()),
            if decision::help_request(&decoded) {
                Ok(help())
            } else {
                crate::dispatch(&decoded)
            },
            |_, output| {
                let mut stdout = io::stdout().lock();
                stdout
                    .write_all(output.as_bytes())
                    .and_then(|()| stdout.flush())
                    .map_err(|error| format!("E_CACHE_OUTPUT: {error}"))
                    .inspect_err(|error| eprintln!("{error}"))
            },
            |written, error| {
                eprintln!("{}", guidance(error));
                written
            },
        );
        written.and(result)
    };
    let Some(writer) = sink.as_mut() else {
        return decision::finish_business(run(), |_| Ok(()));
    };
    let state = Arc::new(Mutex::new((
        writer.writer.take().unwrap(),
        Ok::<(), io::Error>(()),
    )));
    let output = state.clone();
    let sender = tracing_tunnel::TracingEventSender::new(move |event| {
        let mut output = output.lock().unwrap();
        let (input, result) = &mut *output;
        if result.is_ok() {
            *result = (|| -> io::Result<()> {
                serde_json::to_writer(&mut *input, &json!({"event":event}))?;
                input.write_all(b"\n")?;
                input.flush()
            })();
        }
    });
    let result = tracing::subscriber::with_default(sender, run);
    let (input, published) = Arc::try_unwrap(state)
        .map_err(|_| io::Error::other("diagnostics sender still live"))?
        .into_inner()
        .unwrap();
    writer.writer = Some(input);
    published?;
    decision::finish_business(result, |error| writer.event(json!({"diagnostic":error})))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c12a0e6678127434b0fd4f121a7f582d81556e6ca3b591a489eb6176b26f0ff1 Resolve the OS host-root argument or the process working directory.
fn host(args: &[OsString]) -> io::Result<PathBuf> {
    args.get(1..)
        .unwrap_or_default()
        .windows(2)
        .find(|pair| pair[0] == "--host-root")
        .map(|pair| Ok(PathBuf::from(&pair[1])))
        .unwrap_or_else(std::env::current_dir)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6613ce207710c9e723a10b6402a1c3e06103ed1ad45c3819af7a70aa3e69fa95 Read the command name from native argv without lossy conversion.
fn operation(args: &[OsString]) -> &str {
    args.get(1).and_then(|arg| arg.to_str()).unwrap_or("")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a47df044593844daad58e243ac4196f8f0d769029a6820fa1e11e398923319e Connect preparation_request, open_if_configured and finish_if_open to OS arguments and the diagnostics process.
pub fn main() -> u8 {
    let args: Vec<_> = std::env::args_os().collect();
    if decision::preparation_request(operation(&args)) {
        return crate::verified_planner::prepare_cargo::run(
            std::ffi::OsStr::new(".chrono-harness/ci/prepare-cargo"),
            &args[2..],
        );
    }
    let run = || -> io::Result<u8> {
        let root = host(&args)?;
        let policy =
            crate::retention::observe_policy(&root.join(".chrono-harness/logging.json"), |error| {
                error
            });
        let mut sink =
            crate::retention::open_if_configured(policy, || Sink::open(&root, operation(&args)))?;
        let code = drive(&args, &mut sink)?;
        finish_if_open(sink, code, Sink::finish)
    };
    run().unwrap_or_else(|e| {
        eprintln!("chrono-cache diagnostics: {e}");
        2
    })
}
