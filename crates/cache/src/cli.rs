//! Keep the caller's PID, typed argument bytes and business events in one diagnostics session.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cli as decision;

verus! {
/// Only the exact ready object admits the diagnostics session.
fn ready<S, E, F: FnOnce() -> E>(sink: S, accepted: Option<bool>, refused: F) -> (out: Result<S,E>)
    requires refused.requires(()),
    ensures if accepted == Some(true) { out == Ok::<_,E>(sink) }
        else { out matches Err(e) && refused.ensures((),e) },
{
    if matches!(accepted, Some(true)) { Ok(sink) } else { Err(refused()) }
}

/// Do not terminate a failed encoding or flush an unterminated frame.
fn frame<W,E,N,F>(encoded: Result<W,E>, newline: N, flush: F) -> (out: Result<(),E>)
    where N: FnOnce(W,u8) -> Result<W,E>, F: FnOnce(W) -> Result<(),E>,
    requires forall|w:W| newline.requires((w,10u8)), forall|w:W| flush.requires((w,)),
    ensures match encoded {
        Err(e) => out == Err::<(),E>(e),
        Ok(w) => exists|ended:Result<W,E>| #[trigger] newline.ensures((w,10u8),ended)
            && match ended { Err(e) => out == Err::<(),E>(e), Ok(next) => flush.ensures((next,),out) },
    },
{
    let ended = newline(encoded?, b'\n')?;
    flush(ended)
}

/// Send the original code before closing stdin and observing the child.
/// Preserve either IO failure and the precise unexpected code or signal.
fn finish_session<S,E,P,W,U>(sink:S, code:u8, post:P, wait:W, unexpected:U)
    -> (out:Result<u8,E>)
    where P:FnOnce(S,u8)->Result<S,E>, W:FnOnce(S)->Result<Option<i32>,E>,
        U:FnOnce(Option<i32>)->E,
    requires post.requires((sink,code)), forall|s:S| wait.requires((s,)),
        forall|status:Option<i32>| unexpected.requires((status,)),
    ensures exists|sent:Result<S,E>| #[trigger] post.ensures((sink,code),sent) &&
        match sent {
            Err(e) => out == Err::<u8,E>(e),
            Ok(s) => exists|observed:Result<Option<i32>,E>| #[trigger] wait.ensures((s,),observed)
                && match observed {
                    Err(e) => out == Err::<u8,E>(e),
                    Ok(status) => if status == Some(code as i32) { out == Ok::<u8,E>(code) }
                        else if status == Some(2i32) { out == Ok::<u8,E>(2) }
                        else { out matches Err(e) && unexpected.ensures((status,),e) },
                },
        },
{
    let sent = post(sink,code);
    assert(post.ensures((sink,code),sent));
    let service = sent?;
    let observed = wait(service);
    assert(wait.ensures((service,),observed));
    match decision::diagnostics_exit(code,observed?) {
        Ok(value) => Ok(value),
        Err(status) => Err(unexpected(status)),
    }
}

/// A later tracing event cannot erase the first publication failure.
fn publish<E,F: FnOnce() -> Result<(),E>>(prior: Result<(),E>, write: F)
    -> (out: Result<(),E>)
    requires write.requires(()),
    ensures match prior { Err(e) => out == Err::<(),E>(e), Ok(()) => write.ensures((),out) },
{
    prior?;
    write()
}

fn locale(value: Option<&str>) -> (zh:bool)
    ensures zh == (value matches Some(s) && s@ == "zh-CN"@),
{
    matches!(value, Some(s) if s == "zh-CN")
}

fn localized<T>(zh:bool, english:T, chinese:T) -> (choice:T)
    ensures choice == if zh { chinese } else { english },
{
    if zh { chinese } else { english }
}

/// Search only complete option/value pairs past argv[0]. Values may be non-UTF-8.
fn host_arg<'a,T,F:Fn(&'a T) -> bool>(args:&'a [T], is_flag:F) -> (out:Option<&'a T>)
    requires forall|a:&'a T| is_flag.requires((a,)),
    ensures match out {
        None => forall|j:int| 1 <= j && j+1 < args.len() ==>
            #[trigger] is_flag.ensures((&args@[j],),false),
        Some(root) => exists|i:int| 1 <= i && i+1 < args.len() && root == &args@[i+1]
            && #[trigger] is_flag.ensures((&args@[i],),true)
            && forall|j:int| 1 <= j < i ==> #[trigger] is_flag.ensures((&args@[j],),false),
    },
{
    let mut i = 1usize;
    while i < args.len() && i+1 < args.len()
        invariant 1 <= i, forall|a:&'a T| is_flag.requires((a,)),
            forall|j:int| 1 <= j < i ==> j < args.len() && #[trigger] is_flag.ensures((&args@[j],),false),
        decreases args.len() - i,
    {
        if is_flag(&args[i]) {
            return Some(&args[i+1]);
        }
        i += 1;
    }
    None
}

fn command<'a,T,F:FnOnce(&'a T) -> Option<&'a str>>(args:&'a [T], text:F) -> (name:&'a str)
    requires forall|a:&'a T| text.requires((a,)),
    ensures if args.len() <= 1 { name@ == ""@ }
        else { text.ensures((&args@[1],),Some(name)) ||
            (text.ensures((&args@[1],),None::<&str>) && name@ == ""@) },
{
    if args.len() <= 1 { return ""; }
    match text(&args[1]) { Some(value) => value, None => "" }
}

/// Keep the OS observation of each successful argument in order, including
/// validation of argv[0], which is never passed on to business dispatch.
#[verifier::prophetic]
spec fn decoded_prefix<'a,T:'a,F:Fn(&'a T) -> (Option<&'a str>,&'a [u8])>(
    args:Seq<T>, read:&F, n:int, decoded:Seq<String>) -> bool
{
    0 <= n <= args.len() && decoded.len() == (if n == 0 { 0int } else { n-1 })
    && forall|j:int| 0 <= j < n ==> #[trigger] decoded_at(&args[j], read, j, decoded)
}

#[verifier::prophetic]
spec fn decoded_at<'a,T:'a,F:Fn(&'a T) -> (Option<&'a str>,&'a [u8])>(
    arg:&'a T, read:&F, index:int, decoded:Seq<String>) -> bool
{
    exists|s:&'a str, bytes:&'a [u8]| #[trigger] read.ensures((arg,),(Some(s),bytes))
        && (index == 0 || decoded[index-1]@ == s@)
}

fn decode<'a,T,F:Fn(&'a T) -> (Option<&'a str>,&'a [u8])>(args:&'a [T], read:F)
    -> (out:Result<Vec<String>,(usize,Option<usize>,&'a [u8])>)
    requires forall|a:&'a T| read.requires((a,)),
    ensures match out {
        Ok(values) => decoded_prefix(args@,&read,args.len() as int,values@),
        Err((i,position,bytes)) => i < args.len()
            && read.ensures((&args@[i as int],),(None::<&str>,bytes))
            && (match position { None => i == 0, Some(p) => p+1 == i })
            && exists|prior:Seq<String>| #[trigger] decoded_prefix(args@,&read,i as int,prior),
    },
{
    let mut values = Vec::with_capacity(args.len());
    let mut i = 0usize;
    while i < args.len()
        invariant decoded_prefix(args@,&read,i as int,values@),
            forall|a:&'a T| read.requires((a,)),
        decreases args.len()-i,
    {
        let (text, bytes) = read(&args[i]);
        assert(read.ensures((&args@[i as int],),(text,bytes)));
        let ghost old = values@;
        match decision::argument(i,text,bytes) {
            Err(e) => {
                assert(decoded_prefix(args@,&read,i as int,values@));
                return Err(e);
            },
            Ok(Some(value)) => values.push(value.to_string()),
            Ok(None) => {},
        }
        assert forall|j:int| 0 <= j <= i implies
            #[trigger] decoded_at(&args@[j],&read,j,values@) by {
            if j < i {
                assert(decoded_at(&args@[j],&read,j,old));
                if j > 0 { assert(old[j-1] == values@[j-1]); }
            } else {
                assert(text.is_some());
                assert(read.ensures((&args@[j],),(Some(text.unwrap()),bytes)));
            }
        }
        i += 1;
    }
    Ok(values)
}

/// Forward the first bad argument to exactly the selected reporting path.
/// Only the complete decoded vector can reach help or business dispatch.
fn process_args<'a,S,E,B,R>(decoded:Result<Vec<String>,(usize,Option<usize>,&'a [u8])>,
    sink:S, bad:B, run:R) -> (out:Result<u8,E>)
    where B:FnOnce(S,usize,Option<usize>,&'a [u8])->Result<(),E>,
        R:FnOnce(S,Vec<String>)->Result<u8,E>,
    requires forall|i:usize,j:Option<usize>,bytes:&'a [u8]| bad.requires((sink,i,j,bytes)),
        forall|args:Vec<String>| run.requires((sink,args)),
    ensures match decoded {
        Ok(args) => run.ensures((sink,args),out),
        Err((i,j,bytes)) => exists|w:Result<(),E>| #[trigger] bad.ensures((sink,i,j,bytes),w)
            && match w { Ok(()) => out == Ok::<_,E>(2), Err(e) => out == Err::<u8,E>(e) },
    },
{
    match decoded {
        Ok(args) => run(sink,args),
        Err((i,j,bytes)) => {
            let sent = bad(sink,i,j,bytes);
            assert(bad.ensures((sink,i,j,bytes),sent));
            sent?;
            Ok(2)
        },
    }
}

fn on_presence<S,T,P,L>(item:Option<S>, absent:P, present:L) -> (out:T)
    where P:FnOnce()->T, L:FnOnce(S)->T,
    requires absent.requires(()), forall|s:S| present.requires((s,)),
    ensures match item { None => absent.ensures((),out), Some(s) => present.ensures((s,),out) },
{
    match item { None => absent(), Some(s) => present(s) }
}

/// With no offer preserve the exact JSON string, including the final newline.
fn encode_reply<C,T,E,F:FnOnce(C,T)->Result<T,E>>(
    channel:Option<C>, value:T, send:F,
) -> (out:Result<T,E>)
    requires forall|c:C| channel == Some(c) ==> send.requires((c,value)),
    ensures match channel {
        None => out == Ok::<T,E>(value),
        Some(c) => send.ensures((c,value),out),
    },
{
    match channel { None => Ok(value), Some(c) => send(c,value) }
}

fn response<'a,T,H,V,D>(args:&'a [String], help:H, version:V, dispatch:D) -> (out: Result<T,T>)
    where H:FnOnce()->T, V:FnOnce()->T, D:FnOnce(&'a [String])->Result<T,T>,
    requires help.requires(()), version.requires(()), dispatch.requires((args,)),
    ensures if args.len() == 1 && args@[0]@ == "--version"@ {
        out matches Ok(t) && version.ensures((),t)
    } else if args.len() == 1 && (args@[0]@ == "--help"@ || args@[0]@ == "-h"@) {
        out matches Ok(t) && help.ensures((),t)
    } else { dispatch.ensures((args,),out) },
{
    if args.len() == 1 && args[0].as_str() == "--version" {
        Ok(version())
    } else if decision::help_request(args) {
        Ok(help())
    } else {
        dispatch(args)
    }
}

fn delivered<T>(written: Result<(),T>, business:Result<u8,T>) -> (out:Result<u8,T>)
    ensures match written { Ok(()) => out == business, Err(e) => out == Err::<u8,T>(e) },
{
    written?;
    business
}

fn entry<E,P,R,F>(operation:&str, prepare:P, run:R, report:F) -> (code:u8)
    where P:FnOnce()->u8, R:FnOnce()->Result<u8,E>, F:FnOnce(E),
    requires prepare.requires(()), run.requires(()), forall|e:E| report.requires((e,)),
    ensures if operation@ == "prepare-cargo-v1"@ { prepare.ensures((),code) }
        else { exists|result:Result<u8,E>| #[trigger] run.ensures((),result)
            && match result {
                Ok(value) => code == value,
                Err(e) => code == 2 && report.ensures((e,),()),
            } },
{
    if decision::preparation_request(operation) { return prepare(); }
    let result = run();
    assert(run.ensures((),result));
    match result { Ok(value) => value, Err(e) => { report(e); 2 } }
}

/// Only these exact usage errors are translated. JSON and unrecognized
/// diagnostics cannot match any of the fixed cases.
fn guidance(zh:bool, error:&str) -> (message:&str)
    ensures message@ == if !zh { error@ }
        else if error@ == "expected chrono-cache plan"@ { "缺少命令或未知命令。请运行 chrono-cache --help。"@ }
        else if error@ == "expected index-digest --host-root DIR GLOB..."@ { "用法：index-digest --host-root DIR GLOB..."@ }
        else if error@ == "expected file-key --host-root DIR PREFIX FILE"@ { "用法：file-key --host-root DIR PREFIX FILE"@ }
        else if error@ == "invalid file-key prefix"@ { "file-key 前缀无效，请检查前缀和换行符。"@ }
        else if error@ == "patterns select no tracked file"@ { "模式没有匹配受 Git 跟踪的文件。"@ }
        else if error@ == "plan requires host-root/config/consumer"@ { "plan 需要 --host-root、--config 和 --consumer。"@ }
        else if error@ == "plan requires unique host-root/config/consumer and optional github-output"@ { "plan 参数必须成对出现且不能重复。请运行 chrono-cache --help。"@ }
        else { error@ },
{
    if !zh { return error; }
    if error == "expected chrono-cache plan" { "缺少命令或未知命令。请运行 chrono-cache --help。" }
    else if error == "expected index-digest --host-root DIR GLOB..." { "用法：index-digest --host-root DIR GLOB..." }
    else if error == "expected file-key --host-root DIR PREFIX FILE" { "用法：file-key --host-root DIR PREFIX FILE" }
    else if error == "invalid file-key prefix" { "file-key 前缀无效，请检查前缀和换行符。" }
    else if error == "patterns select no tracked file" { "模式没有匹配受 Git 跟踪的文件。" }
    else if error == "plan requires host-root/config/consumer" { "plan 需要 --host-root、--config 和 --consumer。" }
    else if error == "plan requires unique host-root/config/consumer and optional github-output" { "plan 参数必须成对出现且不能重复。请运行 chrono-cache --help。" }
    else { error }
}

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
// verus-boundary 26589e85c0eb0d37b9f07a643fc888a94902aecb0be9c12258bc3ef04b8afd01 Read one optional bulk offer after argv validation. Supply stdin and authenticated bytes to on_presence before serde decoding.
pub(crate) fn batch_request<T: serde::de::DeserializeOwned>(
    operation: &str,
) -> Result<(T, Option<chrono_bulk::Receiver>), Box<dyn std::error::Error>> {
    let channel =
        chrono_bulk::Receiver::from_env(operation, chrono_bulk::MAX_BYTES, chrono_bulk::MAX_BYTES)?;
    let value = on_presence(
        channel.as_ref(),
        || serde_json::from_reader(io::stdin().lock()).map_err(|e| e.to_string()),
        |link| {
            let bytes = link.read(io::stdin().lock())?;
            serde_json::from_slice(&bytes).map_err(|e| e.to_string())
        },
    )?;
    Ok((value, channel))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 77de97588c998be7956367d9c2f250c95df1b940a2196195e3b7860d8a32a558 Provide the negotiated writer and UTF-8 conversion to encode_reply. The CLI still owns stdout and the exit status.
pub(crate) fn batch_reply(
    channel: Option<&chrono_bulk::Receiver>,
    value: String,
) -> Result<String, Box<dyn std::error::Error>> {
    encode_reply(channel, value, |link, value| {
        let mut wire = Vec::new();
        link.write(&mut wire, value.as_bytes())?;
        Ok(String::from_utf8(wire)?)
    })
}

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
    // verus-boundary 4a51141654749346604cde4d754497424980b31d50e7fb5e4f0264eac20cb9e2 Spawn the native child, read one line and project exact JSON equality to ready.
    fn open(root: &Path, operation: &str) -> io::Result<Self> {
        let mut child = Command::new(installed("chrono-diagnostics"))
            .env_remove(chrono_bulk::ENV)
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
        let mut line = String::new();
        BufReader::new(reader).read_line(&mut line)?;
        ready(
            sink,
            serde_json::from_str::<Value>(&line)
                .ok()
                .map(|r| r == json!({"ready":true})),
            || io::Error::other("diagnostics did not open its CLI log"),
        )
    }
    // verus-boundary 9ccfbeefba602bbd22afc4d297b3e9416c2480b4f91e489e1ecf1639e91fc14b Supply the JSON write result, pipe terminator and flush to frame.
    fn event(writer: &mut Option<ChildStdin>, message: Value) -> io::Result<()> {
        let input = writer
            .as_mut()
            .ok_or_else(|| io::Error::other("diagnostics closed"))?;
        frame(
            serde_json::to_writer(&mut *input, &message)
                .map(|_| input)
                .map_err(io::Error::from),
            |input, newline| {
                input.write_all(&[newline])?;
                Ok(input)
            },
            Write::flush,
        )
    }
    // verus-boundary bd8e812e2f930ce6120f108c6460bf40d35ee51a2de46edcdccaad354f70b27a Provide the exit frame, stdin close, child wait and error text to finish_session.
    fn finish(self, exit: u8) -> io::Result<u8> {
        finish_session(
            self,
            exit,
            |mut sink, code| {
                Self::event(&mut sink.writer, json!({"exit_code":code}))?;
                Ok(sink)
            },
            |mut sink| {
                sink.writer.take();
                Ok(sink.child.wait()?.code())
            },
            |status| io::Error::other(format!("unexpected diagnostics status {status:?}")),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 50d36436876d49b6c86b557201091f1c03bc080c9936ca1302a41b521a1bd2e3 Pass the optional Unicode environment value to locale.
fn chinese() -> bool {
    locale(std::env::var("CHRONO_CLI_LOCALE").ok().as_deref())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1e0f364d0f98dc750fdf1d04ffd29665dea65a7203d76d3df056733727477446 Format the command list with the introduction and recovery pair chosen by localized.
fn help() -> String {
    let (intro, recovery) = localized(
        chinese(),
        (
            "Plan, restore and seal build caches.",
            "Archive and record commands use JSON on stdin and stdout or negotiate verified files using CHRONO_BULK_V1. On exit 2 check the original error before retrying.",
        ),
        (
            "规划、恢复和封存构建缓存。",
            "归档和记录命令用标准输入输出传递 JSON，也可通过 CHRONO_BULK_V1 协商可核验的文件。退出 2 时先核对原始错误。",
        ),
    );
    format!(
        "{intro}
chrono-cache --version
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
// verus-boundary f16daa197bfcf9c53b999ecbc9b22e5bf20804c4491eb476dbc1443ce5398139 Connect decode, process_args, response, output, publish and finish_business to OS argv, tracing and stdio.
fn drive(args: &[OsString], sink: &mut Option<Sink>) -> io::Result<u8> {
    process_args(
        decode(args, |arg| (arg.to_str(), arg.as_encoded_bytes())),
        sink.as_mut(),
        |sink, argv_index, argument_index, bytes| {
            on_presence(
                sink,
                || {
                    let error = json!({"schema":"chrono-error/v1","error":{"type":"chrono_cache::cli","code":"E_USAGE","message":"arguments must be valid UTF-8.","context":{"argv_index":argv_index,"argument_index":argument_index,"argument_bytes":bytes},"source":null}});
                    eprintln!("{error}");
                    Ok(())
                },
                |log| {
                    Sink::event(
                        &mut log.writer,
                        json!({"invalid_argument":{"argv_index":argv_index,"bytes":bytes}}),
                    )
                },
            )
        },
        |sink, decoded| {
            let run = || {
                let (written, result) = decision::output(
                    Ok(()),
                    response(
                        &decoded,
                        help,
                        || concat!("chrono-cache ", env!("CARGO_PKG_VERSION"), "\n").to_owned(),
                        crate::dispatch,
                    ),
                    |_, output| {
                        let mut stdout = io::stdout().lock();
                        stdout
                            .write_all(output.as_bytes())
                            .and_then(|()| stdout.flush())
                            .map_err(|error| format!("E_CACHE_OUTPUT: {error}"))
                            .inspect_err(|error| eprintln!("{error}"))
                    },
                    |written, error| {
                        eprintln!("{}", guidance(chinese(), error));
                        written
                    },
                );
                delivered(written, result)
            };
            on_presence(
                sink,
                || decision::finish_business(run(), |_| Ok(())),
                |writer| {
                    let state =
                        Arc::new(Mutex::new((writer.writer.take(), Ok::<(), io::Error>(()))));
                    let output = state.clone();
                    let sender = tracing_tunnel::TracingEventSender::new(move |event| {
                        let mut output = output.lock().unwrap();
                        let (input, result) = &mut *output;
                        *result = publish(std::mem::replace(result, Ok(())), || {
                            Sink::event(input, json!({"event":event}))
                        });
                    });
                    let result = tracing::subscriber::with_default(sender, run);
                    let (input, published) = Arc::try_unwrap(state)
                        .map_err(|_| io::Error::other("diagnostics sender still live"))?
                        .into_inner()
                        .unwrap();
                    writer.writer = input;
                    published?;
                    decision::finish_business(result, |error| {
                        Sink::event(&mut writer.writer, json!({"diagnostic":error}))
                    })
                },
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e0b2f350114771598bd1a2f05fec9eca3764469c4861fc4bcbb2d73e0ceebd27 Supply native flag equality, path conversion and current_dir to host_arg and on_presence.
fn host(args: &[OsString]) -> io::Result<PathBuf> {
    on_presence(
        host_arg(args, |arg| arg == "--host-root"),
        std::env::current_dir,
        |value| Ok(PathBuf::from(value)),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 40346f865e0131018946d07c2c540dbf9e28e0cc52ca0dae3e7fe1d5afad0261 Supply the native argv slice and lossless OS string projection to command.
fn operation(args: &[OsString]) -> &str {
    command(args, |arg| arg.to_str())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2ce6cb6c1f8578dae8acefdad84c5aec8caa65e5c889f7dc59f9cb6df1ae27b4 Connect entry, open_if_configured and finish_if_open to the process arguments, policy and diagnostics service.
pub fn main() -> u8 {
    let args: Vec<_> = std::env::args_os().collect();
    let operation = operation(&args);
    entry(
        operation,
        || {
            crate::verified_planner::prepare_cargo::run(
                std::ffi::OsStr::new(".chrono-harness/ci/prepare-cargo"),
                &args[2..],
            )
        },
        || -> io::Result<u8> {
            let root = host(&args)?;
            let policy = crate::retention::observe_policy(
                &root.join(".chrono-harness/logging.json"),
                |error| error,
            );
            let mut sink =
                crate::retention::open_if_configured(policy, || Sink::open(&root, operation))?;
            let code = drive(&args, &mut sink)?;
            finish_if_open(sink, code, Sink::finish)
        },
        |e| eprintln!("chrono-cache diagnostics: {e}"),
    )
}
