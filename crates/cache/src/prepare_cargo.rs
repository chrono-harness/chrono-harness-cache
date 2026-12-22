//! Prepare the cache owner's CI filesystem before loading checkout diagnostics.
use super::cli::{CargoPreparation, launch_error};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn external_status<E, F:FnOnce(bool,E)>(status:Result<Result<u8,u8>,(bool,E)>, report:F)
    -> (code:u8)
    requires forall|missing:bool,e:E| report.requires((missing,e)),
    ensures match status {
        Ok(Ok(value)) => code == value,
        Ok(Err(signal)) => code == (128 + signal) % 256,
        Err((missing,error)) => report.ensures((missing,error),())
            && code == if missing { 127int } else { 126int },
    },
{
    match status {
        Ok(Ok(value)) => value,
        Ok(Err(signal)) => 128u8.wrapping_add(signal),
        Err((missing,error)) => { report(missing,error); launch_error(missing) },
    }
}

fn reason_text<T>(original:T, stripped:Option<T>) -> (out:T)
    ensures out == match stripped { Some(body) => body, None => original },
{
    match stripped { Some(body) => body, None => original }
}

fn check_argument<P,A:FnOnce(P)->bool,M:FnOnce()>(path:Option<P>, access:A, missing:M)
    -> (code:u8)
    requires forall|p:P| access.requires((p,)), missing.requires(()),
    ensures code <= 1, match path {
        Some(p) => access.ensures((p,),code == 0),
        None => code == 1 && missing.ensures((),()),
    },
{
    match path {
        Some(p) => if access(p) { 0 } else { 1 },
        None => { missing(); 1 },
    }
}

/// jq owns the open descriptor. Its status survives any bytes it wrote.
fn append<D,H,E,O,R,W>(destination:Option<D>, open:O, report:R, write:W) -> (code:u8)
    where O:FnOnce(&D)->Result<H,E>, R:FnOnce(Option<(D,E)>), W:FnOnce(H)->u8,
    requires forall|d:&D| open.requires((d,)), forall|err:Option<(D,E)>| report.requires((err,)),
        forall|h:H| write.requires((h,)),
    ensures match destination {
        None => code == 1 && report.ensures((None,),()),
        Some(d) => exists|file:Result<H,E>| #[trigger] open.ensures((&d,),file)
            && match file {
                Err(e) => code == 1 && report.ensures((Some((d,e)),),()),
                Ok(h) => write.ensures((h,),code),
            },
    },
{
    let Some(d) = destination else { report(None); return 1; };
    let file = open(&d);
    assert(open.ensures((&d,),file));
    match file {
        Err(e) => { report(Some((d,e))); 1 },
        Ok(h) => write(h),
    }
}

/// An entirely empty PATH asks for the absolute working directory.
/// A single empty component within a nonempty PATH spells a relative dot.
fn directory<T,C:FnOnce()->Option<T>,D:FnOnce()->T,P:FnOnce()->T>(
    empty_path:bool, empty_part:bool, cwd:C, dot:D, part:P,
) -> (out:Option<T>)
    requires cwd.requires(()), dot.requires(()), part.requires(()),
    ensures if empty_path { cwd.ensures((),out) } else {
        out matches Some(p) && (if empty_part { dot.ensures((),p) } else { part.ensures((),p) })
    },
{
    if empty_path { cwd() } else if empty_part { Some(dot()) } else { Some(part()) }
}

fn executable<T,F:FnOnce(&T)->bool>(path:T, regular:bool, access:F) -> (found:Option<T>)
    requires access.requires((&path,)),
    ensures if regular { access.ensures((&path,),found.is_some()) } else { found.is_none() },
        found.is_some() ==> found == Some(path),
{
    if regular && access(&path) { Some(path) } else { None }
}

fn link_first<T,F:FnOnce(T,&'static str,usize)->u8>(hit:Option<T>, link:F) -> (code:u8)
    requires forall|p:T| link.requires((p,"rustup",10usize)),
    ensures match hit { None => code == 1, Some(p) => link.ensures((p,"rustup",10usize),code) },
{
    match hit { Some(p) => link(p,"rustup",10), None => 1 }
}

fn step<D,C,L,E,R>(stage:CargoPreparation, mkdir:D, check:C, link:L, append:E, rustup:R)
    -> (code:u8)
    where D:FnOnce(usize)->u8, C:FnOnce(usize,usize)->u8,
        L:FnOnce(usize,&'static str,usize)->u8, E:FnOnce()->u8, R:FnOnce()->u8,
    requires mkdir.requires((3usize,)), check.requires((0usize,4usize)),
        check.requires((1usize,6usize)), link.requires((0usize,"chrono-cache",5usize)),
        link.requires((1usize,"chrono-harness",7usize)), append.requires(()), rustup.requires(()),
    ensures match stage {
        CargoPreparation::Directory => mkdir.ensures((3usize,),code),
        CargoPreparation::CacheCheck => check.ensures((0usize,4usize),code),
        CargoPreparation::CacheLink => link.ensures((0usize,"chrono-cache",5usize),code),
        CargoPreparation::RunnerCheck => check.ensures((1usize,6usize),code),
        CargoPreparation::RunnerLink => link.ensures((1usize,"chrono-harness",7usize),code),
        CargoPreparation::Environment => append.ensures((),code),
        CargoPreparation::Rustup => rustup.ensures((),code),
        CargoPreparation::Done => code == 0,
    },
{
    use CargoPreparation::*;
    match stage {
        Directory => mkdir(3),
        CacheCheck => check(0,4),
        CacheLink => link(0,"chrono-cache",5),
        RunnerCheck => check(1,6),
        RunnerLink => link(1,"chrono-harness",7),
        Environment => append(),
        Rustup => rustup(),
        Done => 0,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub use host::run;
#[cfg(not(verus_keep_ghost))]
mod host {
    use super::super::cli::{first_on_path, run_preparation};
    use rustix::fs::{Access, access};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::OpenOptions;
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::Path;
    use std::process::Command;

    const BIN: &str = ".chrono-harness/bin";
    const CONFIG: &str = ".chrono-harness/ci/cargo.json";

    // verus-boundary a1cbffca1d1df4eb703dc46f3a428e3efaf8f9a19fa16a0466092d5d00b0976a Write the original script path and message bytes to stderr.
    fn diagnostic(script: &OsStr, line: usize, message: &[u8]) {
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_all(script.as_bytes());
        let _ = write!(stderr, ": line {line}: ");
        let _ = stderr.write_all(message);
        let _ = stderr.write_all(b"\n");
    }

    // verus-boundary f836d87d27419f9f46e35a67383242cf8c5d88eee96482fee935192a69c57051 Execute the setup command and use launch_error for failed spawns.
    fn external(script: &OsStr, command: &mut Command, line: usize) -> u8 {
        let status = command
            .status()
            .map(|s| {
                s.code()
                    .map(|n| n as u8)
                    .ok_or_else(|| s.signal().unwrap() as u8)
            })
            .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e));
        super::external_status(status, |missing, error| {
            let program = command.get_program().to_string_lossy();
            let detail = if missing {
                "command not found".to_owned()
            } else {
                reason(&error)
            };
            diagnostic(script, line, format!("{program}: {detail}").as_bytes());
        })
    }

    // verus-boundary 00bbf1627b3dcccc8523055df415ca9af68ff1fc75849741ac440a9bf1f80d20 Format the native OS error without the trailing numeric code.
    fn reason(error: &io::Error) -> String {
        let text = error.to_string();
        let stripped = error
            .raw_os_error()
            .and_then(|code| text.strip_suffix(&format!(" (os error {code})")));
        super::reason_text(text.as_str(), stripped).to_owned()
    }

    // verus-boundary 5574d550224ec5c7e275dd784bbba357aeb80b49e5a36194ec361c81b9ca31d4 Inspect the positional OS argument and test its native executable permission.
    fn check(script: &OsStr, args: &[OsString], index: usize, line: usize) -> u8 {
        super::check_argument(
            args.get(index),
            |path| access(Path::new(path), Access::EXEC_OK).is_ok(),
            || {
                diagnostic(
                    script,
                    line,
                    format!("${}: unbound variable", index + 1).as_bytes(),
                )
            },
        )
    }

    // verus-boundary 13357b73f2c2a14be1f3abd34fe58f0768a7e6e9a3128130a9a93041f506e2d4 Invoke the Unix symlink command with the requested source and destination.
    fn link(script: &OsStr, source: &OsStr, name: &str, line: usize) -> u8 {
        external(
            script,
            Command::new("ln")
                .arg("-s")
                .arg(source)
                .arg(Path::new(BIN).join(name)),
            line,
        )
    }

    // verus-boundary 3389e62f7735578dea493bd8dc0d1e52f5af305c7042fcd20604c249bf6d95a8 Append the build environment settings to the GitHub environment file.
    fn append_setting(script: &OsStr) -> u8 {
        super::append(
            env::var_os("GITHUB_ENV"),
            |destination| {
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(destination)
            },
            |failure| match failure {
                None => diagnostic(script, 8, b"GITHUB_ENV: unbound variable"),
                Some((destination, error)) => {
                    let mut message = destination.as_bytes().to_vec();
                    write!(message, ": {}", reason(&error)).unwrap();
                    diagnostic(script, 8, &message);
                }
            },
            // A direct descriptor preserves jq's output before a later malformed document.
            |output| {
                external(
                    script,
                    Command::new("jq")
                        .args([
                            "-er",
                            r#""CARGO_INCREMENTAL=" + .build.incremental"#,
                            CONFIG,
                        ])
                        .stdout(output),
                    8,
                )
            },
        )
    }

    // verus-boundary 34ac3e4226ded55860d42a6fe8a15c9de03c3338411f3fb24333772a719670a0 Search the native PATH for an executable rustup and link it into the host tool directory.
    fn rustup(script: &OsStr) -> u8 {
        let paths = env::var_os("PATH").unwrap_or_default();
        let bytes = paths.as_bytes();
        let hit = first_on_path(bytes, |start, end| {
            let directory = super::directory(
                paths.is_empty(),
                start == end,
                || env::current_dir().ok(),
                || Path::new(".").to_owned(),
                || Path::new(OsStr::from_bytes(&bytes[start..end])).to_owned(),
            )?;
            let candidate = directory.join("rustup");
            let regular = candidate.is_file();
            super::executable(candidate, regular, |p| access(p, Access::EXEC_OK).is_ok())
        });
        super::link_first(hit, |p, name, line| link(script, p.as_os_str(), name, line))
    }

    // verus-boundary c7e114df278c964a9eda63f0e630c5691f5bd298c4f766c66248d443463c1fe9 Provide native filesystem and command callbacks to run_preparation.
    pub fn run(script: &OsStr, args: &[OsString]) -> u8 {
        run_preparation(|stage| {
            super::step(
                stage,
                |line| external(script, Command::new("mkdir").args(["-p", BIN]), line),
                |index, line| check(script, args, index, line),
                |index, name, line| link(script, &args[index], name, line),
                || append_setting(script),
                || rustup(script),
            )
        })
    }
}
