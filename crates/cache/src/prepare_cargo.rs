//! Prepare the cache owner's CI filesystem before loading checkout diagnostics.
#[cfg(not(verus_keep_ghost))]
pub use host::run;
#[cfg(not(verus_keep_ghost))]
mod host {
    use super::super::cli::{CargoPreparation, run_preparation};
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

    // verus-boundary d680fcfad2609b3fb20acb439badc69fc280f859401040053ef41c02785cc348 Execute the setup command and use launch_error for failed spawns.
    fn external(script: &OsStr, command: &mut Command, line: usize) -> u8 {
        match command.status() {
            Ok(status) => status
                .code()
                .unwrap_or_else(|| 128 + status.signal().unwrap()) as u8,
            Err(error) => {
                let program = command.get_program().to_string_lossy();
                let missing = error.kind() == io::ErrorKind::NotFound;
                if missing {
                    diagnostic(
                        script,
                        line,
                        format!("{program}: command not found").as_bytes(),
                    );
                } else {
                    diagnostic(
                        script,
                        line,
                        format!("{program}: {}", reason(&error)).as_bytes(),
                    );
                }
                super::super::cli::launch_error(missing)
            }
        }
    }

    // verus-boundary e17ab222d6861da2ea260ed3e57daab94822cfee844afa03c99cc0aed1d29b62 Format the native OS error without the trailing numeric code.
    fn reason(error: &io::Error) -> String {
        let text = error.to_string();
        if let Some(code) = error.raw_os_error() {
            if let Some(body) = text.strip_suffix(&format!(" (os error {code})")) {
                return body.to_owned();
            }
        }
        text
    }

    // verus-boundary f05b928db4afe79091f0ba012871ba905ea7daa7eb207aa3a1d978d5d8edff3b Inspect the positional OS argument and test its native executable permission.
    fn check(script: &OsStr, args: &[OsString], index: usize) -> u8 {
        match args.get(index) {
            Some(path) => u8::from(access(Path::new(path), Access::EXEC_OK).is_err()),
            None => {
                let position = index + 1;
                let line = 4 + 2 * index;
                diagnostic(
                    script,
                    line,
                    format!("${position}: unbound variable").as_bytes(),
                );
                1
            }
        }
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

    // verus-boundary d52f87cf1e4b40a22e4ad7ce660db70c129b0e1979cecb51f28b4e89c032edb2 Append the build environment settings to the GitHub environment file.
    fn append_setting(script: &OsStr) -> u8 {
        let Some(destination) = env::var_os("GITHUB_ENV") else {
            diagnostic(script, 8, b"GITHUB_ENV: unbound variable");
            return 1;
        };
        let output = match OpenOptions::new()
            .create(true)
            .append(true)
            .open(&destination)
        {
            Ok(file) => file,
            Err(error) => {
                let mut message = destination.as_bytes().to_vec();
                write!(message, ": {}", reason(&error)).unwrap();
                diagnostic(script, 8, &message);
                return 1;
            }
        };
        // A direct descriptor preserves jq's output before a later malformed document.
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
    }

    // verus-boundary 6c43ad3faa0ba658c5107bcabc988c898822464f14cf721966514e81f18f8475 Search the native PATH for an executable rustup and link it into the host tool directory.
    fn rustup(script: &OsStr) -> u8 {
        let paths = env::var_os("PATH").unwrap_or_default();
        for directory in env::split_paths(&paths) {
            let directory = if paths.is_empty() {
                let Ok(working_directory) = env::current_dir() else {
                    return 1;
                };
                working_directory
            } else if directory.as_os_str().is_empty() {
                Path::new(".").to_owned()
            } else {
                directory
            };
            let candidate = directory.join("rustup");
            if candidate.is_file() && access(&candidate, Access::EXEC_OK).is_ok() {
                return link(script, candidate.as_os_str(), "rustup", 10);
            }
        }
        1
    }

    // verus-boundary 8bd93692ad44d459faaf42a5c9540ccf2b8f8f560729c9f541932396c9213e57 Provide native filesystem and command callbacks to run_preparation.
    pub fn run(script: &OsStr, args: &[OsString]) -> u8 {
        use CargoPreparation::*;
        run_preparation(|stage| match stage {
            Directory => external(script, Command::new("mkdir").args(["-p", BIN]), 3),
            CacheCheck => check(script, args, 0),
            CacheLink => link(script, &args[0], "chrono-cache", 5),
            RunnerCheck => check(script, args, 1),
            RunnerLink => link(script, &args[1], "chrono-harness", 7),
            Environment => append_setting(script),
            Rustup => rustup(script),
            Done => 0,
        })
    }
}
