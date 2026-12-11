//! Prepare the cache owner's CI filesystem before loading checkout diagnostics.
#[cfg(not(verus_keep_ghost))]
pub(crate) use host::run;
#[cfg(not(verus_keep_ghost))]
mod host {
    use super::super::cli::{CargoPreparation, prepared};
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

    const ORIGINAL: &str = ".chrono-harness/ci/prepare-cargo";

    fn external(command: &mut Command, line: usize) -> u8 {
        match command.status() {
            Ok(status) => status
                .code()
                .unwrap_or_else(|| 128 + status.signal().unwrap()) as u8,
            Err(error) => {
                let program = command.get_program().to_string_lossy();
                if error.kind() == io::ErrorKind::NotFound {
                    eprintln!("{ORIGINAL}: line {line}: {program}: command not found");
                    127
                } else {
                    eprintln!("{ORIGINAL}: line {line}: {program}: {}", reason(&error));
                    126
                }
            }
        }
    }

    fn reason(error: &io::Error) -> String {
        let text = error.to_string();
        if let Some(code) = error.raw_os_error() {
            if let Some(body) = text.strip_suffix(&format!(" (os error {code})")) {
                return body.to_owned();
            }
        }
        text
    }

    fn check(args: &[OsString], index: usize) -> u8 {
        match args.get(index) {
            Some(path) => u8::from(access(Path::new(path), Access::EXEC_OK).is_err()),
            None => {
                let position = index + 1;
                let line = 4 + 2 * index;
                eprintln!("{ORIGINAL}: line {line}: ${position}: unbound variable");
                1
            }
        }
    }

    fn link(source: &OsStr, name: &str, line: usize) -> u8 {
        external(
            Command::new("ln")
                .arg("-s")
                .arg(source)
                .arg(Path::new(BIN).join(name)),
            line,
        )
    }

    fn append_setting() -> u8 {
        let Some(destination) = env::var_os("GITHUB_ENV") else {
            eprintln!("{ORIGINAL}: line 8: GITHUB_ENV: unbound variable");
            return 1;
        };
        let output = match OpenOptions::new()
            .create(true)
            .append(true)
            .open(&destination)
        {
            Ok(file) => file,
            Err(error) => {
                let mut message = format!("{ORIGINAL}: line 8: ").into_bytes();
                message.extend_from_slice(destination.as_bytes());
                writeln!(message, ": {}", reason(&error)).unwrap();
                let _ = io::stderr().write_all(&message);
                return 1;
            }
        };
        // A direct descriptor preserves jq's output before a later malformed document.
        external(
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

    fn rustup() -> u8 {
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
                return link(candidate.as_os_str(), "rustup", 10);
            }
        }
        1
    }

    pub(crate) fn run(args: &[OsString]) -> u8 {
        use CargoPreparation::*;
        let mut stage = Directory;
        loop {
            let exit = match stage {
                Directory => external(Command::new("mkdir").args(["-p", BIN]), 3),
                CacheCheck => check(args, 0),
                CacheLink => link(&args[0], "chrono-cache", 5),
                RunnerCheck => check(args, 1),
                RunnerLink => link(&args[1], "chrono-harness", 7),
                Environment => append_setting(),
                Rustup => rustup(),
                Done => return 0,
            };
            match prepared(stage, exit) {
                Ok(following) => stage = following,
                Err(code) => return code,
            }
        }
    }
}
