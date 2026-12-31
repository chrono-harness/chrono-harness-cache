#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn expected_cargo_args() -> (args: [&'static str; 6])
    ensures
        args[0]@ == "test"@,
        args[1]@ == "--locked"@,
        args[2]@ == "--manifest-path"@,
        args[3]@ == "crates/cache-tests/Cargo.toml"@,
        args[4]@ == "--"@,
        args[5]@ == "--test-threads=2"@,
{
    ["test", "--locked", "--manifest-path", "crates/cache-tests/Cargo.toml", "--", "--test-threads=2"]
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if std::env::var_os("CACHE_PREPARATION_FIXTURE").is_some() {
        let invocation = std::env::args_os().next().unwrap();
        let tool = std::path::Path::new(&invocation)
            .file_name()
            .unwrap()
            .to_str()
            .unwrap();
        return preparation_tool(tool, &args);
    }
    let args = if args.first().map(String::as_str) == Some("--no-optional-locks") {
        assert_eq!(
            &args[..3],
            ["--no-optional-locks", "--no-replace-objects", "-C"]
        );
        assert_eq!(
            std::fs::canonicalize(&args[3]).unwrap(),
            std::env::current_dir().unwrap()
        );
        args[4..].to_vec()
    } else {
        args
    };
    match args[0].as_str() {
        "--version" => {
            assert_eq!(args.len(), 1);
            println!("cache-test git mock");
        }
        "ls-files" => {
            // Only the cache CLI invokes this process. Reading the fixture relative
            // to cwd also checks that --host-root was applied to Git.
            use std::io::Read;
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            assert_eq!(args[..4], ["ls-files", "--stage", "-z", "--"]);
            if args[4..] == [":(glob)absent"] {
                return;
            }
            assert_eq!(
                args[4..],
                [
                    ":(glob)Directory.Build.*",
                    ":(glob)absent",
                    ":(glob)Directory.Build.*",
                    ":(glob)other *"
                ]
            );
            match std::fs::read("index.records") {
                Ok(bytes) => {
                    eprintln!("independent warning");
                    std::io::stdout().write_all(&bytes).unwrap();
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    // Output written before a nonzero exit is not a valid listing.
                    std::io::stdout().write_all(b"partial\0").unwrap();
                    std::io::stdout().flush().unwrap();
                    eprintln!("index unavailable");
                    std::process::exit(128);
                }
                Err(error) => panic!("{error}"),
            }
        }
        "--literal-pathspecs" => {
            assert!(
                args.last()
                    .unwrap()
                    .starts_with(".chrono-harness/state/cache-probes/")
                    || args.last().unwrap() == ".chrono-harness/state/restore/plan.json"
            );
            let prefix: Vec<_> = args[..args.len() - 1].iter().map(String::as_str).collect();
            assert!(
                prefix == ["--literal-pathspecs", "ls-files", "-z", "--"]
                    || prefix
                        == [
                            "--literal-pathspecs",
                            "diff",
                            "--cached",
                            "--name-only",
                            "-z",
                            "--no-renames",
                            "--ignore-submodules=none",
                            "--diff-filter=D",
                            "--",
                        ]
            );
        }

        "cargo" => {
            assert_eq!(&args[1..], expected_cargo_args());
            assert_eq!(std::env::var("CARGO_INCREMENTAL").unwrap(), "1");
            let project = std::path::Path::new("crates/cache-tests");
            let target = project.join("target/debug");
            std::fs::create_dir_all(target.join("incremental")).unwrap();
            let source = std::fs::read_to_string(project.join("src/main.rs")).unwrap();
            let output = source
                .split("println!(\"")
                .nth(1)
                .unwrap()
                .split('"')
                .next()
                .unwrap();
            std::fs::write(target.join("mock-output"), format!("{output}\n")).unwrap();
            println!("mock producer complete");
        }
        #[cfg(unix)]
        "live" => {
            use std::io::Read;
            std::io::stdout().write_all(b"live stdout").unwrap();
            std::io::stdout().flush().unwrap();
            std::io::stderr().write_all(b"live stderr").unwrap();
            let mut socket = std::os::unix::net::UnixStream::connect(&args[1]).unwrap();
            socket.write_all(b"ready").unwrap();
            let mut release = [0];
            socket.read_exact(&mut release).unwrap();
        }
        "count" => {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&args[1])
                .unwrap()
                .write_all(b"x")
                .unwrap();
            println!("stable compiler");
        }
        "receipt-conflict" => {
            std::fs::write(&args[1], b"fixture publication conflict").unwrap();
            println!("original observed output");
        }
        "invalid-encoding" => std::io::stdout().write_all(&[255]).unwrap(),
        "embedded-nul" => std::io::stdout().write_all(b"/one\0two").unwrap(),
        "echo" | "file" => println!("{}", args[1]),
        "diagnostic-file" => {
            let diagnostic = std::fs::read_to_string(&args[2]).unwrap();
            eprint!("{diagnostic}");
            if diagnostic == "failed\n" {
                std::process::exit(7);
            }
            println!("{}", args[1]);
        }
        "exit" | "seal-failure" => {
            if let Some(count) = args.get(1) {
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(count)
                    .unwrap()
                    .write_all(b"x")
                    .unwrap();
            }
            if args[0] == "seal-failure" {
                for n in 0..10 {
                    std::fs::write(
                        std::path::Path::new(&args[2]).join(format!("extra-{n}")),
                        b"original",
                    )
                    .unwrap();
                }
            }
            eprintln!("original probe failure");
            std::process::exit(7);
        }
        "sleep" => std::thread::sleep(std::time::Duration::from_secs(4)),
        "flood" => std::io::stdout().write_all(&vec![b'x'; 4096]).unwrap(),
        #[cfg(unix)]
        "socket" => {
            let _listener = std::os::unix::net::UnixListener::bind(&args[1]).unwrap();
        }
        _ => std::process::exit(99),
    }
}

#[cfg(not(verus_keep_ghost))]
fn preparation_tool(tool: &str, args: &[String]) {
    use std::io::Write;
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    match (tool, args.as_slice()) {
        ("mkdir", ["-p", bin]) => std::fs::create_dir_all(bin).unwrap(),
        ("ln", ["-s", source, destination]) => {
            if std::os::unix::fs::symlink(source, destination).is_err() {
                eprintln!("duplicate link");
                std::process::exit(17);
            }
        }
        ("jq", ["-er", filter, ".chrono-harness/ci/cargo.json"]) => {
            assert_eq!(*filter, r#""CARGO_INCREMENTAL=" + .build.incremental"#);
            std::io::stdout()
                .write_all(b"CARGO_INCREMENTAL=1\n")
                .unwrap();
            if std::env::var_os("JQ_FAILED").is_some() {
                eprintln!("invalid trailing document");
                std::process::exit(5);
            }
        }
        _ => panic!("unexpected tool {tool}: {args:?}"),
    }
}
