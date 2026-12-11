use std::os::unix::fs::PermissionsExt;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn main() {
    let stage = PathBuf::from(env::var_os("RUNNER_TEMP").unwrap());
    let script = ".chrono-harness/ci/prepare-cargo";
    let inputs = ["/usr/bin/true", "/usr/bin/false", "ignored"];
    for absolute in [false, true] {
        for (name, args, setting) in [
            ("none", &inputs[..0], true),
            ("missing", &["missing"][..], true),
            ("one", &inputs[..1], true),
            ("bad-second", &["/usr/bin/true", "missing"][..], true),
            ("env", &inputs[..2], false),
            ("ok", &inputs[..2], true),
            ("extra", &inputs[..], true),
            ("existing", &inputs[..2], true),
            ("jq", &inputs[..2], true),
            ("out", &inputs[..2], true),
        ] {
            let mut previous = None;
            for which in ["original", "candidate"] {
                let links = Path::new(".chrono-harness/bin");
                if links.exists() {
                    fs::remove_dir_all(links).unwrap();
                }
                if name == "existing" {
                    fs::create_dir_all(links).unwrap();
                    fs::write(links.join("chrono-harness"), b"prior").unwrap();
                }
                let output = stage.join("env");
                fs::write(&output, b"before\n").unwrap();
                fs::write(
                    ".chrono-harness/ci/cargo.json",
                    if name == "jq" {
                        r#"{"build":{"incremental":"0"}} invalid"#
                    } else {
                        r#"{"build":{"incremental":"0"}}"#
                    },
                )
                .unwrap();
                fs::copy(stage.join(which), script).unwrap();
                fs::set_permissions(script, fs::Permissions::from_mode(0o755)).unwrap();
                let path = if absolute {
                    env::current_dir().unwrap().join(script)
                } else {
                    script.into()
                };
                let mut cmd = Command::new(&path);
                cmd.env_remove("GITHUB_ENV").args(args);
                if setting {
                    cmd.env(
                        "GITHUB_ENV",
                        if name == "out" {
                            stage.join("absent/out")
                        } else {
                            output.clone()
                        },
                    );
                }
                let result = cmd.output().unwrap();
                let state = ["chrono-cache", "chrono-harness", "rustup"].map(|n| {
                    let p = links.join(n);
                    if p.is_symlink() {
                        Some(
                            fs::read_link(&p)
                                .unwrap()
                                .into_os_string()
                                .into_encoded_bytes(),
                        )
                    } else {
                        fs::read(p).ok()
                    }
                });
                let snapshot = (
                    result.status.code(),
                    result.stdout,
                    result.stderr,
                    links.is_dir(),
                    state,
                    fs::read(&output).unwrap(),
                );
                if let Some(expected) = previous.as_ref() {
                    assert_eq!(&snapshot, expected, "{name} absolute={absolute}");
                } else {
                    previous = Some(snapshot);
                }
            }
        }
    }
    println!("20 invocations matched exit, stdout, stderr, directory, links and appended bytes");
}
