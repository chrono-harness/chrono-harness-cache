//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Schedule maintenance after installing the selected tools and rules.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0] == "sh .chrono-harness/install-tools.sh".to_string() && (!instructions
        || commands[1] == "mise exec -- chrono-instructions sync-rules --host-root .".to_string())
        && commands[commands.len() - 1] == "sh .chrono-harness/setup-maintenance.sh".to_string()
}

pub fn deployed_maintenance() -> (source: &'static str) {
    include_str!("../setup-maintenance.sh")
}

/// The native test decodes the worker and mise registrations and hashes the
/// same script exercised with command doubles by the linked scratch test.
pub fn linked_scratch_binding(directory: &String, program: &String, no_args: bool,
    bind: &String, digest: &String) -> (accepted: bool)
    ensures accepted == (directory@ == "target/native-checks"@
        && program@ == ".chrono-harness/maintain-linked.sh"@
        && no_args
        && bind@ == "sh .chrono-harness/maintain-linked.sh --bind"@
        && digest@ == "a3d6dbf340f7bb1504d211e3f3fc17a429e4bcf643192a8f811ee9167faeb2ec"@),
{
    *directory == "target/native-checks".to_string()
        && *program == ".chrono-harness/maintain-linked.sh".to_string()
        && no_args
        && *bind == "sh .chrono-harness/maintain-linked.sh --bind".to_string()
        && *digest == "a3d6dbf340f7bb1504d211e3f3fc17a429e4bcf643192a8f811ee9167faeb2ec".to_string()
}

pub fn linked_scratch_adapter() -> &'static str {
    include_str!("../maintain-linked.sh")
}

pub fn maintenance_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d"@),
{
    *digest == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d".to_string()
}

pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// The template renders these same rows into both mise platform tables.
pub fn installed_asset(linux: bool) -> (fields: (&'static str, usize))
    ensures linux ==> fields.0@ == "linux-x86_64"@ && fields.1 == 1,
        !linux ==> fields.0@ == "macos-aarch64"@ && fields.1 == 2,
{
    if linux {
        ("linux-x86_64", 1)
    } else {
        ("macos-aarch64", 2)
    }
}

/// mise reports file/key presence and applies the selected Rust-regex expression.
#[derive(Clone, Copy)]
pub enum InstalledValue { Pin, Use, Reject }

pub fn installed_value(present: bool, matches: bool) -> (action: InstalledValue)
    ensures !present ==> action == InstalledValue::Pin,
        present && matches ==> action == InstalledValue::Use,
        present && !matches ==> action == InstalledValue::Reject,
{
    if !present { InstalledValue::Pin } else if matches { InstalledValue::Use }
    else { InstalledValue::Reject }
}

pub fn installed_pattern(is_version: bool) -> (pattern: &'static str)
    ensures is_version ==> pattern@ == "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$"@,
        !is_version ==> pattern@ == "^sha256:[a-f0-9]{64}$"@,
{
    if is_version { "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$" } else { "^sha256:[a-f0-9]{64}$" }
}

pub fn installed_config() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml")
}

pub fn deployed_tool_installer() -> (source: &'static str) {
    concat!(include_str!("../install-tools.sh"), "\0", include_str!("../installer/request.json"))
}

pub fn deployed_ci_installer() -> (source: &'static str) {
    include_str!("component.json")
}

// The compiler reads each deployed object. ELF e_machine is a little-endian u16
// at offset 18, and Mach-O cputype is a little-endian u32 at offset 4.
fn machine_id<const ID: u32>() -> (id: u32)
    ensures id == ID,
{ ID }

fn checkout_machines() -> (machines: (u32, u32, u32))
    ensures machines == (183u32, 62u32, 0x0100000cu32),
{
    let linux_arm = machine_id::<{ let b = include_bytes!("prepare-cargo-bin/linux-aarch64"); u16::from_le_bytes([b[18], b[19]]) as u32 }>();
    let linux_x64 = machine_id::<{ let b = include_bytes!("prepare-cargo-bin/linux-x86_64"); u16::from_le_bytes([b[18], b[19]]) as u32 }>();
    let macos_arm = machine_id::<{ let b = include_bytes!("prepare-cargo-bin/macos-aarch64"); u32::from_le_bytes([b[4], b[5], b[6], b[7]]) }>();
    (linux_arm, linux_x64, macos_arm)
}

fn prepare_cargo_launcher() -> &'static str { include_str!("prepare-cargo") }
fn prepare_cargo_entry() -> &'static str { include_str!("../../crates/cache/examples/prepare-cargo.rs") }
fn ci_installer_launcher() -> &'static str { include_str!("install.sh") }

pub fn installer_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "fb121ee7c8885afd87e4b2aa261a02756d5d41950cf2a6f8a9a408a9eb4d9dc0"@),
{
    *digest == "fb121ee7c8885afd87e4b2aa261a02756d5d41950cf2a6f8a9a408a9eb4d9dc0".to_string()
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;

    #[test]
    fn checkout_prepare_cargo_matches_the_three_accepted_platform_builds() {
        use sha2::{Digest, Sha256};
        assert_eq!(checkout_machines(), (183, 62, 0x0100000c));
        // Cache #164 exercised the deployed binaries and launcher. Pin the source entry separately.
        for (name, bytes, expected) in [
            (
                "linux-aarch64",
                include_bytes!("prepare-cargo-bin/linux-aarch64").as_slice(),
                "7151750caa91432a26873edd0a507ce8c4178a486027b5b186be88465324d518",
            ),
            (
                "linux-x86_64",
                include_bytes!("prepare-cargo-bin/linux-x86_64").as_slice(),
                "ad583f1a098ea5abf9bb60ebc313e7d1eabfcf89ab378aca787ff74a80d977aa",
            ),
            (
                "macos-aarch64",
                include_bytes!("prepare-cargo-bin/macos-aarch64").as_slice(),
                "d1404ab7ec7e9c0b8dc94d11ade4f6d8dd9f9976f5c13d37483009e2b1bd9ee0",
            ),
            (
                "prepare-cargo",
                prepare_cargo_launcher().as_bytes(),
                "efa8507080c4358ca22fa8ad65cf57aa0bdb2f4143002e9c9b380494b0b44fe6",
            ),
            (
                "prepare-cargo.rs",
                prepare_cargo_entry().as_bytes(),
                "0eaf97bbd64fff17963b126c55f5004feadd0b08171dd4e5a6377f41a8cc5dbc",
            ),
        ] {
            assert_eq!(hex::encode(Sha256::digest(bytes)), expected, "{name}");
        }
    }

    #[test]
    fn worker_selects_the_exercised_linked_scratch_adapter() {
        let config: serde_json::Value =
            serde_json::from_str(include_str!("../worktree.json")).unwrap();
        let op = &config["linked_scratch_maintenance"];
        let directory = op["directory"].as_str().unwrap().to_owned();
        let program = op["program"].as_str().unwrap().to_owned();
        let no_args = op["args"].as_array().unwrap().is_empty();
        let manifest = mise_manifest().parse::<toml::Table>().unwrap();
        let bind = manifest["tasks"]["harness-bind-scratch"]["run"]
            .as_str()
            .unwrap()
            .to_owned();
        use sha2::{Digest, Sha256};
        let digest = hex::encode(Sha256::digest(linked_scratch_adapter().as_bytes()));
        let empty = String::new();
        for (root, target, args_empty, command, hash, expected) in [
            (&directory, &program, no_args, &bind, &digest, true),
            (&program, &program, no_args, &bind, &digest, false),
            (&directory, &directory, no_args, &bind, &digest, false),
            (&directory, &program, false, &bind, &digest, false),
            (&directory, &program, no_args, &program, &digest, false),
            (&directory, &program, no_args, &bind, &empty, false),
        ] {
            assert_eq!(
                linked_scratch_binding(root, target, args_empty, command, hash),
                expected
            );
        }
    }

    #[test]
    fn deployed_installer_matches_the_host_request() {
        use sha2::{Digest, Sha256};
        let timer = Sha256::digest(deployed_maintenance().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            maintenance_digest_matches(&timer),
            "setup-maintenance.sh differs from the selected template"
        );
        let digest = Sha256::digest(deployed_tool_installer().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            installer_digest_matches(&digest),
            "install-tools.sh and installer/request.json differ from the selected template inputs"
        );
    }

    #[test]
    fn hosted_check_uses_fixed_chrono_actions_and_a_verified_mise_recipe_for_verus() {
        assert!(ci_installer_launcher().lines().any(|line| line == r#"CHRONO_PUBLIC_SH_ENTRY=$0 exec "$directory/seeds/$asset" ci-install-component-v1 "$directory/component.json" "$@""#));
        let install: serde_json::Value = serde_json::from_str(deployed_ci_installer()).unwrap();
        assert_eq!(install["recipe"], ".config/mise/conf.d/chrono-harness.toml");
        let tools = install["tools"].as_array().unwrap();
        for (command, variable) in [
            (
                "chrono-host-bootstrap",
                "CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE",
            ),
            ("chrono-harness", "CHRONO_CI_HARNESS_EXECUTABLE"),
            ("chrono-worktree", "CHRONO_CI_WORKTREE_EXECUTABLE"),
            ("chrono-diagnostics", "CHRONO_CI_DIAGNOSTICS_EXECUTABLE"),
            ("chrono-judge-ci", "CHRONO_CI_JUDGE_CI_EXECUTABLE"),
            ("chrono-judge-routes", "CHRONO_CI_JUDGE_ROUTES_EXECUTABLE"),
            (
                "chrono-judge-registration",
                "CHRONO_CI_JUDGE_REGISTRATION_EXECUTABLE",
            ),
            (
                "chrono-judge-projects",
                "CHRONO_CI_JUDGE_PROJECTS_EXECUTABLE",
            ),
            ("chrono-judge-filemap", "CHRONO_CI_JUDGE_FILEMAP_EXECUTABLE"),
            ("chrono-ci", "CHRONO_CI_EXECUTABLE"),
        ] {
            let binding = format!("{command}={variable}");
            assert!(tools.iter().any(|item| item == &binding));
        }
        assert_eq!(
            install["filter"]["tools"],
            serde_json::json!(["verus", "chrono-inputs"])
        );
        assert_eq!(install["system_binutils"]["version"], "2.42-4ubuntu2.11");
        let first: Vec<_> = tools[..4]
            .iter()
            .map(|tool| tool.as_str().unwrap().split('=').next().unwrap())
            .collect();
        assert_eq!(
            first,
            [
                "chrono-harness",
                "chrono-worktree",
                "chrono-diagnostics",
                "chrono-ci"
            ]
        );
    }

    fn when_selected(condition: &str, installed: &str, pinned: &str) -> String {
        format!("{{% if {condition} %}}{installed}{{% else %}}{pinned}{{% endif %}}")
    }

    // Reconstruct the actions of the host's actual mise expressions for every
    // outcome of its built-in file, TOML lookup and regex operations.
    fn installed_field_expression(is_version: bool, command: &str, index: usize) -> String {
        let (value, lookup, field) = if is_version {
            ("version", format!(r#"data["{command}"][0]"#), "version")
        } else {
            (
                "hash",
                format!(r#"read_toml(path=vars.chrono_selection)["{command}"][{index}]"#),
                "checksum",
            )
        };
        let action = |present, matches| match installed_value(present, matches) {
            InstalledValue::Pin if is_version => String::new(),
            InstalledValue::Pin => r#"{{ PLATFORM["checksum"] }}"#.to_owned(),
            InstalledValue::Use => format!("{{{{ {value} }}}}"),
            InstalledValue::Reject => {
                format!(r#"{{{{ throw(message="Invalid installed release {field}") }}}}"#)
            }
        };
        let assign = format!("{{% set {value} = {lookup} %}}");
        let pattern = installed_pattern(is_version);
        let check = format!(r#"{{% if {value} is matching(pat="{pattern}") %}}"#);
        let yes = action(true, true);
        let no = action(true, false);
        let fallback = action(false, false);
        let end = "{% endif %}";
        let otherwise = "{% else %}";
        let inner = format!("{assign}{check}{yes}{otherwise}{no}{end}");
        if is_version {
            let file = "{% if vars.chrono_selection is exists %}{% set data = read_toml(path=vars.chrono_selection) %}{% endif %}";
            let has = format!(r#"{{% if data is defined and "{command}" in data %}}"#);
            format!("{file}{has}{inner}{end}{fallback}")
        } else {
            when_selected("SELECTED", &inner, &fallback)
        }
    }

    #[test]
    fn installed_assets_use_the_verified_platforms() {
        let answers: serde_json::Value =
            serde_yaml::from_str(include_str!("../template-answers.yml")).unwrap();
        assert_eq!(answers["tool_install_channels"], "stable");
        assert_eq!(answers["tool_versions"], serde_json::json!({}));
        let request: serde_json::Value =
            serde_json::from_str(include_str!("../installer/request.json")).unwrap();
        assert_eq!(request["selection"], "receipt");
        let requested = request["tools"].as_array().unwrap();
        let document: toml::Value = toml::from_str(installed_config()).unwrap();
        assert_eq!(
            document["vars"]["chrono_selection"].as_str(),
            Some("{{ config_root }}/.chrono-harness/state/tool-selection/versions.toml")
        );
        assert_eq!(
            document["vars"]["chrono_pins"].as_str(),
            Some("{{ config_root }}/.config/mise/conf.d/chrono-harness.toml")
        );
        let entries = document["tools"].as_table().unwrap();
        assert_eq!(entries.len(), 21);
        assert_eq!(requested.len(), entries.len());
        for (key, tool) in entries {
            let command = key.strip_prefix("http:").unwrap();
            let repository = match command {
                "chrono-cache" => "chrono-harness/chrono-harness-cache",
                "chrono-ci" => "chrono-harness/chrono-harness-ci",
                "chrono-diagnostics" => "chrono-harness/chrono-harness-diagnostics",
                "chrono-distribution" => "chrono-harness/chrono-harness-distribution",
                "chrono-harness" => "chrono-harness/chrono-harness-runner",
                "chrono-host-bootstrap" => "chrono-harness/chrono-harness-host-bootstrap",
                "chrono-host-release" => "chrono-harness/chrono-harness-host-release",
                "chrono-inputs" => "chrono-harness/chrono-harness-inputs",
                "chrono-instructions" => "chrono-harness/chrono-harness-instructions",
                "chrono-judge-ci" => "chrono-harness/chrono-harness-judge-ci",
                "chrono-judge-cost" => "chrono-harness/chrono-harness-judge-cost",
                "chrono-judge-filemap" => "chrono-harness/chrono-harness-judge-filemap",
                "chrono-judge-mixed" => "chrono-harness/chrono-harness-judge-mixed",
                "chrono-judge-projects" => "chrono-harness/chrono-harness-judge-projects",
                "chrono-judge-registration" => "chrono-harness/chrono-harness-judge-registration",
                "chrono-judge-routes" => "chrono-harness/chrono-harness-judge-routes",
                "chrono-judge-workflow" => "chrono-harness/chrono-harness-judge-workflow",
                "chrono-pr" => "chrono-harness/chrono-harness-pr",
                "chrono-test-git" => "chrono-harness/chrono-harness-test-git",
                "chrono-test-git-profile" => "chrono-harness/chrono-harness-test-git",
                "chrono-worktree" => "chrono-harness/chrono-harness-worktree",
                _ => panic!("unexpected selected tool {command}"),
            };
            // Match by command, including both binaries from the test-git release.
            let row = requested
                .iter()
                .find(|row| row["command"] == command)
                .unwrap_or_else(|| panic!("missing installation request for {command}"));
            assert_eq!(row["repository"], repository, "{command}");
            assert_eq!(
                row["selector"], answers["tool_install_channels"],
                "{command}"
            );
            let variable = format!("selected_{}", command.replace('-', "_"));
            assert_eq!(
                document["vars"][&variable].as_str(),
                Some(installed_field_expression(true, command, 0).as_str())
            );
            let selected = format!("vars.{variable}");
            let value = format!("{{{{ {selected} }}}}");
            let pin_tool =
                format!(r#"read_toml(path=vars.chrono_pins)["tools"]["http:{command}"]"#);
            let pinned_version = format!(r#"{{{{ {pin_tool}["version"] }}}}"#);
            let version = when_selected(&selected, &value, &pinned_version);
            assert_eq!(tool["version"].as_str(), Some(version.as_str()));
            let platforms = tool["platforms"].as_table().unwrap();
            assert_eq!(platforms.len(), 2);
            for (name, linux) in [("linux-x64", true), ("macos-arm64", false)] {
                let (suffix, index) = installed_asset(linux);
                let pin = format!(r#"{pin_tool}["platforms"]["{name}"]"#);
                let asset = format!(
                    "https://github.com/{repository}/releases/download/v{value}/{command}-{suffix}"
                );
                let pinned_url = format!(r#"{{{{ {pin}["url"] }}}}"#);
                let url = when_selected(&selected, &asset, &pinned_url);
                let checksum = installed_field_expression(false, command, index)
                    .replace("SELECTED", &selected)
                    .replace("PLATFORM", &pin);
                assert_eq!(platforms[name]["url"].as_str(), Some(url.as_str()));
                assert_eq!(
                    platforms[name]["checksum"].as_str(),
                    Some(checksum.as_str())
                );
            }
        }
    }

    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        let install_only = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        assert!(!setup_matches(
            &install_only.replace(", 'sh .chrono-harness/setup-maintenance.sh'", ""),
            false
        ));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }
}
