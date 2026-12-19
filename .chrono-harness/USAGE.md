# Developing chrono-harness-cache

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Agent guide](../CLAUDE.md) · [SPEC](../spec/catalog.json) · [Project overview](https://github.com/chrono-harness/chrono-harness-main)

Use `chrono-cache` to plan, restore and seal build caches. Submit PRs to `dev`. Stable releases come from `main`.

## Set up a checkout

Run these commands at the root. At the start of a task rerun setup, then reread [AGENTS.md](../AGENTS.md). It points to the complete guide with the [selected rules](rules.json) and local instructions.

```sh
mise trust
mise run harness-setup
```

The [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) applies to branches, tags and detached HEADs. In [template answers](template-answers.yml), `tool_versions` can select stable, preview or an exact tag per tool. For a temporary install run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. This resolves each selected organization tool to its latest preview. Substitute `stable` or an exact `v` tag as needed. Rerun ordinary setup to restore the host selection.

The pinned v0.1.35 supports offline `mise exec -- chrono-pr pr-reminders` for PRs opened by this tool in this worktree. Check GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`, replacing both values.

<a id="本仓验证"></a>

## Check a change

Run `mise exec -- ./check.sh` at the root. Git changes select proofs for [the product](../crates/cache) and [native tests](../crates/cache-tests). Ubuntu jobs keep per-unit originals. macOS restores and seals Cargo caches under the actual build configuration and SDK. `build` and `verify` share the caller's Cargo target.

Admit native tools by the capabilities actually used. Register the capability and minimum version when one applies. Installation verifies release digests and checks retain execution records. Changing this [frozen decision](https://github.com/chrono-harness/chrono-harness-main/issues/276) requires explicit user authorization.

## Preserve diagnostics

Native checks launch builds or tests through `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. Each child receives its private directory in `CHRONO_NATIVE_SCRATCH`. Successful runs can be reclaimed after readers exit. Failed or interrupted runs stay for 86,400 seconds and live leases extend protection. Copy needed diagnostics and verify their digests within that window.

Run `mise run harness-maintain-checks` to maintain native scratch directories and reports.

## Change the template language

Use the links above to read either edition. To switch the generated project language between English and Simplified Chinese, run this in a clean checkout and commit generated files with the answers.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```
