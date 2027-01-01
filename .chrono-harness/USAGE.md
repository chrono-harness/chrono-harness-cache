# Developing chrono-harness-cache

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Agent guide](../CLAUDE.md) · [SPEC](../spec/catalog.json) · [Project overview](https://github.com/chrono-harness/chrono-harness-main)

Use `chrono-cache` to plan, restore and seal build caches. Submit PRs to `dev`. Stable releases come from `main`.

## Set up a checkout

Run these commands at the root. At the start of a task rerun setup, then reread [AGENTS.md](../AGENTS.md). It points to the complete guide with the [selected rules](rules.json) and local instructions.

```sh
mise trust
mise run harness-setup
```

On every ordinary setup, the [installation request](installer/request.json) selects the latest stable release of each of the 21 Chrono commands. The [template answers](template-answers.yml) set `tool_install_channels: stable` with no per-tool overrides. This applies on branches, tags and detached HEADs. For one invocation you can set `CHRONO_TOOL_CHANNEL` to `preview`, `stable` or an exact `v` tag. Rerun ordinary setup to follow stable again.

After verification, mise reads the versions and platform checksums from `.chrono-harness/state/tool-selection/versions.toml` through the [selection recipe](../.config/mise/conf.d/selected-chrono-harness.toml). Check the active path with `mise which chrono-harness`. The [base recipe](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before setup and keeps Rust and Verus paired. The [scoped CI jobs](ci/units.json) use [fixed Actions](ci/fixed-components/action.yml) updated through dependency PRs. Local and hosted versions can differ.

Use `mise exec -- chrono-pr pr-reminders` for offline reminders about PRs opened by this tool in this worktree. Check GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`, replacing both values.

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

<a id="工作树自动维护"></a>

## Automatic worktree maintenance

After setup or a tool upgrade, run `mise run harness-bind-scratch` in the primary checkout. It records the absolute path of the selected Host Bootstrap after checking its platform digest. If one service already manages several repositories, use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` before binding. Refresh that service's registered scope when [worktree.json](worktree.json) changes.

For a handed-off and leased worktree, the [adapter](maintain-linked.sh) checks the executable against the primary checkout's selection again and runs `native-scratch maintain 86400` in the target. Check `linked_scratch_maintenance` in the worker report for the result. A missing or stale binding leaves the scratch in place. Repeat setup and binding in the primary checkout. Preserve failed checks for at least 24 hours after the last write. This operation leaves reports and source alone.

In the primary checkout, `mise run harness-setup` installs the [pinned worker](maintenance-worker.toml). Every two hours it reads [this host's cleanup policy](cleanup.json). After six hours of inactivity in a linked worktree, the worker checks for users and preserves source changes before cleanup. The original branch stays unchanged. Protected directories remain in place.

For recovery, read the original commit, index and working tree references in the receipt. See the [worktree recovery guide](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理).

CI and linked checkouts skip installation. Run `CHRONO_WORKTREE_TIMER=off mise run harness-setup` to skip installation for this invocation only. To disable an installed service, run the following command from the primary checkout.

```sh
mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree
```
