# chrono-harness-cache 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md) · [中文规则入口](../CLAUDE.zh-CN.md) · [中文规范](../spec/catalog.zh-CN.json)

## 安装与更新

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

计算、恢复和封存构建缓存。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次普通安装按[安装请求](installer/request.json)为 21 个 Chrono 命令分别选择最新正式版。[模板答案](template-answers.yml)选择 `stable` 且无逐工具覆盖。分支、标签和直接检出的提交使用同一规则。临时指定 `CHRONO_TOOL_CHANNEL` 可以选 `preview`、`stable` 或精确的 `v` 标签。再次普通安装即可恢复跟随正式版。

校验通过后，mise 通过[选版配方](../.config/mise/conf.d/selected-chrono-harness.toml)读取 `.chrono-harness/state/tool-selection/versions.toml` 中的版本和平台摘要。用 `mise which chrono-harness` 查看当前路径。[基础配方](../.config/mise/conf.d/chrono-harness.toml)提供安装前的默认值并保留 Rust 和 Verus 配对。[按范围选择的 CI 作业](ci/units.json)通过依赖更新 PR 升级[固定 Action](ci/fixed-components/action.yml)。本地和 CI 的实际版本可能不同。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

本机工具按实际调用所需的功能准入。有版本下限时，登记功能和最低版本。安装仍核对发行文件摘要，检查仍保存实际运行记录。变更这项冻结决定须由用户明确授权。[冻结决定](https://github.com/chrono-harness/chrono-harness-main/issues/276)

产品位于 [`crates/cache`](../crates/cache)。原生测试位于 [`crates/cache-tests`](../crates/cache-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。 入口按 Git 变更选择本仓的证明和原生消费者。GitHub 的 Ubuntu 单元保存逐项原件，macOS 作业按实际 SDK 与编译配置恢复和封存 Cargo 缓存。

原生检查入口用 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` 启动编译或测试。子程序从 `CHRONO_NATIVE_SCRATCH` 取得本次专用目录。成功且读者退出后即可回收；失败或中断的目录保留 86400 秒，仍持租约时继续保全。需要留存的诊断应在窗口内转存并核对摘要。 `build` 和 `verify` 共用调用者指定的 Cargo target。`mise run harness-maintain-checks` 处理本仓原生临时目录和报告。

## 模板语言

直接阅读另一种语言可用页首链接。要切换模板的项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 工作树自动维护

安装或升级工具后，在主检出运行 `mise run harness-bind-scratch`。它核对所选 Host Bootstrap 的平台摘要，记录绝对路径。已有服务集中管理多个仓库时，绑定前用 `CHRONO_WORKTREE_TIMER=off mise run harness-setup` 安装工具。[worktree.json](worktree.json) 变更后，刷新集中服务的登记范围。

对已交接且持有租约的工作树，[维护脚本](maintain-linked.sh) 依据主检出选版再次核对程序，在目标内运行 `native-scratch maintain 86400`。查看工作器回执的 `linked_scratch_maintenance` 字段了解结果。缺失或失效的绑定会保留暂存，此时可在主检出重新安装并绑定。失败检查在最后一次写入后至少保留 24 小时。此操作不处理报告和源码。

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
