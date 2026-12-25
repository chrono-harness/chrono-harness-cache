# chrono-harness/chrono-harness-cache 工作说明

[English](CLAUDE.md) · [使用说明](.chrono-harness/USAGE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

计算、恢复和封存构建缓存。

## 本仓开发

本仓安装和 PR 查询命令见 [USAGE.zh-CN.md](.chrono-harness/USAGE.zh-CN.md)。

产品位于 [`crates/cache`](crates/cache)。原生测试位于 [`crates/cache-tests`](crates/cache-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。 入口按 Git 变更选择本仓的证明和原生消费者。GitHub 的 Ubuntu 单元保存逐项原件，macOS 作业按实际 SDK 与编译配置恢复和封存 Cargo 缓存。

日常开发和 PR 使用 `dev`，正式版本从 `main` 发布。

首次检出时，在仓库根目录安装本仓选定的工具。

```sh
mise trust
mise run harness-setup
```

本仓选装的工具为 `cache`、`ci`、`diagnostics`、`distribution`、`harness`、`host-bootstrap`、`host-release`、`inputs`、`instructions`、`judge-ci`、`judge-cost`、`judge-filemap`、`judge-mixed`、`judge-projects`、`registration`、`judge-routes`、`judge-workflow`、`pr`、`test-git`、`worktree`、`verus`。

[模板答案](.chrono-harness/template-answers.yml)为 Chrono 命令选择正式版。安装后，[mise 选版配方](.config/mise/conf.d/selected-chrono-harness.toml)从 `.chrono-harness/state/tool-selection/versions.toml` 读取版本和平台校验值。

## 基础指令

默认采用上游全部现有规则和以后新增的规则。`.chrono-harness/rules.json` 中的 `{"mode":"all"}` 表示全选。要屏蔽个别规则，在 all 模式设置 `exclude`。要只选几条，设置 `mode` 为 `only` 并填写 `include`。要关闭继承，使用 `{"mode":"off"}`。

本仓按英文生成根指南。开始任务时运行 `mise run harness-setup`，并重新阅读根指南。同步失败时保留原文。仓库补充说明写在生成区块外。



[同一版本的完整中文规则](https://github.com/chrono-harness/chrono-harness-instructions/blob/8dcd13aca90e4ec070799c7b94e22cfcf90b0835/rules.json) · [英文根指南](CLAUDE.md) · [中文来源说明](docs/licenses/methodology-attribution.zh-CN.md) · [English attribution](docs/licenses/methodology-attribution.md) · [Apache-2.0](docs/licenses/trureturing-Apache-2.0.txt)
