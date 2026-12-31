# chrono-harness-cache

[English](README.md) · [开发指南](.chrono-harness/USAGE.zh-CN.md) · [产品规范](spec/catalog.zh-CN.json)

计算、恢复和封存构建缓存。

规划前运行 `chrono-cache --version` 可读取 `chrono-cache <版本号>`，版本号与计划的 `planner.version` 一致。运行 `CHRONO_CLI_LOCALE=zh-CN chrono-cache --help` 查看中文帮助。设置此变量也可读取中文用法错误。未设置或值无法识别时使用英文。缓存键、JSON 诊断和底层错误保持原格式。

## 生成第一个缓存键

在本仓根目录运行以下命令。

```sh
mise trust
mise run harness-setup
mise exec -- chrono-cache file-key --host-root . cargo crates/cache/Cargo.lock
```

成功时输出 `cargo-` 和 64 位小写十六进制摘要。文件不存在或路径越界时退出 2，标准输出为空。检查相对路径和前缀，再用同一输入重试。

兼容已有单文件缓存键时，运行 `chrono-cache file-key --host-root DIR PREFIX FILE`。它读取宿主下的相对文件，输出由前缀、连字符和原始文件字节的 SHA-256 组成的一行。

用 `chrono-cache index-digest --host-root DIR GLOB...` 计算所选 Git 索引项的 SHA-256。每个参数使用 Git glob 语义。摘要涵盖文件模式、对象 ID、暂存编号、原始路径和 NUL 分隔符。没有命中或 Git 读取失败时返回 2。

## 规划与恢复

本仓的 [macOS 作业](.github/actions/native-check/action.yml) 使用 `chrono-cache plan --host-root . --config .chrono-harness/cache.json --consumer native-check` 生成计划。先核对 [登记](.chrono-harness/cache.json) 中的操作和输入。接入 CI 时，用 `--plan-output` 将计划放在 `.chrono-harness/state/` 下，用 `--github-output` 传出键和路径。

缓存计划的 `planner.version` 给出规划程序的产品版本，`planner.sha256` 标识生成计划的可执行文件。发行的预览后缀表示通道，同一候选晋升正式版时沿用相同的产品版本。

恢复前确认生产操作仍在计划中。用 `recover` 读取原步骤观察。未命中或损坏时，保留原始错误，只按宿主策略丢弃登记的失败恢复产物，重新构建。即使命中也必须执行本轮检查。生产者结束后，`seal` 重新读取选中缓存登记的兼容输入和源输入，再写生产清单及保存标志。若影响键的观察有变化，重新生成计划并构建。构建到封存期间应保持登记输入稳定。实际保存状态以原生日志和 GitHub API 为准。

封存沿用命令探针的原始标准输出和标准错误。成功探针的诊断不参与缓存键，登记结果与执行身份仍参与，探针失败仍会阻断规划。封存复核可执行文件、登记环境的实际值以及 `file-path` 探针指向的物理文件。若其他可变输入也会影响探针结果，请将其登记。`json-value` 只比较选中的值，格式或无关字段变化时可以沿用原键。

## 打包和安装文件

`pack-files`、`unpack-files`、`install-groups`、`stage-records`、`combine-record-batches` 和 `unpack-zip-records` 都能使用锁定的 [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk)。调用方用准确的命令名创建一次 `Exchange`，只向目标进程传递 `CHRONO_BULK_V1`。将 `input` 写入标准输入，确认成功退出且输出流完整后才把标准输出传给 `finish`。无协商时保留原来的标准输入和输出。

协商后请求和响应分别最多 256 MiB。小于 64 MiB 且未超过调用方管道预算时直接传输，否则使用私有文件，管道需容纳 80 字节回执。接收方核对命令、文件身份、长度和 SHA-256。归档、暂存路径和业务限额保持不变。退出 2 时核对原错误和目标目录。回执失败时安装或归档发布可能已完成，不能自动重试。

用 `chrono-cache pack-files --host-root DIR --output ARCHIVE` 传送已经选定的缓存文件。标准输入为 JSON，`fingerprint` 是写入 gzip 文件名的 64 位小写十六进制摘要，`manifest_path` 和 `manifest` 指定 tar 的首个条目及其 UTF-8 正文。`groups` 按顺序提供 `{"id":"group","paths":["relative/file"]}`。成员保留正文与权限。成功后 stdout 返回归档 `bytes`、`sha256` 和各组刷新压缩流后的 `group_sizes`。归档写入已存在的输出目录，输入或封装失败时保留旧归档。

用 `chrono-cache unpack-files --archive ARCHIVE --output DIRECTORY` 将已核对的归档展开到新的暂存目录。标准输入 JSON 的 `bytes` 和 `sha256` 指定压缩包身份，`manifest_path` 和 `manifest_max_bytes` 指定首个常规成员及其大小上限。其余常规成员保留相对路径、字节和权限。成功后返回包含清单在内的 `members` 数量、压缩字节数和摘要。调用方提供已存在的父目录。提交整个暂存目录时保全同名的已有目的地。

用 `chrono-cache install-groups --stage STAGED --host-root LIVE [--try-lock]` 将私有暂存目录中已验证的普通文件安装到已有缓存目录。标准输入形如 `{"groups":[{"id":"module","paths":["out/a","out/a.hash"]}]}`。两处目录须在同一文件系统上。命令默认等待目标目录的排他锁。在末尾加上 `--try-lock` 时，若锁已被持有，命令立即报错并退出 2，标准输出为空，暂存和目标文件均不受影响。取得锁后，程序逐一比较组内已有文件的内容，为相容的组链接所缺成员，并保留冲突组的本地内容。失败时按文件身份回收本次创建的链接和空目录。输出给出可用组的 `restored` 列表及本次新增的文件数 `installed`。

## 暂存和合并记录

`chrono-cache stage-records --host-root DIR --stage-parent DIRECTORY` 从标准输入读取有序的 JSON `records`。每项含相对 `path` 和可选的小写 `sha256`。同时给出 `max_record_bytes`、`max_bytes` 和 `max_records`。按文件名分组，同名同内容只保留一份，内容冲突的名称在整批中排除，仍占名称额度。返回私有暂存目录、入选数量和字节数。空集路径为 null。验证失败回收未完成目录。完成的目录保留入选文件的快照。

用 `chrono-cache unpack-zip-records --archive FILE --stage-parent DIR` 读取扁平 ZIP 记录。标准输入提供 `max_archive_bytes`、`max_records`、`max_record_bytes` 和 `max_bytes`。返回私有暂存路径、中央目录顺序的文件名和解压字节数。支持 stored 与 deflate 普通文件。

`chrono-cache combine-record-batches --host-root DIR --stage-parent DIR` 接收有序的 `batches`，每批由 `stage-records` 的记录项组成。按批检查剩余名称和字节容量，坏批整体略过，返回其索引与原因。不同批的重名内容相同则合并，不同则持续排除。收据的 `first_seen` 保留首次入选顺序及各名称最终是否保留。

## 构建、验证与发行

使用 `cargo build --locked --manifest-path crates/cache/Cargo.toml` 构建。完成安装后执行 `mise exec -- ./check.sh`，根据 Git 变更选择已登记的格式、构建、测试及证明。

产品与测试分别用本仓源码、crates.io 和固定 Git 提交的 chrono-bulk 构建。只读取文件或声明值的规划可直接运行。命令探测、原件保管和恢复使用已安装的 `chrono-harness retained-artifacts-v1`。启用宿主日志时，`chrono-diagnostics cli-events-v1` 将本命令的 PID、业务事件、原始错误与退出码写入同一个滚动日志。

缓存库测试用 Rust 替身驱动保管与日志协议，覆盖声明的消费者、动作参数变化、源文件刷新和恢复。旧组合 CI 的检测、Verus 下载及发布配方对应的六项采用检查归实际宿主，新组合采用缓存时需按其配方验收。

本仓的 macOS 原生检查通过 `.chrono-harness/ci/check.json` 登记唯一保存作业。宿主安装的 `chrono-ci generate` 和 `verify` 生成、核对 `.github/actions/native-check/action.yml`。本机和 Ubuntu 的按变更检查依据 `.chrono-harness/FILEMAP.json` 选择两条 Verus 根及 Rust 消费者，汇总读取单元原件。GitHub 调用该脚本的 `build` 阶段编译产品与全部测试并封存输出，之后调用 `verify` 执行本轮测试和证明。计划按 `.chrono-harness/cache.json` 绑定本仓锁文件、清单、源文件、编译器、平台、链接器、SDK 和生效的增量设置。相同编译配置下可以恢复旧源码的 Cargo 产物，然后重跑构建、测试和证明。

缓存登记证明从 JSON 适配器取得字段和注册表查找结果，从标准库取得路径比较与集合运算。清单证明从文件系统适配器取得按系统顺序返回的目录项、文件类型、权限、摘要、符号链接目标及原始错误。成功返回的清单按相对路径组装为 JSON 对象。两条证明根记录在 [.chrono-harness/FILEMAP.json](.chrono-harness/FILEMAP.json)，分别检查生产决策和独立预期。

`chrono-cache prepare-cargo-v1 CACHE RUNNER` 给缓存仓的原生 CI 准备工作树。它依次创建本地 bin 目录、检查并链接两个固定可执行文件、将 `.chrono-harness/ci/cargo.json` 的增量配置追加到 `GITHUB_ENV`，再从 PATH 定位并链接 rustup。链接已存在时保留已有目标及此前完成的写入，返回首次失败状态。

本仓从 dev 的预发布标签和指向 main 的正式标签发布 Linux x86_64、Linux arm64、macOS arm64 二进制及 SHA256SUMS。发布时，各平台用实际编译的命令读取 Cargo.lock 和 Cargo.toml，核对缓存计划选择的生产操作和缓存键，并验证未登记消费者会被拒绝。

## 留存和排错

依赖包和索引在 `target/cargo-home/registry`，编译产物在 `target/native-cargo`，本轮检查原件在 `.chrono-harness/state/cache`，分别由恢复步骤、Cargo 和本轮诊断消费。托管作业使用 GitHub Actions 原生缓存恢复与保存；缓存保留和回收由 GitHub 平台管理。每个托管 job 使用独立检出。成功作业的计划和恢复报告随本轮检出回收；失败作业把诊断原件上传至 GitHub，保留 1 天。遇到非零或校验错误，GitHub 作业日志保存本次处理结果。

本地分单元检查把报告原件写入准备目录，固定报告路径保存含路径和 SHA-256 的引用。需要保留某次检查时，在 24 小时窗口内把报告、引用以及报告登记的所有原件转存到检出外，保留相对路径，并在接收端读回。runner 的 `retention` 接口可以按原报告和槽位身份释放已转存的一代。正在读取、仍有外部交付义务或尚未完成归档的原件继续由其使用方保护。

运行 `mise run harness-maintain-checks` 会核对固定汇总报告。报告创建已满 24 小时，且所有读者、交付和诊断义务都已结束时，维护释放当前引用，随后的有界轮次回收原件。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list cache` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.zh-CN.md)
