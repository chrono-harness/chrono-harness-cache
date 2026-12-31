# chrono-harness-cache

[简体中文](README.zh-CN.md) · [Development guide](.chrono-harness/USAGE.md) · [Product SPEC](spec/catalog.json)

Use `chrono-cache` to plan, restore and seal build caches. A hit can save compilation time. The current build and checks still establish whether the candidate works.

Run `chrono-cache --version` to read `chrono-cache <version>` before planning. The version matches `planner.version` in the plan. Use `chrono-cache --help` for command syntax. Set `CHRONO_CLI_LOCALE=zh-CN` for Chinese help and usage errors. Unset or unrecognized values select English. Keys, JSON diagnostics and underlying errors retain their original format.

## Make your first key

From this checkout run the following commands.

```sh
mise trust
mise run harness-setup
mise exec -- chrono-cache file-key --host-root . cargo crates/cache/Cargo.lock
```

Expect one line starting with `cargo-` followed by 64 lowercase hexadecimal digits. A missing file or a path escaping the host exits 2 with empty stdout. Check the relative path and prefix before retrying.

- `chrono-cache file-key --host-root DIR PREFIX FILE` reads a relative regular file inside the host and returns the prefix, a hyphen and the SHA-256 of the raw bytes. Use this for an existing single-file key.
- `chrono-cache index-digest --host-root DIR GLOB...` hashes the Git index entries selected by Git glob arguments. Quote patterns to prevent shell expansion. SHA-256 covers file modes, object IDs, stage numbers, raw paths and NUL separators. No matches or Git read failure exits 2.

## Plan and recover a build

This repository's [macOS job](.github/actions/native-check/action.yml) starts with `chrono-cache plan --host-root . --config .chrono-harness/cache.json --consumer native-check`. Check the operations and inputs in the [registration](.chrono-harness/cache.json). For CI, use `--plan-output` under `.chrono-harness/state/` and pass keys and paths via `--github-output`.

1. Confirm the producer is still in the plan. `planner.version` identifies the product version and `planner.sha256` the executable that produced the plan. Preview suffixes identify a channel. Promotion retains the product version.
2. Restore before building. Use `recover` with the original step observations. On a miss or corruption, preserve the error, discard only registered failed restores under host policy and rebuild. With compatible build settings, Cargo can restore outputs from earlier sources and rebuild incrementally.
3. Run the selected checks even on a hit. After producers finish, `seal` reads the selected caches' registered compatibility and source inputs again before writing producer manifests or save flags. If a key-bearing observation changed, start with a fresh plan and rebuild. Keep registered inputs stable through the build and seal. Inspect native logs and the GitHub API to confirm backend storage.

At seal time, command probes keep their original stdout and stderr. Successful probe diagnostics do not contribute to a cache key. The declared result and execution identity still do, and failed probes prevent planning. Seal rechecks the executable, effective declared environment and the physical file named by a `file-path` probe. Register any other mutable inputs that can affect a probe result. A `json-value` input compares the selected value, so formatting or unrelated JSON changes can preserve the key.

## Pack and install files

Provide JSON on stdin. Keep a private staging area until verification succeeds.

For `pack-files`, `unpack-files`, `install-groups`, `stage-records`, `combine-record-batches` and `unpack-zip-records`, a caller can use the pinned [chrono-bulk](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) library. Create one `Exchange` with the exact command name and pass `CHRONO_BULK_V1` only to that process. Send `input` on stdin, then call `finish` with stdout only after a successful exit and complete streams. Without an offer the CLI keeps its original stdin and stdout.

Each negotiated direction carries up to 256 MiB. Below 64 MiB and within the caller's pipe budget, the bytes travel directly. Otherwise the pipe must fit an 80-byte receipt for a private file. The receiver checks the operation, file identity, length and SHA-256. Archive and staging paths and limits stay in effect. On exit 2 inspect the original error and destination. A reply failure can follow a completed installation or archive publication. Never replay such a command automatically.

- `chrono-cache pack-files --host-root DIR --output ARCHIVE` writes a gzip tar in an existing output directory. Set `fingerprint` to the 64-digit lowercase hexadecimal digest for the gzip filename. `manifest_path` and `manifest` define the first tar entry and its UTF-8 body. Supply ordered `groups` such as `[{"id":"group","paths":["relative/file"]}]`. Members keep contents and permissions. stdout reports archive `bytes`, `sha256` and `group_sizes` after flushing each compressed group. Input or packing failure preserves the old archive.
- `chrono-cache unpack-files --archive ARCHIVE --output DIRECTORY` extracts a verified archive to a fresh staging directory under an existing parent. Supply compressed `bytes` and `sha256`, then `manifest_path` and `manifest_max_bytes` for the first regular member. Other regular files retain paths, bytes and permissions. Success returns `members` including the manifest, compressed size and digest. Publishing the entire directory preserves an existing destination.
- `chrono-cache install-groups --stage STAGED --host-root LIVE [--try-lock]` installs verified regular files into an existing cache on the same filesystem. Supply `{"groups":[{"id":"module","paths":["out/a","out/a.hash"]}]}`. By default the command waits for the exclusive destination lock. A final `--try-lock` exits 2 immediately on contention with empty stdout and both directories intact. Retry once the lock is released. Under the lock it compares existing files, links missing members of compatible groups and preserves conflicting local content. On failure it removes new links and empty directories by identity. Results list usable groups in `restored` and new files in `installed`.

## Stage and combine records

`chrono-cache stage-records --host-root DIR --stage-parent DIRECTORY` reads ordered JSON `records` with a relative `path` and optional lowercase `sha256` per record, plus `max_record_bytes`, `max_bytes` and `max_records`. Records are grouped by filename. Identical copies contribute once. Different contents under the same name exclude that name for the rest of the batch. Excluded names still count towards the name limit. Success returns the private stage path, selected count and byte count. An empty selection returns a null path. A failed validation removes the incomplete stage. A completed stage contains snapshots of the selected files.

`chrono-cache unpack-zip-records --archive FILE --stage-parent DIR` reads flat ZIP files with stored or deflated regular members. Supply `max_archive_bytes`, `max_records`, `max_record_bytes` and `max_bytes` on stdin. The result includes the private stage path, names in central directory order and expanded byte count.

`chrono-cache combine-record-batches --host-root DIR --stage-parent DIR` accepts ordered `batches` of stage-records entries. It checks remaining name and byte limits for the whole batch, skips a bad batch and reports its index and reason. Identical files merge across batches. Conflicting names stay excluded. The receipt's `first_seen` records initial selection order and whether each name survived.

## Build, verify and release

Build with `cargo build --locked --manifest-path crates/cache/Cargo.toml`. After setup, run `mise exec -- ./check.sh`. Git changes select registered formatting, builds, tests and proofs. Product and test builds use this checkout, crates.io and the fixed Git revision of chrono-bulk.

Plans reading only files or declared values run directly. Command probes, custody of originals and recovery use the installed `chrono-harness retained-artifacts-v1`. With host logging, `chrono-diagnostics cli-events-v1` records the PID, business events, original errors and exit code in one rolling log.

Rust doubles exercise custody and logging, registered consumers, changes to action arguments, source refresh and recovery. The six adoption checks for earlier combined CI detection, Verus downloads and publishing belong to the actual hosts. Verify new combinations with their own recipes.

[The CI registration](.chrono-harness/ci/check.json) designates one macOS saving job. Installed `chrono-ci generate` and `verify` produce and check the native action. GitHub runs `build` to compile the product and tests and seal outputs, then `verify` for current tests and proofs. The cache binds locks, manifests, sources, compiler, platform, linker, SDK and effective incremental settings.

Local and Ubuntu checks use [FILEMAP](.chrono-harness/FILEMAP.json) to select Rust consumers and two Verus roots covering production decisions and independent expectations. Aggregation reads unit originals. The registration proof assumes JSON field extraction, registry lookups and standard path and set operations. The manifest proof takes directory entries in system order, types, permissions, digests, symlink targets and raw errors from the filesystem adapter. Successful manifests are JSON objects keyed by relative path.

`chrono-cache prepare-cargo-v1 CACHE RUNNER` creates local bin, checks and links two pinned executables, appends incremental settings from `.chrono-harness/ci/cargo.json` to `GITHUB_ENV` and finds and links rustup via PATH. Existing links and earlier writes survive a conflict. The first failure determines status.

Preview tags on dev and stable tags pointing to main publish Linux x86_64, Linux arm64 and macOS arm64 binaries plus SHA256SUMS. On each platform the built command reads Cargo.lock and Cargo.toml, checks the selected producer and cache key and verifies rejection of an unregistered consumer.

## Preserve diagnostics

Restore steps consume packages and indexes in `target/cargo-home/registry`, Cargo uses `target/native-cargo`, and diagnostics use `.chrono-harness/state/cache`. Hosted jobs have isolated checkouts. GitHub Actions restores, saves and manages cache retention. Successful plans and reports leave with the checkout. Failed jobs upload diagnostics for one day. Job logs record nonzero and verification errors.

Local units write originals in preparation directories. Fixed report references hold paths and SHA-256. Within 24 hours copy the report, references and every listed original outside the checkout, preserve relative paths and read them back. Runner `retention` can release the transferred generation by original report and slot identity. Readers, external handoffs and unfinished archives protect originals.

`mise run harness-maintain-checks` checks the fixed summary. After 24 hours and completion of reader, delivery and diagnostic obligations, maintenance releases the reference. Subsequent bounded passes reclaim originals.

Update behavior, acceptance and prerequisites in the implementation PR. From the organization entry repository run `mise exec -- chrono-spec list cache`. [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
