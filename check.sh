#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  /bin/sh .chrono-harness/ci/install.sh
  export PATH="$PWD/.chrono-harness/bin:$PATH"
  export CHRONO_CHECK_SOURCE=${CHRONO_CHECK_SOURCE:-local}
  exec .chrono-harness/bin/chrono-harness check
fi
# The supervisor gives each invocation its own leased directory.
if [[ $1 == --native-in-directory && $# == 2 ]]; then
  scratch=${CHRONO_NATIVE_SCRATCH:?missing native check directory}
  shift
else
  scratch=
fi
phase=$1
case "$phase" in
  --native|build|verify) ;;
  *) echo "usage: ./check.sh [--native|build|verify]" >&2; exit 2 ;;
esac
if [[ $# -gt 1 || ( "$phase" != --native && -z "${CARGO_TARGET_DIR:-}" ) ]]; then
  echo "split native checks need a caller-owned CARGO_TARGET_DIR and a single phase" >&2
  exit 2
fi
if [[ -z "$scratch" ]]; then
  exec chrono-host-bootstrap native-scratch run /bin/bash ./check.sh --native-in-directory "$phase"
fi
export TMPDIR="$scratch"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/cargo}"
mkdir -p "$CARGO_TARGET_DIR"
CARGO_TARGET_DIR=$(cd "$CARGO_TARGET_DIR" && pwd -P)
product=crates/cache/Cargo.toml
if [[ "$phase" != verify ]]; then
  cargo fmt --check --manifest-path crates/cache/Cargo.toml
  cargo fmt --check --manifest-path crates/cache-tests/Cargo.toml
fi
if [ "$(uname -s)" = Linux ]; then
  cat > "$scratch/trace-cc" <<'LINKER'
#!/bin/sh
trace=$(mktemp "$TMPDIR/link-trace.XXXXXXXX")
printf '%s\n' "$@" > "$trace.argv"
/usr/bin/cc -Wl,--trace "$@" > "$trace"
status=$?
cat "$trace"
exit "$status"
LINKER
  chmod 700 "$scratch/trace-cc"
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C linker=$scratch/trace-cc"
fi
export RUSTC_LOG=rustc_codegen_ssa::back::link=info
cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl" 2>"$scratch/product-link.log" || { status=$?; cat "$scratch/product-link.log" >&2; exit "$status"; }
if [[ "$phase" != verify ]]; then
  cargo test --no-run --locked --manifest-path crates/cache-tests/Cargo.toml
  for program in chrono-harness chrono-diagnostics; do
    binding="$CARGO_TARGET_DIR/debug/$program"
    if [[ "$(readlink "$binding" || true)" != chrono-cache-mock-owner ]]; then
      ln -s chrono-cache-mock-owner "$binding"
    fi
  done
  if [[ "$phase" == build ]]; then exit 0; fi
fi
PATH="$CARGO_TARGET_DIR/debug:$PATH" cargo test --locked --manifest-path crates/cache-tests/Cargo.toml -- --test-threads=2 2>"$scratch/tests-link.log" || { status=$?; cat "$scratch/tests-link.log" >&2; exit "$status"; }
python3 - "$scratch/product-link.log" "$scratch/tests-link.log" <<'OBSERVE'
import hashlib
import json
from pathlib import Path
import os
import re
import shlex
import shutil
import subprocess
import sys

def command(*args):
    return subprocess.check_output(args, text=True).strip()

def observe(path):
    path = Path(path).absolute()
    if not path.is_file():
        print(json.dumps({"missing": str(path)}))
        return
    links = []
    resolved = Path(path.anchor)
    for part in path.parts[1:]:
        resolved = resolved / part
        while resolved.is_symlink():
            target = os.readlink(resolved)
            links.append([str(resolved), target])
            resolved = Path(os.path.normpath(resolved.parent / target))
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    print(json.dumps({"path": str(path), "resolved": str(resolved),
                      "links": links, "length": path.stat().st_size, "sha256": digest.hexdigest()}))

paths = set()
sysroot = Path(command("rustc", "--print", "sysroot"))
sdk = Path(command("xcrun", "--show-sdk-path")) if sys.platform == "darwin" else None
system_libraries = set()
link_commands = 0
for log in sys.argv[1:]:
    for line in Path(log).read_text().splitlines():
        if "rustc_codegen_ssa::back::link " not in line or "-o" not in line:
            continue
        argv = shlex.split(line)
        link_commands += 1
        for index, arg in enumerate(argv):
            if arg.startswith(str(sysroot) + "/") and Path(arg).is_file():
                paths.add(arg)
            if arg.startswith("-l") and len(arg) > 2:
                system_libraries.add(arg[2:])
            if arg == "-isysroot":
                sdk = Path(argv[index + 1])
print(json.dumps({"link_commands": link_commands, "sysroot": str(sysroot),
                  "sdk": str(sdk), "libraries": sorted(system_libraries)}))
if sdk:
    for tool in ("cc", "clang", "ld", "ar"):
        paths.add(command("xcrun", "--find", tool))
else:
    trace_dir = Path(sys.argv[1]).parent
    traces = list(trace_dir.glob("link-trace.*"))
    print(json.dumps({"actual_link_driver_calls": sum(p.suffix == ".argv" for p in traces)}))
    for trace in traces:
        for line in trace.read_text().splitlines():
            path = Path(line.strip().split("(", 1)[0])
            if path.is_absolute() and path.is_file() and not str(path).startswith(str(Path(sys.argv[1]).parent) + "/"):
                paths.add(os.path.normpath(path))
    for name in ("cc", "ld", "as", "ar"):
        path = shutil.which(name)
        if path:
            paths.add(path)
    paths.add(command("/usr/bin/cc", "-print-prog-name=collect2"))
for tool in ("cargo", "rustc", "rustfmt"):
    paths.add(command("rustup", "which", tool))
for tool in ("git", "bash", "rustup", "cargo", "rustc", "mise", "cc", "ar", "verus", "chrono-host-bootstrap"):
    tool_path = shutil.which(tool)
    if tool_path:
        paths.add(tool_path)
paths.update(("/bin/bash","/usr/bin/git"))
for name in ('jq','python3'):
    command_path = shutil.which(name)
    if command_path:
        paths.add(command_path)
        paths.add(str(Path(command_path).resolve()))
print(json.dumps({'host_programs':{name:{'path':shutil.which(name),'resolved':str(Path(shutil.which(name)).resolve()),'version':command(name,'--version')} for name in ('jq','python3') if shutil.which(name)}}))
# The same absolute Git program identifies both macOS host policies.
print(json.dumps({"system_git_version": command("/usr/bin/git", "--version")}))
for name in sorted(system_libraries) if sdk else []:
    path = sdk / "usr/lib" / ("lib" + name + ".tbd")
    paths.add(str(path))
    if path.is_file():
        for install_name in re.findall(r"/usr/lib/system/lib[A-Za-z0-9_+.\-]+[.]dylib", path.read_text()):
            member = sdk / (install_name[1:-len(".dylib")] + ".tbd")
            paths.add(str(member))
verus = Path(shutil.which('verus')).resolve()
bundle = ['verus','rust_verify','z3','vstd.vir','libvstd.rlib','libverus_builtin.rlib']
bundle += ['libverus_builtin_macros','libverus_state_machines_macros']
suffix = '.dylib' if sdk else '.so'
bundle = [item + suffix if item.endswith('macros') else item for item in bundle]
paths.update(str(verus.parent / item) for item in bundle)
paths.update(str(path) for path in (sysroot / 'lib').glob('librustc_driver-*'))
print(json.dumps({'verus_dir':str(verus.parent),'versions':{tool:command(tool,'--version') for tool in ('/bin/bash','cargo','rustc','rustfmt','rustup','verus')}}))
for path in sorted(paths):
    observe(path)
OBSERVE



coverage_failure() {
  echo "E_VERUS_COVERAGE: $*" >&2
  exit 1
}

prove() {
  chrono-host-bootstrap run-compiler-proof "$scratch" "$1" "${VERUS:-verus}" "$2" ||
    coverage_failure "$1: verifier execution failed"
}

admit_proof() {
  local operation=$1
  shift
  chrono-host-bootstrap collect-compiler-proof "$scratch" "$operation" "${VERUS:-verus}" \
    0.2026.04.24.f8e1704 f8e17045c4ac17a02e566b8997070f2eecc255be "$@" ||
    coverage_failure "$operation: required proof execution was not admitted"
}

# Read the exact library selected by Cargo in the build of the tested executable.
stem=$(chrono-host-bootstrap select-native-cargo-library "$(pwd -P)/$product" "$scratch/build.jsonl") ||
  coverage_failure "native library was not identified"
chrono-host-bootstrap check-compiler-sources native "$stem" src/cli.rs src/retention.rs src/verified_cli.rs src/verified_planner.rs src/verified_content.rs src/verified_text.rs src/attempt.rs \
  src/recovery.rs src/content.rs src/probe.rs src/files.rs src/archive.rs src/record_stage.rs src/zip_records.rs \
  src/lib.rs ||
  coverage_failure "native library differs from required sources"

# The scoped runner executes both declared proof roots as separate operations.
if [[ "$phase" == --native ]]; then exit 0; fi

src=crates/cache/src
tests=crates/cache-tests/tests
included="$tests/../../cache/src"
prove verify.cache-planner "$src/verified_planner.rs"
prove verify.cache-planner-tests "$tests/verified_planner.rs"

admit_proof verify.cache-planner "$src/verified_planner.rs" "$src/archive.rs" "$src/files.rs" "$src/record_stage.rs" "$src/zip_records.rs" "$src/cli.rs" "$src/retention.rs" "$src/verified_cli.rs" "$src/verified_content.rs" \
  "$src/attempt.rs" "$src/recovery.rs" "$src/probe.rs" "$src/verified_text.rs" "$src/document.rs" "$src/content.rs" "$src/lib.rs"
admit_proof verify.cache-planner-tests "$tests/verified_planner.rs" "$included/verified_planner.rs" \
  "$included/archive.rs" "$included/files.rs" "$included/record_stage.rs" "$included/zip_records.rs" "$included/cli.rs" "$included/retention.rs" "$included/verified_cli.rs" "$included/verified_content.rs" "$included/attempt.rs" \
  "$included/recovery.rs" "$included/probe.rs" "$included/verified_text.rs" "$included/document.rs" "$included/content.rs" "$included/lib.rs" "$tests/continuity.rs" \
  "$tests/keys.rs" "$tests/support/probe.rs" "$tests/recovery.rs" "$tests/custody.rs" "$tests/support/cache_host.rs" "$tests/support/mock_inventory.rs"
