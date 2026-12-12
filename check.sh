#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-host-bootstrap-linux-x86_64 ;;
    'Darwin arm64') asset=chrono-host-bootstrap-macos-aarch64 ;;
    *) echo 'Unsupported runner platform' >&2; exit 1 ;;
esac
# Bash translates these catalog keys as it reads the input. Keep the caller's environment.
saved_domain=${TEXTDOMAIN-}
saved_lang=${LANG-}
TEXTDOMAIN=bash
[[ $OSTYPE != darwin* || -n $saved_lang ]] || LANG=UTF-8
shopt -s noexpand_translation 2>/dev/null || :
messages=($" line " "%s: "$"line %d: " $"command not found" $"%s: not found")
TEXTDOMAIN=$saved_domain
LANG=$saved_lang
exec ".chrono-harness/ci/seeds/$asset" component-check-v1 "$0" "${BASH_VERSINFO[0]}" --bash-messages "${messages[@]}" .chrono-harness/ci/native-check.json "$@"
