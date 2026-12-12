#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-distribution-linux-x86_64 ;;
    'Darwin arm64') asset=chrono-distribution-macos-aarch64 ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
CHRONO_PUBLIC_SH_ENTRY=$0 exec ".chrono-harness/installer/$asset" install-mise --host-root . --request .chrono-harness/installer/request.json
