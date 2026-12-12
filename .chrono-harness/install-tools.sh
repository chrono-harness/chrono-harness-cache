#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-distribution-linux-x86_64 ;;
    'Linux aarch64') asset=chrono-distribution-linux-aarch64 ;;
    'Darwin arm64') asset=chrono-distribution-macos-aarch64 ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
case $0 in
    */*) directory=${0%/*}; directory=${directory:-/} ;;
    *) directory=. ;;
esac
CHRONO_PUBLIC_SH_ENTRY=$0 exec "$directory/installer/$asset" install-mise --host-root . --request-root "$directory/installer" --request request.json
