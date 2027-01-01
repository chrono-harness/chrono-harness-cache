#!/bin/sh
set -eu

bad_target() {
    printf '%s\n' 'linked scratch requires a leased physical checkout' >&2
    exit 2
}
bad_producer() {
    printf '%s\n' 'cannot verify the selected native scratch producer' >&2
    exit 2
}

# Only the main checkout binds a tool. Scheduled runs have no mise on PATH.
[ "$#" = 1 ] || bad_target
root=$(pwd -P) || bad_target
binding=.chrono-harness/state/linked-scratch-producer
case $1 in
    --bind)
        metadata=$(command git rev-parse --absolute-git-dir) || bad_producer
        [ "$metadata" = "$root/.git" ] || bad_producer
        producer=$(command mise which chrono-host-bootstrap) || bad_producer ;;
    /*)
        [ -n "${CHRONO_PROCESS_FDS-}" ] && [ "$1" != "$root" ] || bad_target
        producer=$(command cat "$binding") || bad_producer ;;
    *) bad_target ;;
esac
case $producer in
    *'
'*) bad_producer ;;
    /*) ;;
    *) bad_producer ;;
esac

# Match the exact installer receipt on every dispatch, including after upgrades.
row=$(command grep '^chrono-host-bootstrap = ' .chrono-harness/state/tool-selection/versions.toml) || bad_producer
case $row in *'
'*) bad_producer ;; esac
version=${row#*\"}
version=${version%%\"*}
linux=${row#*sha256:}
linux=${linux%%\"*}
mac=${row##*sha256:}
mac=${mac%\"\]}
case $version in ''|*[!0-9A-Za-z.-]*) bad_producer ;; esac
case $linux$mac in *[!0-9a-f]*) bad_producer ;; esac
[ "${#linux}" = 64 ] && [ "${#mac}" = 64 ] &&
    [ "$row" = "chrono-host-bootstrap = [\"$version\", \"sha256:$linux\", \"sha256:$mac\"]" ] || bad_producer
platform=$(command uname -sm) || bad_producer
case $platform in
    'Darwin arm64')
        expected=$mac
        actual=$(command shasum -a 256 "$producer") || bad_producer ;;
    'Linux x86_64')
        expected=$linux
        actual=$(command sha256sum "$producer") || bad_producer ;;
    *) bad_producer ;;
esac
[ "${actual%% *}" = "$expected" ] || bad_producer

if [ "$1" = --bind ]; then
    temporary=$(command mktemp "$binding.XXXXXXXX") || bad_producer
    if printf '%s\n' "$producer" | command tee "$temporary" >/dev/null &&
        command mv -f "$temporary" "$binding"; then
        exit 0
    fi
    command rm -f "$temporary" || :
    bad_producer
fi

# Worktree holds both leases. Select no programs or settings from the target.
cd -P "$1" && [ "$(pwd -P)" = "$1" ] || bad_target
command "$producer" native-scratch maintain 86400
