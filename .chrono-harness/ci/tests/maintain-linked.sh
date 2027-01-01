#!/bin/sh
set -eu

# Exercise the deployed adapter with in-shell doubles at command boundaries.
exercise() (
    scenario=$1
    coordinator='/project with spaces'
    linked='/task with spaces/*'
    tool='/opt/tools with spaces/chrono-host-bootstrap'
    receipt=.chrono-harness/state/linked-scratch-producer
    linux=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
    mac=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
    here=$coordinator
    CHRONO_PROCESS_FDS=202,203
    export CHRONO_PROCESS_FDS
    set -- "$linked"
    case $scenario in
        bind*) set -- --bind; unset CHRONO_PROCESS_FDS ;;
        no_lock) unset CHRONO_PROCESS_FDS ;;
        no_path) set -- ;;
        relative) set -- relative ;;
        extra) set -- "$linked" another ;;
        self) set -- "$coordinator" ;;
    esac
    pwd() {
        [ "$#" = 1 ] && [ "$1" = -P ] || exit 90
        printf '%s\n' "$here"
    }
    cd() {
        [ "$#" = 2 ] && [ "$1" = -P ] && [ "$2" = "$linked" ] || exit 91
        if [ "$scenario" = gone ]; then return 1; fi
        here=$linked
        if [ "$scenario" = alias ]; then here=/replacement; fi
    }
    command() {
        if [ "$1" = tee ]; then
            [ "$#" = 2 ] && [ "$2" = "$receipt.test" ] || exit 92
            IFS= read -r input && [ "$input" = "$tool" ] || exit 93
            if [ "$scenario" = bind_write_error ]; then return 4; fi
        fi
        if IFS= read -r input || [ -n "$input" ]; then exit 94; fi
        case $1 in
            git)
                [ "$*" = 'git rev-parse --absolute-git-dir' ] || exit 95
                if [ "$scenario" = bind_linked ]; then printf '/other/.git/worktrees/task\n'
                else printf '%s/.git\n' "$coordinator"; fi ;;
            mise)
                [ "$*" = 'mise which chrono-host-bootstrap' ] || exit 96
                if [ "$scenario" = bind_missing ]; then return 1; fi
                printf '%s\n' "$tool" ;;
            cat)
                [ "$#" = 2 ] && [ "$2" = "$receipt" ] || exit 97
                case $scenario in
                    unbound) return 1 ;;
                    local) printf './chrono-host-bootstrap\n'; return ;;
                    ambiguous) printf '/other\n' ;;
                esac
                printf '%s\n' "$tool" ;;
            grep)
                [ "$here" = "$coordinator" ] && [ "$#" = 3 ] &&
                    [ "$2" = '^chrono-host-bootstrap = ' ] &&
                    [ "$3" = .chrono-harness/state/tool-selection/versions.toml ] || exit 98
                row="chrono-host-bootstrap = [\"0.2.2\", \"sha256:$linux\", \"sha256:$mac\"]"
                case $scenario in
                    no_receipt) return 1 ;;
                    duplicate) printf '%s\n' "$row" ;;
                    malformed) printf 'chrono-host-bootstrap = []\n'; return ;;
                esac
                printf '%s\n' "$row" ;;
            uname)
                [ "$*" = 'uname -sm' ] || exit 99
                case $scenario in
                    linux) printf 'Linux x86_64\n' ;;
                    unsupported) printf 'Linux aarch64\n' ;;
                    *) printf 'Darwin arm64\n' ;;
                esac ;;
            shasum|sha256sum)
                [ "$here" = "$coordinator" ] || exit 100
                if [ "$scenario" = linux ]; then
                    [ "$1" = sha256sum ] || exit 101
                    sum=$linux
                else
                    [ "$#" = 4 ] && [ "$1 $2 $3" = 'shasum -a 256' ] || exit 102
                    shift 2
                    sum=$mac
                fi
                [ "$#" = 2 ] && [ "$2" = "$tool" ] || exit 103
                case $scenario in
                    missing) return 1 ;;
                    bind_mismatch|replacement) sum=$linux ;;
                esac
                printf '%s  %s\n' "$sum" "$2" ;;
            mktemp)
                [ "$*" = "mktemp $receipt.XXXXXXXX" ] || exit 104
                printf '%s.test\n' "$receipt" ;;
            tee) printf '%s\n' "$tool" ;;
            mv)
                [ "$*" = "mv -f $receipt.test $receipt" ] || exit 105
                if [ "$scenario" = bind_rename_error ]; then return 1; fi
                printf 'published\n' ;;
            rm)
                [ "$*" = "rm -f $receipt.test" ] || exit 106
                printf 'discarded\n' ;;
            "$tool")
                [ "$#" = 4 ] && [ "$2" = native-scratch ] && [ "$4" = 86400 ] &&
                    [ "$here" = "$linked" ] && [ "$CHRONO_PROCESS_FDS" = 202,203 ] || exit 107
                case $3 in
                    maintain)
                        case $scenario in
                            linux|success) printf 'removed 1\n' ;;
                            retained) printf 'removed 0\n' ;;
                            failed) printf "partial\n"; printf 'producer failed\n' >&2; return 18 ;;
                            *) exit 108 ;;
                        esac ;;
                    *) exit 109 ;;
                esac ;;
            *) exit 110 ;;
        esac
    }
    . ./.chrono-harness/maintain-linked.sh
)

check() {
    actual=$(
        {
            result=0
            error=$(exercise "$1" </dev/null 2>&1 >&3) || result=$?
            printf '|%s|%s' "$result" "$error"
        } 3>&1
    )
    expected="${3:+$3
}|$2|$4"
    if [ "$actual" != "$expected" ]; then
        printf '%s expected "%s", got "%s"\n' "$1" "$expected" "$actual" >&2
        exit 1
    fi
}

bad='cannot verify the selected native scratch producer'
check bind 0 published ''
check bind_write_error 2 discarded "$bad"
check bind_rename_error 2 discarded "$bad"
for invalid in unbound local ambiguous unsupported no_receipt duplicate malformed missing replacement bind_missing bind_linked bind_mismatch; do
    check "$invalid" 2 '' "$bad"
done
for invalid in no_lock no_path relative extra self gone alias; do
    check "$invalid" 2 '' 'linked scratch requires a leased physical checkout'
done
check success 0 'removed 1' ''
check linux 0 'removed 1' ''
check retained 0 'removed 0' ''
check failed 18 partial 'producer failed'
