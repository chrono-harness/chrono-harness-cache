//! Run the checkout command with its caller-visible script name.
#[cfg(not(verus_keep_ghost))]
use std::{env, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary b6346653d59a3664c5947853202cce12da7fc0bf2da899abf5b3443e7b08da88 Read OS arguments and convert prepare_entry's status into ExitCode.
fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    ExitCode::from(chrono_cache::verified_planner::cli::prepare_entry(
        args.next(),
        |script| {
            chrono_cache::verified_planner::prepare_cargo::run(&script, &args.collect::<Vec<_>>())
        },
    ))
}
