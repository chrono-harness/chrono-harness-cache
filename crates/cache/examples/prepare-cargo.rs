//! Run the checkout command with its caller-visible script name.
use std::{env, process::ExitCode};

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let Some(script) = args.next() else {
        return ExitCode::from(2);
    };
    ExitCode::from(chrono_cache::verified_planner::prepare_cargo::run(
        &script,
        &args.collect::<Vec<_>>(),
    ))
}
