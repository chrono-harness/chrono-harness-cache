#[cfg(not(verus_keep_ghost))]
// verus-boundary 62d25ecc27bd04554672230e688d327985fd47d966a55c994d4474904798c27b Convert the CLI process status into the standard library ExitCode.
fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(chrono_cache::cli::main())
}
