//! 缓存命令采用真实 argv、派发结果及诊断子进程状态时的分支。
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CacheCommand {
    Zip, Combine, Stage, Install, Unpack, Pack, Index, FileKey, Seal, Recover, Plan, Unknown,
}

pub fn cache_command(name: Option<&str>) -> (out: CacheCommand)
    ensures out == match name {
        None => CacheCommand::Unknown,
        Some(value) => if value@ == "unpack-zip-records"@ { CacheCommand::Zip }
            else if value@ == "combine-record-batches"@ { CacheCommand::Combine }
            else if value@ == "stage-records"@ { CacheCommand::Stage }
            else if value@ == "install-groups"@ { CacheCommand::Install }
            else if value@ == "unpack-files"@ { CacheCommand::Unpack }
            else if value@ == "pack-files"@ { CacheCommand::Pack }
            else if value@ == "index-digest"@ { CacheCommand::Index }
            else if value@ == "file-key"@ { CacheCommand::FileKey }
            else if value@ == "seal"@ { CacheCommand::Seal }
            else if value@ == "recover"@ { CacheCommand::Recover }
            else if value@ == "plan"@ { CacheCommand::Plan }
            else { CacheCommand::Unknown },
    },
{
    match name {
        Some(value) if value == "unpack-zip-records" => CacheCommand::Zip,
        Some(value) if value == "combine-record-batches" => CacheCommand::Combine,
        Some(value) if value == "stage-records" => CacheCommand::Stage,
        Some(value) if value == "install-groups" => CacheCommand::Install,
        Some(value) if value == "unpack-files" => CacheCommand::Unpack,
        Some(value) if value == "pack-files" => CacheCommand::Pack,
        Some(value) if value == "index-digest" => CacheCommand::Index,
        Some(value) if value == "file-key" => CacheCommand::FileKey,
        Some(value) if value == "seal" => CacheCommand::Seal,
        Some(value) if value == "recover" => CacheCommand::Recover,
        Some(value) if value == "plan" => CacheCommand::Plan,
        _ => CacheCommand::Unknown,
    }
}

pub fn help_request(args: &[String]) -> (help: bool)
    ensures help == (args.len() == 1 && (args@[0]@ == "--help"@ || args@[0]@ == "-h"@)),
{
    args.len() == 1 && (args[0].as_str() == "--help" || args[0].as_str() == "-h")
}

pub fn preparation_request(command: &str) -> (prepare: bool)
    ensures prepare == (command@ == "prepare-cargo-v1"@),
{
    command == "prepare-cargo-v1"
}

/// Unix PATH fields include empty components, even after the last colon.
pub(crate) open spec fn component(path: Seq<u8>, start:int, end:int) -> bool {
    0 <= start <= end <= path.len()
    && (start == 0 || path[start-1] == 58)
    && (end == path.len() || path[end] == 58)
    && forall|k:int| start <= k < end ==> path[k] != 58
}

/// Inspect each field once in order. Do not observe the tail after a hit.
pub(crate) fn first_on_path<T, F:Fn(usize,usize)->Option<T>>(path:&[u8], inspect:F)
    -> (out:Option<T>)
    requires forall|i:usize,j:usize| i <= j <= path.len() ==> inspect.requires((i,j)),
    ensures match out {
        None => forall|i:usize,j:usize| component(path@,i as int,j as int)
            ==> inspect.ensures((i,j),None),
        Some(_) => exists|i:usize,j:usize| #[trigger] inspect.ensures((i,j),out)
            && component(path@,i as int,j as int)
            && forall|a:usize,b:usize| b < i && component(path@,a as int,b as int)
                ==> inspect.ensures((a,b),None),
    },
{
    let mut start = 0usize;
    let mut end = 0usize;
    loop
        invariant start <= end <= path.len(),
            forall|i:usize,j:usize| i <= j <= path.len() ==> inspect.requires((i,j)),
            start == 0 || path@[start-1] == 58,
            forall|k:int| start <= k < end ==> path@[k] != 58,
            forall|a:usize,b:usize| b < start && component(path@,a as int,b as int)
                ==> inspect.ensures((a,b),None),
        decreases path.len() - end,
    {
        if end == path.len() || path[end] == b':' {
            assert(component(path@,start as int,end as int));
            let found = inspect(start,end);
            if found.is_some() { return found; }
            assert forall|a:usize,b:usize| b <= end && component(path@,a as int,b as int)
                implies inspect.ensures((a,b),None) by {
                if b >= start {
                    if a < start { assert(path@[start-1] != 58); }
                    if a > start { assert(path@[a-1] != 58); }
                    assert(b == end);
                }
            }
            if end == path.len() { return None; }
            start = end + 1;
        }
        end += 1;
    }
}

pub fn launch_error(missing: bool) -> (code: u8)
    ensures code == if missing { 127int } else { 126int },
{
    if missing { 127 } else { 126 }
}

pub fn prepare_entry<T, F: FnOnce(T) -> u8>(script: Option<T>, run: F) -> (code: u8)
    requires forall|s:T| script == Some(s) ==> run.requires((s,)),
    ensures match script { None => code == 2, Some(s) => run.ensures((s,), code) },
{
    match script { None => 2, Some(s) => run(s) }
}


#[derive(Debug, PartialEq, Eq, Copy, Clone)]
pub enum CargoPreparation { Directory, CacheCheck, CacheLink, RunnerCheck, RunnerLink, Environment, Rustup, Done }

pub open spec fn preparation_index(stage: CargoPreparation) -> nat {
    match stage {
        CargoPreparation::Directory => 0, CargoPreparation::CacheCheck => 1,
        CargoPreparation::CacheLink => 2, CargoPreparation::RunnerCheck => 3,
        CargoPreparation::RunnerLink => 4, CargoPreparation::Environment => 5,
        CargoPreparation::Rustup => 6, CargoPreparation::Done => 7,
    }
}

/// Failed observations retain the original code. Success advances exactly once.
pub fn prepared(stage: CargoPreparation, code: u8) -> (next: Result<CargoPreparation, u8>)
    ensures code != 0 ==> next == Err::<CargoPreparation,u8>(code),
        code == 0 ==> next.is_ok(),
        code == 0 && stage != CargoPreparation::Done ==>
            preparation_index(next.unwrap()) == preparation_index(stage) + 1,
        stage == CargoPreparation::Done && code == 0 ==> next == Ok::<CargoPreparation,u8>(stage),
{
    if code != 0 { return Err(code); }
    use CargoPreparation::*;
    Ok(match stage {
        Directory => CacheCheck, CacheCheck => CacheLink, CacheLink => RunnerCheck,
        RunnerCheck => RunnerLink, RunnerLink => Environment, Environment => Rustup,
        Rustup | Done => Done,
    })
}

/// Every earlier stage completed successfully before a nonzero exit is returned.
pub fn run_preparation<F: Fn(CargoPreparation) -> u8>(run: F) -> (code: u8)
    requires forall|stage:CargoPreparation| run.requires((stage,)),
    ensures code == 0 ==> forall|stage:CargoPreparation| preparation_index(stage) < 7
        ==> run.ensures((stage,), 0u8),
        code != 0 ==> exists|stage:CargoPreparation| preparation_index(stage) < 7
            && run.ensures((stage,), code)
            && forall|earlier:CargoPreparation| preparation_index(earlier) < preparation_index(stage)
                ==> run.ensures((earlier,), 0u8),
{
    let mut stage = CargoPreparation::Directory;
    while !matches!(stage, CargoPreparation::Done)
        invariant forall|s:CargoPreparation| run.requires((s,)),
            forall|s:CargoPreparation| preparation_index(s) < preparation_index(stage)
                ==> run.ensures((s,), 0u8),
        decreases 7 - preparation_index(stage),
    {
        let exit = run(stage);
        match prepared(stage, exit) {
            Err(error) => {
                assert(run.ensures((stage,), error));
                return error;
            }
            Ok(next) => {
                assert forall|s:CargoPreparation| preparation_index(s) < preparation_index(next)
                    implies run.ensures((s,), 0u8) by {
                    if preparation_index(s) == preparation_index(stage) { assert(s == stage); }
                }
                stage = next;
            }
        }
    }
    0
}

/// 宿主解码 UTF-8；非法参数保留其原字节及两个坐标。
pub fn argument<'a>(index: usize, text: Option<&'a str>, bytes: &'a [u8])
    -> (out: Result<Option<&'a str>, (usize, Option<usize>, &'a [u8])>)
    ensures
        text.is_some() ==> out == Ok::<_, (usize, Option<usize>, &[u8])>(
            if index == 0 { None } else { text }
        ),
        text.is_none() ==> match out {
            Err((argv, arg, raw)) => argv == index && raw == bytes
                && match arg { None => index == 0, Some(i) => i + 1 == index },
            Ok(_) => false,
        },
{
    match text {
        Some(_) if index == 0 => Ok(None),
        Some(value) => Ok(Some(value)),
        None => Err((index, index.checked_sub(1), bytes)),
    }
}

/// 分发原文本到 stdout 或 stderr；业务错误继续交给可选的诊断会话。
pub fn output<T, S, O, E>(state: S, result: Result<T, T>, stdout: O, stderr: E)
    -> (out: (S, Result<u8, T>))
    where O: FnOnce(S, &T) -> S, E: FnOnce(S, &T) -> S,
    requires
        forall|s: S, t: &T| stdout.requires((s, t)),
        forall|s: S, t: &T| stderr.requires((s, t)),
    ensures
        match result {
            Ok(value) => stdout.ensures((state, &value), out.0) && out.1 == Ok::<u8, T>(0),
            Err(error) => stderr.ensures((state, &error), out.0) && out.1 == Err::<u8, T>(error),
        },
{
    match result {
        Ok(value) => (stdout(state, &value), Ok(0)),
        Err(error) => (stderr(state, &error), Err(error)),
    }
}

/// 未采用诊断时调用方传入空操作；写诊断本身失败时保留原始 I/O 错误。
pub fn finish_business<T, F, E>(result: Result<u8, T>, diagnose: F)
    -> (out: Result<u8, E>)
    where F: FnOnce(T) -> Result<(), E>,
    requires forall|error: T| diagnose.requires((error,)),
    ensures match result {
        Ok(code) => out == Ok::<u8, E>(code),
        Err(error) => exists|written: Result<(), E>| #[trigger] diagnose.ensures((error,), written)
            && match written {
                Ok(()) => out == Ok::<u8, E>(2),
                Err(io) => out == Err::<u8, E>(io),
            },
    },
{
    match result {
        Ok(code) => Ok(code),
        Err(error) => match diagnose(error) {
            Ok(()) => Ok(2),
            Err(io) => Err(io),
        },
    }
}

/// 诊断匹配业务退出码或明确报告失败；信号及其他退出保留原状态供 stderr 使用。
pub fn diagnostics_exit(business: u8, status: Option<i32>) -> (out: Result<u8, Option<i32>>)
    ensures
        status == Some(business as i32) ==> out == Ok::<u8, Option<i32>>(business),
        status == Some(2i32) ==> out == Ok::<u8, Option<i32>>(2),
        status != Some(business as i32) && status != Some(2i32)
            ==> out == Err::<u8, Option<i32>>(status),
{
    match status {
        Some(code) if code == business as i32 => Ok(business),
        Some(2) => Ok(2),
        other => Err(other),
    }
}

}
