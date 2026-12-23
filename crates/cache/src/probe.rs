#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{confirmed_probe, probe_path_end, single_absolute_path};
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::{confirmed_probe, probe_path_end};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
#[derive(Clone, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum ResultKind {
    Stdout,
    FilePath,
}

#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
struct EnvironmentValue<D> {
    sha256: D,
    length: usize,
}

fn environment_value<'a,D,H:FnOnce(&'a [u8])->D>(bytes:&'a [u8], hash:H)
    -> (out: EnvironmentValue<D>)
    requires hash.requires((bytes,)),
    ensures hash.ensures((bytes,),out.sha256), out.length == bytes.len(),
{
    EnvironmentValue { sha256: hash(bytes), length: bytes.len() }
}

/// Only a file-path probe interprets stdout. Keep the receipt on every
/// failure and pass the validated byte boundary to the native resolver.
fn probe_output<'a,S,E,D,B,F>(kind:&ResultKind, observation:S, bytes:&'a [u8],
    decode:D, bad_path:B, file:F) -> (out:Result<S,E>)
    where D:FnOnce(&'a [u8])->Result<&'a str,E>, B:FnOnce()->E,
        F:FnOnce(S,&'a str,usize)->Result<S,E>,
    requires decode.requires((bytes,)), bad_path.requires(()),
        forall|value:&'a str,end:usize| file.requires((observation,value,end)),
    ensures match kind {
        ResultKind::Stdout => out == Ok::<S,E>(observation),
        ResultKind::FilePath => exists|decoded:Result<&'a str,E>|
            #[trigger] decode.ensures((bytes,),decoded) && match decoded {
                Err(e) => out == Err::<S,E>(e),
                Ok(value) => (exists|end:usize| single_absolute_path(value.spec_bytes(),end as int)
                    && #[trigger] file.ensures((observation,value,end),out))
                    || ((forall|i:int| !single_absolute_path(value.spec_bytes(),i))
                        && (out matches Err(e) && bad_path.ensures((),e))),
            },
    },
{
    if matches!(kind,ResultKind::Stdout) { return Ok(observation); }
    let decoded = decode(bytes);
    assert(decode.ensures((bytes,),decoded));
    let value = decoded?;
    match probe_path_end(value.as_bytes()) {
        Some(end) => {
            let result = file(observation,value,end);
            assert(file.ensures((observation,value,end),result));
            result
        },
        None => Err(bad_path()),
    }
}

/// The engine cannot acquire a command until its invocation is on record.
/// An engine error still counts as dispatched for recovery.
pub fn dispatch_probe<C, T, E, R, X>(command: Result<C, E>, record: R, execute: X)
    -> (out: (bool, Result<T, E>))
    where R: FnOnce(&C) -> Result<(), E>, X: FnOnce(C) -> Result<T, E>,
    requires forall|c: &C| record.requires((c,)), forall|c: C| execute.requires((c,)),
    ensures match command {
        Err(e) => out == (false, Err::<T, E>(e)),
        Ok(c) => exists|written: Result<(), E>| #[trigger] record.ensures((&c,), written)
            && match written {
                Err(e) => out == (false, Err::<T, E>(e)),
                Ok(()) => out.0 && execute.ensures((c,), out.1),
            },
    },
{
    let command = match command {
        Err(error) => return (false, Err(error)),
        Ok(command) => command,
    };
    let written = record(&command);
    assert(record.ensures((&command,), written));
    if let Err(error) = written { return (false, Err(error)); }
    let ghost prepared = command;
    let result = execute(command);
    assert(execute.ensures((prepared,), result));
    (true, result)
}

/// Keep a dispatch failure even when its own error receipt cannot be published.
pub fn dispatch_result<T, E, W>(invoked: bool, result: Result<T, E>, write: W)
    -> (out: Result<T, (E, Option<E>)>)
    where W: FnOnce(&E, &'static str, bool) -> Result<(), E>,
    requires forall|e: &E, phase: &'static str, launch: bool| write.requires((e, phase, launch)),
    ensures match result {
        Ok(value) => out == Ok::<T, (E, Option<E>)>(value),
        Err(e) => exists|recorded: Result<(), E>, phase: &'static str|
            #[trigger] write.ensures((&e, phase, invoked), recorded)
            && phase@ == if invoked { "unknown"@ } else { "not-dispatched"@ }
            && out == Err::<T, (E, Option<E>)>((e, match recorded {
                Ok(()) => None, Err(publication) => Some(publication),
            })),
    },
{
    let error = match result { Ok(value) => return Ok(value), Err(e) => e };
    let completion = if invoked { "unknown" } else { "not-dispatched" };
    let recorded = write(&error, completion, invoked);
    assert(write.ensures((&error, completion, invoked), recorded));
    Err((error, match recorded { Ok(()) => None, Err(publication) => Some(publication) }))
}

/// Publish before hashing. Bind the launch check to the digest handed to
/// the plan. A rejected launch cannot establish terminality or supply a key.
pub fn check_receipt<D, E, H, L, T>(publication: Result<(), E>, identity: H, launch: L,
    exit_code: i32, signal: Option<i32>, joined: bool, failed: bool, selected: T)
    -> (out: Result<(D, bool, Result<T, ProbeError<E>>), E>)
    where H: FnOnce() -> Result<D, E>, L: FnOnce(&D) -> Result<(), E>,
    requires identity.requires(()), forall|d: &D| launch.requires((d,)),
    ensures match publication {
        Err(e) => out == Err::<(D, bool, Result<T, ProbeError<E>>), E>(e),
        Ok(()) => match out {
            Err(e) => identity.ensures((), Err(e)),
            Ok((digest, unknown, admitted)) => identity.ensures((), Ok(digest))
                && exists|checked: Result<(), E>| #[trigger] launch.ensures((&digest,), checked)
                && unknown == (checked.is_err() || (exit_code < 0 && signal.is_none()) || !joined)
                && admitted == match checked {
                    Err(e) => Err(ProbeError::Launch(e)),
                    Ok(()) => if unknown { Err(ProbeError::Unknown) }
                        else if exit_code != 0 || failed { Err(ProbeError::Failed) }
                        else { Ok(selected) },
                },
        },
    },
{
    publication?;
    let digest = identity()?;
    let checked = launch(&digest);
    assert(launch.ensures((&digest,), checked));
    let (terminal, admitted) = admit_probe(checked, exit_code, signal, joined, failed, selected);
    Ok((digest, !terminal, admitted))
}

pub enum ProbeError<E> {
    Launch(E),
    Unknown,
    Failed,
}

/// Record terminality separately from whether this result may supply a cache key.
pub fn admit_probe<E, T>(
    launch: Result<(), E>, exit_code: i32, signal: Option<i32>, joined: bool,
    failed: bool, selected: T,
) -> (out: (bool, Result<T, ProbeError<E>>))
    ensures
        out.0 == (launch.is_ok() && (exit_code >= 0 || signal.is_some()) && joined),
        out.1 == match launch {
            Err(error) => Err(ProbeError::Launch(error)),
            Ok(()) => if !out.0 { Err(ProbeError::Unknown) }
                else if exit_code != 0 || failed { Err(ProbeError::Failed) }
                else { Ok(selected) },
        },
{
    let terminal = confirmed_probe(launch.is_ok(), exit_code, signal, joined);
    let result = match launch {
        Err(error) => Err(ProbeError::Launch(error)),
        Ok(()) => if !terminal { Err(ProbeError::Unknown) }
            else if exit_code != 0 || failed { Err(ProbeError::Failed) }
            else { Ok(selected) },
    };
    (terminal, result)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::retention::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::{collect_inputs, file_identity, inherited_value, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 53cf50488c10c623cfe150c841ffae2518b6d85bd5b8c8be270a5dbac957298a Supply process and owner IO to dispatch_probe and check_receipt. Encode environment_value, resolve the path selected by probe_output and publish the original digest.
pub fn observe(
    root: &Path,
    command: &CommandSpec,
    inherit: &[String],
    result: &ResultKind,
    attempt: &super::attempt::Attempt,
    input_id: &str,
) -> Result<(Value, Value), String> {
    let directory = attempt.directory.join(input_id);
    attempt.publication.create_directory(&directory)?;
    fs::File::open(&attempt.directory)
        .and_then(|f| f.sync_all())
        .map_err(|e| e.to_string())?;
    let original = format!("{}/{input_id}/process.json", attempt.relative);
    let intent = json!({"schema":"chrono-cache-probe-intent/v1","attempt":attempt.relative,
        "input":input_id,"command":command,"inherit":inherit,"result_kind":result,
        "stdin_sha256":sha256(&[]),"task_identity":null,"terminal_result":null,
        "launch":"launch.json","stdout":"stdout","stderr":"stderr",
        "wait":"original process engine native join; absent terminal result stays unknown"});
    attempt.record(&directory.join("intent.json"), &intent)?;
    let prepared = (|| {
        let mut command = command.clone();
        let (env, refreshed) = collect_inputs(
            command.env,
            inherit,
            &|_, _| false,
            &|name| {
                inherited_value(
                    std::env::var(name)
                        .map_err(|e| (matches!(e, std::env::VarError::NotPresent), e)),
                )
                .map_err(|e| format!("environment {name}: {e}"))
            },
            &|mut env, name, value| {
                env.insert(name.clone(), value);
                env
            },
        );
        refreshed?;
        command.env = env;
        let executable = command.program(root)?;
        let (executable_sha256, _) = file_identity(&executable)?;
        command.program = executable
            .to_str()
            .ok_or("non-UTF8 executable path")?
            .to_owned();
        Ok((command, executable_sha256))
    })();
    let (invoked, evaluated) = dispatch_probe(
        prepared,
        |(command, executable_sha256)| {
            attempt.record(
                &directory.join("invocation.json"),
                &json!({"command":command,"executable_sha256":executable_sha256}),
            )
        },
        |(command, executable_sha256)| {
            attempt.unknown.set(true);
            attempt
                .publication
                .execute(input_id, &command, &executable_sha256)
        },
    );
    let process = dispatch_result(invoked, evaluated, |error, completion, engine_invoked| {
        let record = json!({"error":error,"engine_invoked":engine_invoked,"returned_task_identity":null,
            "launch_original":if engine_invoked {json!({"path":"launch.json","availability":"not-assessed"})} else {Value::Null},
            "terminal_result":null,"completion":completion});
        attempt.record(&directory.join("error.json"), &record)
    })
    .map_err(|(error, publication)| match publication {
        Some(publication) => format!(
            "E_CACHE_PROBE: {error}; error publication: {publication}; attempt {}", attempt.relative
        ),
        None => format!("E_CACHE_PROBE: {error}; original {}/{input_id}/error.json", attempt.relative),
    })?;
    // Publish the actual receipt before evaluating launch, exit or file-path semantics.
    #[derive(Deserialize)]
    struct Process {
        exit_code: i32,
        exit_signal: Option<i32>,
        owned_work_joined: bool,
        failure: Option<String>,
        environment: BTreeMap<String, String>,
        executable: std::path::PathBuf,
        sha256: String,
        argv: Vec<String>,
        stdout_sha256: String,
        stdout_bytes: Vec<u8>,
        stderr_sha256: String,
        stderr_bytes: Vec<u8>,
    }
    let process_value = process;
    let process: Process =
        serde_json::from_value(process_value.clone()).map_err(|e| e.to_string())?;
    let receipt = directory.join("process.json");
    let published = attempt.record(&receipt, &process_value).map_err(|e|
        format!("E_CACHE_PROBE: original receipt publication: {e}; attempt {}; observed exit {} signal {:?}; original {original}", attempt.publication.id(), process.exit_code, process.exit_signal));
    let (original_digest, unknown, admitted) = check_receipt(
        published,
        || file_identity(&receipt).map(|(digest, _)| digest),
        |digest| {
            attempt
                .publication
                .session
                .launch(Path::new(&original), digest)
        },
        process.exit_code,
        process.exit_signal,
        process.owned_work_joined,
        process.failure.is_some(),
        result,
    )?;
    attempt.unknown.set(unknown);
    let result = admitted.map_err(|error| match error {
        ProbeError::Launch(error) => format!("E_CACHE_PROBE: {error}; original {original}"),
        ProbeError::Unknown => {
            format!("E_CACHE_PROBE: original process terminality unknown; original {original}")
        }
        ProbeError::Failed => format!(
            "E_CACHE_PROBE: exit {}, failure {:?}; original {original}",
            process.exit_code, process.failure
        ),
    })?;
    let environment: BTreeMap<_, _> = process
        .environment
        .iter()
        .map(|(name, value)| (name, environment_value(value.as_bytes(), sha256)))
        .collect();
    let observed = json!({"executable":process.executable,"executable_sha256":process.sha256,
        "argv":process.argv,"environment":environment,"exit_code":process.exit_code,
        "stdout_sha256":process.stdout_sha256,"stdout_length":process.stdout_bytes.len(),
        "stderr_sha256":process.stderr_sha256,"stderr_length":process.stderr_bytes.len()});
    let observed = probe_output(
        result,
        observed,
        &process.stdout_bytes,
        |bytes| {
            std::str::from_utf8(bytes)
                .map_err(|e| format!("E_CACHE_PROBE: path encoding: {e}; original {original}"))
        },
        || format!("E_CACHE_PROBE: expected one absolute file path; original {original}"),
        |mut observed, value, end| {
            let actual = fs::canonicalize(&value[..end])
                .map_err(|e| format!("E_CACHE_PROBE: {e}; original {original}"))?;
            let (digest, length) = file_identity(&actual)
                .map_err(|e| format!("E_CACHE_PROBE: {e}; original {original}"))?;
            observed["file"] = json!({"path":actual,"sha256":digest,"length":length});
            Ok(observed)
        },
    )?;
    Ok((
        observed,
        json!({"path":original,"sha256":original_digest,"attempt_id":attempt.publication.id()}),
    ))
}
