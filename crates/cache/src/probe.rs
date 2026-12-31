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
fn probe_output<'a,S,E,D,B,F>(bytes:&'a [u8], decode:D, bad_path:B, file:F) -> (out:Result<S,E>)
    where D:FnOnce(&'a [u8])->Result<&'a str,E>, B:FnOnce()->E,
        F:FnOnce(&'a str,usize)->Result<S,E>,
    requires decode.requires((bytes,)), bad_path.requires(()),
        forall|value:&'a str,end:usize| file.requires((value,end)),
    ensures exists|decoded:Result<&'a str,E>|
            #[trigger] decode.ensures((bytes,),decoded) && match decoded {
                Err(e) => out == Err::<S,E>(e),
                Ok(value) => (exists|end:usize| single_absolute_path(value.spec_bytes(),end as int)
                    && #[trigger] file.ensures((value,end),out))
                    || ((forall|i:int| !single_absolute_path(value.spec_bytes(),i))
                        && (out matches Err(e) && bad_path.ensures((),e))),
            },
{
    let decoded = decode(bytes);
    assert(decode.ensures((bytes,),decoded));
    let value = decoded?;
    match probe_path_end(value.as_bytes()) {
        Some(end) => {
            let result = file(value,end);
            assert(file.ensures((value,end),result));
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

/// Only file-path probes need the retained stdout to locate a physical input.
fn retained_probe_file<T, F: FnOnce() -> Result<T, String>>(kind: &ResultKind, read: F)
    -> (out: Result<Option<T>, String>)
    requires read.requires(()),
    ensures match kind {
        ResultKind::Stdout => out == Ok::<Option<T>, String>(None),
        ResultKind::FilePath => match out {
            Ok(Some(value)) => read.ensures((), Ok(value)),
            Err(error) => read.ensures((), Err(error)),
            Ok(None) => false,
        },
    },
{
    match kind {
        ResultKind::Stdout => Ok(None),
        ResultKind::FilePath => Ok(Some(read()?)),
    }
}

/// Refresh the physical command inputs on a copy of the original observation.
pub(crate) fn reobserve_fields<S, V, W>(
    prior: S, executable: V, digest: V, environment: V, file: Option<V>, write: &W,
) -> (out: S)
    where W: Fn(S, &'static str, V) -> S,
    requires forall|state: S, field: &'static str, value: V| write.requires((state, field, value)),
    ensures exists|with_executable: S|
        #[trigger] write.ensures((prior, "executable", executable), with_executable)
        && exists|with_digest: S|
            #[trigger] write.ensures((with_executable, "executable_sha256", digest), with_digest)
            && exists|with_environment: S|
                #[trigger] write.ensures((with_digest, "environment", environment), with_environment)
                && match file {
                    Some(identity) => write.ensures((with_environment, "file", identity), out),
                    None => out == with_environment,
                },
{
    let with_executable = write(prior, "executable", executable);
    assert(write.ensures((prior, "executable", executable), with_executable));
    let with_digest = write(with_executable, "executable_sha256", digest);
    assert(write.ensures((with_executable, "executable_sha256", digest), with_digest));
    let with_environment = write(with_digest, "environment", environment);
    assert(write.ensures((with_digest, "environment", environment), with_environment));
    match file {
        Some(identity) => write(with_environment, "file", identity),
        None => with_environment,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::retention::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::{collect_inputs, decode, file_identity, inherited_value, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary be4dfe46af76345a182d7fa2884965bd8f38e2e8bb6a7ccbf42b98f62684ce5c Read the declared inherited variables and executable, and pass them to collect_inputs and program resolution.
fn prepare_command(
    root: &Path,
    command: &CommandSpec,
    inherit: &[String],
) -> Result<(CommandSpec, String), String> {
    let mut command = command.clone();
    let (env, refreshed) = collect_inputs(
        command.env,
        inherit,
        &|_, _| false,
        &|name| {
            inherited_value(
                std::env::var(name).map_err(|e| (matches!(e, std::env::VarError::NotPresent), e)),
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
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 99c2ffe00eae2d3bd7c240e1c585b3590c1ed097a66d791ee8f2d773654775b0 Encode the ordered environment_value digests without exposing variable values.
fn observed_environment(environment: &BTreeMap<String, String>) -> Value {
    let values: BTreeMap<_, _> = environment
        .iter()
        .map(|(name, value)| (name, environment_value(value.as_bytes(), sha256)))
        .collect();
    json!(values)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9e928c747ec7a8b066712ebb687fd4b3acb146594e2119fa94dd06f44b68c278 Decode the retained stdout and supply the physical file identity for the byte range selected by probe_output.
fn observed_output(bytes: &[u8], original: &str) -> Result<Value, String> {
    probe_output(
        bytes,
        |bytes| {
            std::str::from_utf8(bytes)
                .map_err(|e| format!("E_CACHE_PROBE: path encoding: {e}; original {original}"))
        },
        || format!("E_CACHE_PROBE: expected one absolute file path; original {original}"),
        |value, end| {
            let actual = fs::canonicalize(&value[..end])
                .map_err(|e| format!("E_CACHE_PROBE: {e}; original {original}"))?;
            let (digest, length) = file_identity(&actual)
                .map_err(|e| format!("E_CACHE_PROBE: {e}; original {original}"))?;
            Ok(json!({"path":actual,"sha256":digest,"length":length}))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9dc9bd04677ca6954af78e9c4adbd665e27f0d65519225be0a8654dec82d0a31 Read the executable and environment without launching the probe. Verify and decode the retained file-path receipt. Supply current identities and field insertion to reobserve_fields.
pub(crate) fn reobserve(
    root: &Path,
    command: &CommandSpec,
    inherit: &[String],
    result: &ResultKind,
    prior: &Value,
) -> Result<Value, String> {
    #[derive(Deserialize)]
    struct CapturedOutput {
        stdout_bytes: Vec<u8>,
    }
    let (command, executable_sha256) = prepare_command(root, command, inherit)?;
    let selected = retained_probe_file(result, || {
        let original = prior["original"]["path"]
            .as_str()
            .ok_or("probe original missing")?;
        let expected = prior["original"]["sha256"]
            .as_str()
            .ok_or("probe original digest missing")?;
        let raw = fs::read(no_symlink_parents(root, original)?).map_err(|e| e.to_string())?;
        crate::content::check_seal_input(expected, Ok(sha256(&raw)), || {
            format!("probe original bytes changed: {original}")
        })?;
        let captured: CapturedOutput = decode(&raw)?;
        observed_output(&captured.stdout_bytes, original)
    })?;
    let observed = prior["observation"]
        .as_object()
        .ok_or("probe observation missing")?
        .clone();
    Ok(Value::Object(reobserve_fields(
        observed,
        json!(command.program),
        json!(executable_sha256),
        observed_environment(&command.env),
        selected,
        &|mut observation, field, value| {
            observation.insert(field.into(), value);
            observation
        },
    )))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e84adb146b3913704840e446962319cfb035308224cf4d71b2c7983740e65609 Supply process and owner IO to dispatch_probe and check_receipt. Encode the environment and the file observation selected by retained_probe_file.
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
    let prepared = prepare_command(root, command, inherit);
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
    let mut observed = json!({"executable":process.executable,"executable_sha256":process.sha256,
        "argv":process.argv,"environment":observed_environment(&process.environment),"exit_code":process.exit_code,
        "stdout_sha256":process.stdout_sha256,"stdout_length":process.stdout_bytes.len(),
        "stderr_sha256":process.stderr_sha256,"stderr_length":process.stderr_bytes.len()});
    if let Some(file) =
        retained_probe_file(result, || observed_output(&process.stdout_bytes, &original))?
    {
        observed["file"] = file;
    }
    Ok((
        observed,
        json!({"path":original,"sha256":original_digest,"attempt_id":attempt.publication.id()}),
    ))
}
