//! Producer-bound inventories for explicitly opted-in primary-checkout caches.
//! Inventories describe output bytes; they contain no cached execution verdicts.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum ContentEntry { File, Symlink, Directory, Unsupported }

pub fn content_entry(file: bool, symlink: bool, directory: bool) -> (entry: ContentEntry)
    ensures entry == if file { ContentEntry::File }
        else if symlink { ContentEntry::Symlink }
        else if directory { ContentEntry::Directory }
        else { ContentEntry::Unsupported },
{
    if file { ContentEntry::File }
    else if symlink { ContentEntry::Symlink }
    else if directory { ContentEntry::Directory }
    else { ContentEntry::Unsupported }
}

/// Only the root's producer marker is excluded from its own inventory.
pub fn include_content_child(at_root: bool, is_marker: bool) -> (include: bool)
    ensures include == !(at_root && is_marker),
{
    !(at_root && is_marker)
}

/// Seal and recovery compare the same rebuilt plan after carrying forward its recorded planner.
pub fn compare_rebuilt_plan<T, P, E, B, C>(
    rebuilt: Result<T, E>, original_planner: P, bind: B, compare: C,
) -> (out: Result<bool, E>)
    where B: FnOnce(T, P) -> T, C: FnOnce(T) -> bool,
    requires forall|t: T, p: P| bind.requires((t,p)), forall|t: T| compare.requires((t,)),
    ensures match rebuilt {
        Err(error) => out == Err::<bool, E>(error),
        Ok(t) => exists|bound: T| #[trigger] bind.ensures((t, original_planner), bound)
            && match out { Ok(b) => compare.ensures((bound,), b), _ => false },
    },
{
    match rebuilt {
        Err(error) => Err(error),
        Ok(value) => {
            let bound = bind(value, original_planner);
            assert(bind.ensures((value, original_planner), bound));
            Ok(compare(bound))
        }
    }
}

pub open spec fn seal_output_result<S, W, E, H, P>(
    initial: S, opened: Result<W, E>, complete: bool, handoff: H, publish: P,
    out: (S, Result<(), E>),
) -> bool
    where H: FnOnce(S) -> (S, Result<(), E>), P: FnOnce(S, W) -> (S, Result<(), E>),
{
    match opened {
        Err(error) => out == (initial, Err::<(), E>(error)),
        Ok(writer) if !complete => publish.ensures((initial, writer), out),
        Ok(writer) => exists|state: S, result: Result<(), E>|
            #[trigger] handoff.ensures((initial,), (state, result))
            && match result {
                Err(error) => out == (state, Err::<(), E>(error)),
                Ok(()) => publish.ensures((state, writer), out),
            },
    }
}

/// An open error still precedes custody, and no save flags precede custody.
pub fn publish_seal_outputs<S, W, E, H, P>(
    state: S, opened: Result<W, E>, complete: bool, handoff: H, publish: P,
) -> (out: (S, Result<(), E>))
    where H: FnOnce(S) -> (S, Result<(), E>), P: FnOnce(S, W) -> (S, Result<(), E>),
    requires opened.is_ok() && complete ==> handoff.requires((state,)),
        forall|s: S, w: W| publish.requires((s, w)),
    ensures seal_output_result(state, opened, complete, handoff, publish, out),
{
    let writer = match opened {
        Err(error) => return (state, Err(error)),
        Ok(writer) => writer,
    };
    if !complete { return publish(state, writer); }
    let ghost initial = state;
    let (state, result) = handoff(state);
    assert(handoff.ensures((initial,), (state, result)));
    match result {
        Err(error) => (state, Err(error)),
        Ok(()) => publish(state, writer),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{decode, file_identity, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, io::Write, path::Path, time::Instant};

#[cfg(not(verus_keep_ghost))]
pub(crate) const MARKER: &str = ".chrono-cache-content-v1.json";
#[cfg(not(verus_keep_ghost))]
pub(crate) const METHOD: &str = "producer-manifest/v1";

#[cfg(not(verus_keep_ghost))]
fn content_manifest(
    cache: &str,
    producer: &Value,
    key: impl serde::Serialize,
    artifact_id: &str,
    artifact: &Value,
    files: &Value,
) -> Value {
    json!({"schema":METHOD,"cache":cache,"producer":producer,"key":key,
        "artifact_id":artifact_id,"artifact":artifact,"files":files})
}

#[cfg(not(verus_keep_ghost))]
fn inventory(root: &Path) -> Result<Value, String> {
    fn visit(
        root: &Path,
        relative: &Path,
        files: &mut BTreeMap<String, Value>,
    ) -> Result<(), String> {
        let path = root.join(relative);
        let metadata = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let key = relative
            .to_str()
            .ok_or("non-UTF8 cache content path")?
            .to_owned();
        let entry = content_entry(metadata.is_file(), metadata.is_symlink(), metadata.is_dir());
        let value = match entry {
            ContentEntry::File => {
                let (sha256, bytes) = file_identity(&path)?;
                #[cfg(unix)]
                let executable = {
                    use std::os::unix::fs::PermissionsExt;
                    metadata.permissions().mode() & 0o111
                };
                #[cfg(not(unix))]
                let executable = 0;
                json!({"kind":"file","sha256":sha256,"bytes":bytes,"executable":executable})
            }
            ContentEntry::Symlink => {
                let target = fs::read_link(&path).map_err(|e| e.to_string())?;
                json!({"kind":"symlink","target":target.to_str().ok_or("non-UTF8 cache symlink")?})
            }
            ContentEntry::Directory => json!({"kind":"directory"}),
            ContentEntry::Unsupported => {
                return Err(format!(
                    "unsupported cache content type: {}",
                    path.display()
                ));
            }
        };
        files.insert(key, value);
        if matches!(entry, ContentEntry::Directory) {
            for child in fs::read_dir(path).map_err(|e| e.to_string())? {
                let child = child.map_err(|e| e.to_string())?;
                if !include_content_child(
                    relative.as_os_str().is_empty(),
                    child.file_name() == MARKER,
                ) {
                    continue;
                }
                visit(root, &relative.join(child.file_name()), files)?;
            }
        }
        Ok(())
    }
    if !fs::symlink_metadata(root)
        .map_err(|e| e.to_string())?
        .is_dir()
    {
        return Err("cache artifact must be a physical directory".into());
    }
    let mut files = BTreeMap::new();
    visit(root, Path::new(""), &mut files)?;
    Ok(json!(files))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches_registered_plan(
    root: &Path,
    config: &super::Config,
    consumer: &str,
    plan: &Value,
) -> Result<bool, String> {
    compare_rebuilt_plan(
        super::prepare_with_inputs(root, config, consumer, Some(&plan["inputs"])),
        &plan["planner"],
        |mut expected, planner| {
            expected["planner"] = planner.clone();
            expected
        },
        |expected| expected == *plan,
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn revalidate(
    root: &Path,
    config_path: &str,
    plan: &Value,
) -> Result<super::Config, String> {
    if !config_path.starts_with(".chrono-harness/") {
        return Err("E_CACHE_CONTENT: expected host registration".into());
    }
    let config: super::Config =
        decode(&fs::read(no_symlink_parents(root, config_path)?).map_err(|e| e.to_string())?)?;
    let consumer = plan["consumer"]
        .as_str()
        .ok_or("E_CACHE_CONTENT: consumer missing")?;
    if !matches_registered_plan(root, &config, consumer, plan)? {
        return Err("E_CACHE_CONTENT: plan differs from current registration or host".into());
    }
    super::attempt::validate(root, plan, false)?;
    Ok(config)
}

/// Keep the producer manifest and observed inventory before recovery removes outputs.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn verify(
    root: &Path,
    directory: &str,
    id: &str,
    cache: &Value,
    matched: &str,
) -> Result<Value, String> {
    let start = Instant::now();
    let mut observations = BTreeMap::new();
    let mut valid = true;
    for (artifact_id, artifact) in cache["artifacts"]
        .as_object()
        .ok_or("E_CACHE_CONTENT: artifacts missing")?
    {
        let target = super::path(
            root,
            artifact["path"]
                .as_str()
                .ok_or("E_CACHE_CONTENT: artifact path")?,
        )?;
        let observed = inventory(&target);
        let marker = target.join(MARKER);
        // Refuse a linked marker; reading it must never follow an archive-supplied link.
        let raw = match fs::symlink_metadata(&marker) {
            Ok(metadata) if metadata.is_file() => fs::read(&marker).map_err(|e| e.to_string()),
            Ok(_) => Err("manifest is not a regular file".into()),
            Err(e) => Err(e.to_string()),
        };
        let mut row =
            json!({"observed":observed.as_ref().ok(),"observation_error":observed.as_ref().err()});
        let decoded = match raw {
            Ok(raw) => {
                row["manifest_original"] = json!(super::retain_original(
                    root,
                    directory,
                    "content-manifest",
                    &raw
                )?);
                decode::<Value>(&raw)
            }
            Err(error) => Err(error),
        };
        if let Err(error) = &decoded {
            row["manifest_error"] = json!(error);
        }
        let matches = super::verified_planner::content_preflight::observe_manifest(
            &mut valid,
            observed.as_ref().ok(),
            decoded.as_ref().ok(),
            |files, marker| {
                *marker
                    == content_manifest(
                        id,
                        &cache["producer"],
                        matched,
                        artifact_id,
                        artifact,
                        files,
                    )
            },
        );
        row["status"] = json!(if matches { "matched" } else { "unusable" });
        observations.insert(artifact_id, row);
    }
    let raw = serde_json::to_vec(&json!({"schema":METHOD,"cache":id,"producer":cache["producer"],"matched_key":matched,"artifacts":observations})).map_err(|e| e.to_string())?;
    let original = super::retain_original(root, directory, "content-verification", &raw)?;
    Ok(
        json!({"method":METHOD,"status":if valid {"matched"} else {"unusable"},"original":original,
        "elapsed_seconds":start.elapsed().as_secs_f64(),"measurement":"wall-clock inventory, manifest read and evidence publication"}),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let mut options = BTreeMap::new();
    for pair in args.chunks(2) {
        if pair.len() != 2
            || ![
                "--host-root",
                "--config",
                "--plan",
                "--cache",
                "--steps-env",
                "--work",
                "--bootstrap",
                "--save-caches",
                "--save-after-bootstrap",
                "--github-output",
            ]
            .contains(&pair[0].as_str())
            || options.insert(pair[0].as_str(), pair[1].as_str()).is_some()
        {
            return Err("E_CACHE_CONTENT: invalid or duplicate seal option".into());
        }
    }
    let required = |key| {
        options
            .get(key)
            .copied()
            .ok_or_else(|| format!("E_CACHE_CONTENT: missing {key}"))
    };
    let root = fs::canonicalize(required("--host-root")?).map_err(|e| e.to_string())?;
    let _activity = crate::retention::Session::scope(&root)?;
    let plan_path = required("--plan")?;
    if !plan_path.starts_with(".chrono-harness/state/") {
        return Err("E_CACHE_CONTENT: expected retained state plan".into());
    }
    let plan_raw = fs::read(no_symlink_parents(&root, plan_path)?).map_err(|e| e.to_string())?;
    let plan: Value = decode(&plan_raw)?;
    revalidate(&root, required("--config")?, &plan)?;
    let current = super::current_executable_identity()?;
    if !super::verified_planner::matches_planner_identity(
        plan["planner"]["sha256"].as_str(),
        plan["planner"]["version"].as_str(),
        current["sha256"].as_str(),
        current["version"].as_str(),
    ) {
        return Err("E_CACHE_CONTENT: seal executable differs from planner".into());
    }
    let steps_raw = std::env::var(required("--steps-env")?).map_err(|e| e.to_string())?;
    let steps: Value = decode(steps_raw.as_bytes())?;
    let directory = plan_path
        .rsplit_once('/')
        .ok_or("E_CACHE_CONTENT: plan directory")?
        .0
        .to_owned()
        + "/";
    let saves: Option<Vec<String>> = options
        .get("--save-caches")
        .map(|s| decode(s.as_bytes()))
        .transpose()?;
    let bootstrap_saves: Vec<String> = options
        .get("--save-after-bootstrap")
        .map(|s| decode(s.as_bytes()))
        .transpose()?
        .unwrap_or_default();
    let caches = plan["caches"]
        .as_object()
        .ok_or("E_CACHE_CONTENT: caches missing")?;
    for ids in [saves.as_deref().unwrap_or_default(), &bootstrap_saves] {
        let mut seen = std::collections::BTreeSet::new();
        if ids
            .iter()
            .any(|id| !caches.contains_key(id) || !seen.insert(id))
        {
            return Err("E_CACHE_CONTENT: invalid cache selection".into());
        }
    }
    if options
        .get("--cache")
        .is_some_and(|id| !caches.contains_key(*id))
    {
        return Err("E_CACHE_CONTENT: unknown cache".into());
    }
    let mut report = json!({"schema":"chrono-cache-seal/v1","plan":{"path":plan_path,"sha256":crate::sha256(&plan_raw)},
        "native_steps":super::retain_original(&root,&directory,"producer-steps",steps_raw.as_bytes())?,"caches":{}});
    let mut outputs = String::new();
    for (index, (id, cache)) in caches.iter().enumerate() {
        if cache["content_verification"] != METHOD
            || options
                .get("--cache")
                .is_some_and(|selected| *selected != id)
            || saves.as_ref().is_some_and(|saves| !saves.contains(id))
        {
            continue;
        }
        let work = if bootstrap_saves.contains(id) {
            required("--bootstrap")?
        } else {
            required("--work")?
        };
        let outcome = steps[work]["outcome"].as_str();
        if !super::verified_planner::producer_can_seal(cache["save_on_failure"] == true, outcome) {
            return Err(format!(
                "E_CACHE_CONTENT: producer step {work} has no accepted outcome for {id}: {outcome:?}"
            ));
        }
        // A scoped check may not produce every statically declared cache.
        // Check all roots before publishing any marker for this cache.
        let artifacts = cache["artifacts"].as_object().map(|artifacts| {
            artifacts
                .iter()
                .map(|(id, artifact)| (id.as_str(), artifact["path"].as_str()))
                .collect::<Vec<_>>()
        });
        use super::verified_planner::content_preflight::{ArtifactIo, with_artifacts};
        let io = ArtifactIo {
            resolve: |(), relative: &str| ((), super::path(&root, relative)),
            observe: |(), target: &std::path::PathBuf| {
                (
                    (),
                    fs::symlink_metadata(target)
                        .map(|metadata| metadata.is_dir())
                        .map_err(|error| (error.kind() as u32, error)),
                )
            },
            error_text: |error: std::io::Error| error.to_string(),
            render: |parts: [&str; 4]| parts.concat(),
        };
        let (_, result) = with_artifacts(
            (),
            artifacts.as_deref(),
            std::io::ErrorKind::NotFound as u32,
            &io,
            |(), absent| {
                (
                    (),
                    Ok((
                        json!({"status":"unavailable","reason":"artifact-absent","producer":cache["producer"],"producer_step":work,"producer_outcome":outcome,"absent_artifacts":absent}),
                        String::new(),
                    )),
                )
            },
            |()| {
                (
                    (),
                    (|| {
                        let start = Instant::now();
                        let mut manifests = BTreeMap::new();
                        for (artifact_id, artifact) in cache["artifacts"]
                            .as_object()
                            .ok_or("E_CACHE_CONTENT: artifacts missing")?
                        {
                            let relative = artifact["path"]
                                .as_str()
                                .ok_or("E_CACHE_CONTENT: artifact path")?;
                            let target = super::path(&root, relative)?;
                            let files = inventory(&target)
                                .map_err(|e| format!("E_CACHE_CONTENT: {relative}: {e}"))?;
                            let manifest = content_manifest(
                                id,
                                &cache["producer"],
                                &cache["key"],
                                artifact_id,
                                artifact,
                                &files,
                            );
                            let raw = serde_json::to_vec(&manifest).map_err(|e| e.to_string())?;
                            // Publication validates marker and parent links; a failed seal never authorizes save.
                            let marker = crate::files::prepare_publication(
                                &root,
                                &format!("{}/{MARKER}", relative.trim_end_matches('/')),
                            )?;
                            fs::write(marker, &raw).map_err(|e| e.to_string())?;
                            manifests.insert(
                                artifact_id,
                                super::retain_original(
                                    &root,
                                    &directory,
                                    "producer-manifest",
                                    &raw,
                                )?,
                            );
                        }
                        Ok((
                            json!({"status":"sealed","producer":cache["producer"],"producer_step":work,"producer_outcome":outcome,"manifests":manifests,"elapsed_seconds":start.elapsed().as_secs_f64(),"measurement":"wall-clock content hashing and manifest publication"}),
                            format!("cache_{index}_sealed=true\n"),
                        ))
                    })(),
                )
            },
        );
        let (row, output) = result?;
        report["caches"][id] = row;
        outputs.push_str(&output);
    }
    let raw = serde_json::to_vec(&report).map_err(|e| e.to_string())?;
    let original = super::retain_original(&root, &directory, "producer-seal", &raw)?;
    let pointer = crate::files::prepare_publication(&root, &format!("{directory}seal.json"))?;
    fs::write(
        pointer,
        serde_json::to_vec(&original).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let opened = options
        .get("--github-output")
        .map(|output| {
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)
        })
        .transpose()
        .map_err(|e| e.to_string());
    publish_seal_outputs(
        (),
        opened,
        !options.contains_key("--cache"),
        |()| {
            // Validate the enrolled plan before releasing its attempt reference.
            // The enclosing read scope keeps both originals live throughout.
            let result = super::attempt::release_plan(&root, plan_path, &plan_raw)
                .and_then(|()| super::attempt::validate(&root, &plan, true));
            ((), result)
        },
        |(), writer| {
            let result = writer
                .map(|mut file| file.write_all(outputs.as_bytes()))
                .transpose()
                .map(|_| ())
                .map_err(|e| e.to_string());
            ((), result)
        },
    )
    .1?;
    Ok(
        serde_json::to_string(&json!({"report":original,"observation":report}))
            .map_err(|e| e.to_string())?
            + "\n",
    )
}
