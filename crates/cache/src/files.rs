//! Cache input bytes, keys and paths in the host checkout.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// A path lookup and the opened handle must both denote regular files.
pub fn read_regular<F, T, O, M, R, E>(lookup: Result<bool, String>, open: O,
    metadata: M, read: R, wrong_type: E) -> (out: Result<T, String>)
    where O: FnOnce() -> Result<F, String>, M: FnOnce(&F) -> Result<bool, String>,
        R: FnOnce(F) -> Result<T, String>, E: FnOnce() -> String,
    requires open.requires(()), wrong_type.requires(()),
        forall|f: &F| metadata.requires((f,)), forall|f: F| read.requires((f,)),
    ensures match lookup {
        Err(e) => out == Err::<T, String>(e),
        Ok(false) => out matches Err(e) && wrong_type.ensures((), e),
        Ok(true) => exists|opened: Result<F, String>| #[trigger] open.ensures((), opened) &&
            match opened {
                Err(e) => out == Err::<T, String>(e),
                Ok(file) => exists|observed: Result<bool, String>|
                    #[trigger] metadata.ensures((&file,), observed) &&
                    match observed {
                        Err(e) => out == Err::<T, String>(e),
                        Ok(false) => out matches Err(e) && wrong_type.ensures((), e),
                        Ok(true) => read.ensures((file,), out),
                    },
            },
    },
{
    if !lookup? { return Err(wrong_type()); }
    let opened = open();
    assert(open.ensures((), opened));
    let file = opened?;
    let observed = metadata(&file);
    assert(metadata.ensures((&file,), observed));
    if !observed? { return Err(wrong_type()); }
    read(file)
}

/// Rust paths on the supported Unix hosts admit internal empty and dot components.
pub open spec fn invalid_relative_byte(raw: Seq<u8>, i: int) -> bool
    recommends 0 <= i < raw.len(),
{
    raw[i] == 0 || raw[i] == 10 || raw[i] == 13 || raw[i] == 92
    || (raw[i] == 46 && (i == 0 || raw[i - 1] == 47)
        && i + 1 < raw.len() && raw[i + 1] == 46
        && (i + 2 == raw.len() || raw[i + 2] == 47))
}

pub open spec fn host_relative(raw: Seq<u8>) -> bool {
    raw.len() > 0 && raw[0] != 47
    && !(raw[0] == 46 && (raw.len() == 1 || raw[1] == 47))
    && forall|i:int| 0 <= i < raw.len() ==> !invalid_relative_byte(raw, i)
}

pub fn accepts_relative(raw: &[u8]) -> (accepted: bool)
    ensures accepted == host_relative(raw@),
{
    if raw.len() == 0 || raw[0] == 47
        || (raw[0] == 46 && (raw.len() == 1 || raw[1] == 47))
    { return false; }

    let mut i = 0;
    while i < raw.len()
        invariant i <= raw.len(),
            forall|j:int| 0 <= j < i ==> !invalid_relative_byte(raw@, j),
        decreases raw.len() - i,
    {
        let byte = raw[i];
        if byte == 0 || byte == 10 || byte == 13 || byte == 92
            || (byte == 46 && (i == 0 || raw[i-1] == 47)
                && raw.len() - i >= 2 && raw[i+1] == 46
                && (raw.len() - i == 2 || raw[i+2] == 47))
        {
            assert(invalid_relative_byte(raw@, i as int));
            return false;
        }
        i += 1;
    }
    true
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::{ComponentError, admit_component, publication_target};
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 64dc7c2a385c8588954869cc40fc89cb4924a418b3de02acc8e81f3c6f0fe037 Use the sha2 library and hex encoder on the original bytes.
pub fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6daeee16afd56f556925303ef4b86d66a21e7d9c749715338e369c5a0014cb0 Apply JCS serialization before hashing the resulting bytes.
pub fn digest<T: Serialize>(input: &T) -> Result<String, String> {
    serde_jcs::to_vec(input)
        .map(|raw| sha256(&raw))
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 096581b72086075e4ced69c7fc9444a24d1b4efcfa30bbdf92256ccc0e17cd03 Supply metadata, the opened file and streaming SHA-256 to read_regular. Format the original path and IO error.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    read_regular(
        fs::metadata(path)
            .map(|m| m.is_file())
            .map_err(|e| format!("{}: {e}", path.display())),
        || fs::File::open(path).map_err(|e| format!("{}: {e}", path.display())),
        |file| {
            file.metadata()
                .map(|m| m.is_file())
                .map_err(|e| e.to_string())
        },
        |mut file| {
            let mut hash = digest_io::IoWrapper(Sha256::new());
            let size = io::copy(&mut file, &mut hash).map_err(|e| e.to_string())?;
            Ok((hex::encode(hash.0.finalize()), size))
        },
        || format!("not a regular input file: {}", path.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c1f3f1bcf77b75c69a88d73e740c48795a6883dc90cc8c18e995f819598564e Format the host path error returned for rejected accepts_relative bytes.
pub fn relative_path(value: &str) -> Result<(), String> {
    if !accepts_relative(value.as_bytes()) {
        return Err(format!("invalid relative path: {value:?}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c234471ba67349a88d83de8e5793a71ebcabe840b76bcaf9113ed55e664775c3 Walk native path components and feed symlink metadata to admit_component.
fn checked(root: &Path, relative: &str, publication: bool) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let mut path = root.to_path_buf();
    let mut parts = Path::new(relative).components().peekable();
    while let Some(part) = parts.next() {
        path.push(part);
        let observation = fs::symlink_metadata(&path)
            .map(|meta| (meta.is_symlink(), meta.is_dir(), meta.is_file()))
            .map_err(|error| (error.kind() as u32, error));
        admit_component(
            observation,
            io::ErrorKind::NotFound as u32,
            publication,
            parts.peek().is_some(),
        )
        .map_err(|error| match error {
            ComponentError::Link => format!("symlink path is not allowed: {}", path.display()),
            ComponentError::Parent => {
                format!("publication parent is not a directory: {}", path.display())
            }
            ComponentError::Destination => {
                format!("publication destination is not a file: {}", path.display())
            }
            ComponentError::Observation(original) => original.to_string(),
        })?;
    }
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 73d28b7159acfda03b88ffefb6995af6d222356143fca4a3cfc7bb6973fbee27 Call the native path walk in input mode.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    checked(root, relative, false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 497bb48224d5214e55f96a1a47d6a219ad40143992ca4e380d59c7d626308294 Provide publication_target with the native path walk and parent directory creation.
pub fn prepare_publication(root: &Path, relative: &str) -> Result<PathBuf, String> {
    publication_target(
        (),
        |(), publication| ((), checked(root, relative, publication)),
        |(), target| {
            let result = target
                .parent()
                .ok_or_else(|| "publication destination has no parent".to_string())
                .and_then(|parent| fs::create_dir_all(parent).map_err(|e| e.to_string()));
            ((), result)
        },
    )
    .1
}
