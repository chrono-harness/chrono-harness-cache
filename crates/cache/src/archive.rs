//! Pack selected cache files in caller order and publish the complete archive.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::text::exec_same_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::text::exec_same_text;

verus! {
pub open spec fn hex_digit(c: u8) -> bool { 48 <= c <= 57 || 97 <= c <= 102 }

pub fn fingerprint(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() == 64 && forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] bytes@[i])),
{
    if bytes.len() != 64 { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() == 64, forall|j:int| 0 <= j < i ==> hex_digit(#[trigger] bytes@[j]),
        decreases bytes.len()-i,
    {
        let c = bytes[i];
        if !(b'0' <= c && c <= b'9' || b'a' <= c && c <= b'f') { return false; }
        i += 1;
    }
    true
}

pub enum Member { InvalidManifest, InvalidType, Accept }

pub fn member(count: u64, named: bool, regular: bool, size: u64, limit: u64) -> (action: Member)
    ensures action == if count == 0 && !(named && regular && 0 < size <= limit) {
        Member::InvalidManifest
    } else if !regular { Member::InvalidType } else { Member::Accept },
{
    if count == 0 && !accepts_manifest(named, regular, size, limit) { Member::InvalidManifest }
    else if !regular { Member::InvalidType } else { Member::Accept }
}

pub fn accepted_group<T>(compatible: bool, id: T, absent: Vec<String>) -> (out: Option<(T,Vec<String>)>)
    ensures out == if compatible { Some((id,absent)) } else { None },
{
    if compatible { Some((id,absent)) } else { None }
}

pub fn same_created_entry(device: u64, inode: u64, expected_device: u64, expected_inode: u64)
    -> (ok: bool)
    ensures ok == (device == expected_device && inode == expected_inode),
{
    device == expected_device && inode == expected_inode
}

enum InstallLock {
    Blocking,
    Try,
}

/// Select the lock mode only for the documented install-groups argument forms.
fn select_install_lock(args: &[String]) -> (mode: Option<InstallLock>)
    ensures mode == if args@.len() >= 4 && args@[0]@ == "--stage"@ && args@[2]@ == "--host-root"@ {
        if args@.len() == 4 { Some(InstallLock::Blocking) }
        else if args@.len() == 5 && args@[4]@ == "--try-lock"@ { Some(InstallLock::Try) }
        else { None }
    } else { None },
{
    if args.len() < 4
        || !exec_same_text(args[0].as_str(), "--stage")
        || !exec_same_text(args[2].as_str(), "--host-root")
    {
        return None;
    }
    match args.len() {
        4 => Some(InstallLock::Blocking),
        5 if exec_same_text(args[4].as_str(), "--try-lock") => Some(InstallLock::Try),
        _ => None,
    }
}

/// Check the observed file length and identity on both sides of the streamed copy.
pub fn complete_member(expected: u64, unread: u64, final_size: u64, same_file: bool) -> (ok: bool)
    ensures ok == (unread == 0 && expected == final_size && same_file),
{
    unread == 0 && expected == final_size && same_file
}

/// Count a group as restorable only when each observed existing file matches.
pub fn group_compatible(compatible: bool, missing: bool, matches: bool) -> (ok: bool)
    ensures ok == (compatible && (missing || matches)),
{
    compatible && (missing || matches)
}

/// Only the designated regular manifest may open a staged archive.
pub fn accepts_manifest(named: bool, regular: bool, bytes: u64, limit: u64) -> (ok: bool)
    ensures ok == (named && regular && 0 < bytes <= limit),
{
    named && regular && 0 < bytes && bytes <= limit
}

/// Propagate an incomplete archive without invoking the destination writer.
pub fn publish_archive<A, V, E, P: FnOnce(A) -> Result<V, E>>(
    ready: Result<A, E>, publish: P,
) -> (out: Result<V, E>)
    requires forall|a: A| publish.requires((a,)),
    ensures match ready {
        Err(e) => out == Err::<V, E>(e),
        Ok(a) => publish.ensures((a,), out),
    },
{
    match ready {
        Ok(archive) => publish(archive),
        Err(e) => Err(e),
    }
}
spec fn more_rows(i:int, n:nat) -> bool { i+1 < n }

// The iterator supplies references into the original request. Each step receives
// the preceding successful state and knows whether a later element exists.
#[verifier::prophetic]
spec fn prefix<'a, S, X: 'a, E, F>(initial: S, rows: Seq<X>, states: Seq<S>, step: &F) -> bool
    where F: Fn(S, &'a X, bool) -> Result<S,E>,
{
    0 < states.len() <= rows.len() + 1 && states[0] == initial
    && forall|i:int| 0 <= i < states.len() - 1 ==>
        #[trigger] step.ensures((states[i], &rows[i], more_rows(i,rows.len())), Ok::<_, E>(states[i+1]))
}

/// Carry the open descriptor, request indexes or encoder position in input order.
/// On error, the failing element immediately follows the successful prefix.
fn ordered<'a, S, X, E, F>(initial: S, rows: &'a [X], step: F) -> (out: Result<S,E>)
    where F: Fn(S, &'a X, bool) -> Result<S,E>,
    requires forall|s:S, x:&X, more:bool| step.requires((s,x,more)),
    ensures exists|states: Seq<S>| #[trigger] prefix(initial,rows@,states,&step) &&
        match out {
            Ok(last) => states.len() == rows.len()+1 && states.last() == last,
            Err(e) => states.len() <= rows.len() && step.ensures(
                (states.last(), &rows@[states.len()-1], states.len() < rows.len()), Err::<S,_>(e)),
        },
{
    let mut state = initial;
    let mut i = 0;
    let ghost states = seq![initial];
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i+1, states.last() == state,
            prefix(initial,rows@,states,&step),
            forall|s:S, x:&X, more:bool| step.requires((s,x,more)),
        decreases rows.len()-i,
    {
        let next = step(state, &rows[i], i + 1 < rows.len())?;
        proof {
            let old = states;
            states = states.push(next);
            assert forall|j:int| 0 <= j < states.len()-1 implies
                #[trigger] step.ensures((states[j], &rows@[j], more_rows(j,rows@.len())),
                    Ok::<_,E>(states[j+1])) by {
                if j < old.len()-1 {
                    assert(step.ensures((old[j], &rows@[j], more_rows(j,rows@.len())), Ok::<_,E>(old[j+1])));
                }
            }
        }
        state = next;
        i += 1;
    }
    Ok(state)
}

spec fn bad_part(raw: Seq<u8>, i: int) -> bool
    recommends 0 <= i < raw.len(),
{
    (i == 0 || raw[i-1] == 47) && (raw[i] == 47 ||
        (raw[i] == 46 && (i+1 == raw.len() || raw[i+1] == 47)))
}

/// In addition to the host relative-path rule, forbid empty and single-dot parts.
fn canonical(raw: &[u8]) -> (ok: bool)
    ensures ok == (0 < raw.len() && raw@.last() != 47 &&
        forall|i:int| 0 <= i < raw.len() ==> !bad_part(raw@,i)),
{
    if raw.len() == 0 || raw[raw.len()-1] == b'/' { return false; }
    let mut i = 0usize;
    while i < raw.len()
        invariant i <= raw.len(), forall|j:int| 0 <= j < i ==> !bad_part(raw@,j),
        decreases raw.len()-i,
    {
        if (i == 0 || raw[i-1] == b'/') && (raw[i] == b'/' ||
            (raw[i] == b'.' && (i+1 == raw.len() || raw[i+1] == b'/'))) {
            assert(bad_part(raw@,i as int));
            return false;
        }
        i += 1;
    }
    true
}

fn no_file_parent<F: Fn(usize) -> bool>(raw: &[u8], contains: F) -> (ok: bool)
    requires forall|i:usize| i < raw.len() && raw@[i as int] == 47 ==> contains.requires((i,)),
    ensures if ok {
        forall|i:usize| i < raw.len() && raw@[i as int] == 47 ==>
            #[trigger] contains.ensures((i,),false)
    } else {
        exists|i:usize| i < raw.len() && raw@[i as int] == 47 &&
            #[trigger] contains.ensures((i,),true)
    },
{
    let mut i = 0usize;
    while i < raw.len()
        invariant i <= raw.len(), forall|k:usize| k < raw.len() && raw@[k as int] == 47 ==> contains.requires((k,)),
            forall|j:usize| j < i && raw@[j as int] == 47 ==> #[trigger] contains.ensures((j,),false),
        decreases raw.len()-i,
    {
        if raw[i] == b'/' && contains(i) {
            assert(contains.ensures((i,),true));
            return false;
        }
        i += 1;
    }
    true
}

fn archive_args<'a>(args: &'a [String], unpack: bool)
    -> (out: Result<(&'a str,&'a str), &'static str>)
    ensures if args.len() == 4 && args@[0]@ == (if unpack { "--archive"@ } else { "--host-root"@ })
        && args@[2]@ == "--output"@ {
        out matches Ok((src,dst)) && src@ == args@[1]@ && dst@ == args@[3]@
    } else { out == Err::<(&str,&str),_>(if unpack {
        "expected unpack-files --archive ARCHIVE --output DIRECTORY"
    } else { "expected pack-files --host-root DIR --output ARCHIVE" }) },
{
    let first = if unpack { "--archive" } else { "--host-root" };
    if args.len() != 4 || !exec_same_text(args[0].as_str(), first)
        || !exec_same_text(args[2].as_str(), "--output") {
        return Err(if unpack { "expected unpack-files --archive ARCHIVE --output DIRECTORY" }
            else { "expected pack-files --host-root DIR --output ARCHIVE" });
    }
    Ok((args[1].as_str(), args[3].as_str()))
}

fn check_fingerprint(raw: &[u8]) -> (out: Result<(), &'static str>)
    ensures out == if raw.len() == 64 && (forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] raw@[i])) { Ok::<_,&str>(()) }
        else { Err::<(),_>("expected a lowercase SHA-256 fingerprint") },
{
    if fingerprint(raw) { Ok(()) } else { Err("expected a lowercase SHA-256 fingerprint") }
}

fn group_count(n: usize) -> (out: Result<(), &'static str>)
    ensures out == if n == 0 { Err::<(),_>("empty cache archive") } else { Ok::<_,&str>(()) },
{
    if n == 0 { Err("empty cache archive") } else { Ok(()) }
}

fn group_id<F: FnOnce() -> bool>(empty: bool, insert: F) -> (out: Result<(), &'static str>)
    requires insert.requires(()),
    ensures (empty && out == Err::<(),_>("empty or duplicate group id"))
        || (!empty && ((insert.ensures((),true) && out == Ok::<_,&str>(())) ||
            (insert.ensures((),false) && out == Err::<(),_>("empty or duplicate group id")))),
{
    if empty || !insert() { Err("empty or duplicate group id") } else { Ok(()) }
}

fn require<E,F: FnOnce() -> E>(accepted: bool, error: F) -> (out: Result<(),E>)
    requires error.requires(()),
    ensures if accepted { out == Ok::<_,E>(()) }
        else { out matches Err(e) && error.ensures((),e) },
{
    if accepted { Ok(()) } else { Err(error()) }
}

fn component_flags<T>(more: bool, directory: T, leaf: T) -> (flags: T)
    ensures flags == if more { directory } else { leaf },
{
    if more { directory } else { leaf }
}

type Identity = (u64,u64,i64,i64,i64,i64);

pub(crate) fn same_input(a: Identity, b: Identity) -> (ok: bool)
    ensures ok == (a == b),
{
    a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3 && a.4 == b.4 && a.5 == b.5
}

fn group_size(position: u64, end: u64) -> (out: Result<u64, &'static str>)
    ensures out == if position <= end { Ok::<_,&str>((end-position) as u64) }
        else { Err::<u64,_>("archive position moved backwards") },
{
    if end < position { Err("archive position moved backwards") } else { Ok(end-position) }
}

fn archive_length(regular: bool, actual: u64, expected: u64) -> (out: Result<(), &'static str>)
    ensures out == if regular && actual == expected { Ok::<_,&str>(()) }
        else { Err::<(),_>("cache archive length differs") },
{
    if !regular || actual != expected { Err("cache archive length differs") } else { Ok(()) }
}

fn authenticate<E,T,D>(copied: u64, expected: u64, tail: T, digest: D, invalid: E)
    -> (out: Result<(), E>)
    where T: FnOnce() -> Result<usize,E>, D: FnOnce() -> Result<bool,E>,
    requires tail.requires(()), digest.requires(()),
    ensures if copied != expected { out == Err::<(),_>(invalid) }
        else { exists|more:Result<usize,E>| #[trigger] tail.ensures((),more) &&
            match more {
                Err(e) => out == Err::<(),_>(e),
                Ok(n) => if n != 0 { out == Err::<(),_>(invalid) }
                    else { exists|valid: Result<bool,E>| #[trigger] digest.ensures((),valid)
                        && out == match valid {
                            Err(e) => Err::<(),_>(e),
                            Ok(false) => Err::<(),_>(invalid),
                            Ok(true) => Ok::<_,E>(()),
                        } },
            } },
{
    if copied != expected { return Err(invalid); }
    let more = tail();
    assert(tail.ensures((),more));
    if more? != 0 { return Err(invalid); }
    let valid = digest();
    assert(digest.ensures((),valid));
    if valid? { Ok(()) } else { Err(invalid) }
}

fn stage_member<E,M: FnOnce() -> E,F: FnOnce() -> E>(count: u64, named: bool, regular: bool, size: u64, limit: u64,
    manifest_error:M, type_error:F)
    -> (out: Result<(), E>)
    requires manifest_error.requires(()), type_error.requires(()),
    ensures if count == 0 && !(named && regular && 0 < size <= limit) {
        out matches Err(e) && manifest_error.ensures((),e)
    } else if !regular { out matches Err(e) && type_error.ensures((),e) } else { out == Ok::<_,E>(()) },
{
    match member(count,named,regular,size,limit) {
        Member::InvalidManifest => Err(manifest_error()),
        Member::InvalidType => Err(type_error()),
        Member::Accept => Ok(()),
    }
}

fn exact_copy(copied: u64, size: u64) -> (out: Result<(), &'static str>)
    ensures out == if copied == size { Ok::<_,&str>(()) }
        else { Err::<(),_>("incomplete cache archive member") },
{
    if copied != size { Err("incomplete cache archive member") } else { Ok(()) }
}

#[verifier::prophetic]
spec fn staged<S,X,E,N,C>(before:S, after:S, index:u64, next:&N, copy:&C, result:Result<(),E>) -> bool
    where N: Fn(S) -> (S, Option<X>), C: Fn(X,u64) -> Result<(),E>,
{
    exists|entry:X| #[trigger] next.ensures((before,),(after,Some(entry))) &&
        copy.ensures((entry,index),result)
}

#[verifier::prophetic]
spec fn tar_prefix<S,X,E,N,C>(initial:S, states:Seq<S>, next:&N, copy:&C) -> bool
    where N: Fn(S) -> (S,Option<X>), C: Fn(X,u64) -> Result<(),E>,
{
    0 < states.len() && states[0] == initial &&
        forall|i:int| 0 <= i < states.len()-1 ==>
            #[trigger] staged(states[i],states[i+1],i as u64,next,copy,Ok::<_,E>(()))
}

/// Count only completed writes. An iterator error travels with its entry to
/// the reader. The caller drains the gzip footer only after nonempty tar EOF.
fn walk_tar<S,X,E,N,C>(initial:S, next:N, copy:C, empty:E, overflow:E) -> (out: Result<u64,E>)
    where N: Fn(S) -> (S,Option<X>), C: Fn(X,u64) -> Result<(),E>,
    requires forall|s:S| next.requires((s,)), forall|x:X,n:u64| copy.requires((x,n)),
    ensures exists|states:Seq<S>| #[trigger] tar_prefix(initial,states,&next,&copy) &&
        states.len() <= u64::MAX+1 && (
            ((exists|end:S| #[trigger] next.ensures((states.last(),),(end,None::<X>))) &&
                out == (if states.len() == 1 { Err::<u64,_>(empty) }
                    else { Ok::<_,E>((states.len()-1) as u64) }))
            || (out matches Err(e) && (
                (exists|end:S| #[trigger] staged(states.last(),end,(states.len()-1) as u64,
                    &next,&copy,Err::<(),_>(e)))
                || (states.len()-1 == u64::MAX && e == overflow && exists|end:S|
                    #[trigger] staged(states.last(),end,u64::MAX,&next,&copy,Ok::<_,E>(())))))),
{
    let mut cursor = initial;
    let ghost states = seq![initial];
    let mut count = 0u64;
    loop
        invariant states.len() == count+1, states.last() == cursor,
            tar_prefix(initial,states,&next,&copy),
            forall|s:S| next.requires((s,)), forall|x:X,n:u64| copy.requires((x,n)),
        decreases u64::MAX-count,
    {
        let (end,item) = next(cursor);
        assert(next.ensures((cursor,),(end,item)));
        let entry = match item {
            None => return if count == 0 { Err(empty) } else { Ok(count) },
            Some(x) => x,
        };
        let result = copy(entry,count);
        assert(copy.ensures((entry,count),result));
        assert(staged(cursor,end,count,&next,&copy,result));
        result?;
        if count == u64::MAX { return Err(overflow); }
        proof {
            let old = states;
            states = states.push(end);
            assert forall|i:int| 0 <= i < states.len()-1 implies
                #[trigger] staged(states[i],states[i+1],i as u64,&next,&copy,Ok::<_,E>(())) by {
                if i < old.len()-1 {
                    assert(staged(old[i],old[i+1],i as u64,&next,&copy,Ok::<_,E>(())));
                }
            }
        }
        cursor = end;
        count += 1;
    }
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        InstallLock, complete_member, group_compatible, publish_archive, select_install_lock,
    };
    use crate::files::{file_identity, relative_path};
    use flate2::{Compression, GzBuilder};
    use rustix::fs::{FlockOperation, Mode, OFlags, flock, open, openat};
    use rustix::io::Errno;
    use serde::Deserialize;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::{self, File, Metadata};
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    use std::path::Path;
    use tar::{Builder, Header};
    use tempfile::NamedTempFile;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        fingerprint: String,
        manifest_path: String,
        manifest: String,
        groups: Vec<Group>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Group {
        id: String,
        paths: Vec<String>,
    }

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary e0f6aef93ed656a251c390cfec630051e3a4189fdad4f1921f1cdeb19a58779d Project the host-relative spelling and bytes into canonical and render the rejected name.
    pub(crate) fn admit_name(path: &str) -> Result<()> {
        relative_path(path)?;
        super::require(super::canonical(path.as_bytes()), || {
            format!("non-canonical archive path: {path:?}")
        })?;
        Ok(())
    }

    // verus-boundary 1814cc836185e825c09d8eeb8fab0ba4d3f6a815d573379491641498ce9f5936 Supply request fields, ordered set insertions and slash-prefix lookups to the verified walks.
    fn validate(request: &Request) -> Result<()> {
        super::check_fingerprint(request.fingerprint.as_bytes())?;
        admit_name(&request.manifest_path)?;
        super::group_count(request.groups.len())?;
        let initial = (
            BTreeSet::from([request.manifest_path.as_str()]),
            BTreeSet::new(),
        );
        let (paths, _) = super::ordered(
            initial,
            &request.groups,
            |(paths, mut ids), group, _| -> Result<_> {
                super::group_id(group.id.is_empty(), || ids.insert(group.id.as_str()))?;
                let paths =
                    super::ordered(paths, &group.paths, |mut index, name, _| -> Result<_> {
                        admit_name(name)?;
                        super::require(index.insert(name.as_str()), || {
                            format!("duplicate archive entry: {name}")
                        })?;
                        Ok(index)
                    })?;
                Ok((paths, ids))
            },
        )?;
        // Test collisions only after the full set is known, in the original lexical order.
        let sorted: Vec<_> = paths.iter().copied().collect();
        super::ordered((), &sorted, |(), path, _| {
            super::require(
                super::no_file_parent(path.as_bytes(), |slash| paths.contains(&path[..slash])),
                || format!("regular archive entry is also a directory: {path}"),
            )
        })?;
        Ok(())
    }

    // verus-boundary 17eaac1234e4e74738e01984be4286e00c42779ba4f3f5522bea001ad29b0edc Supply split components and no-follow directory and leaf flags to ordered and component_flags.
    pub(crate) fn open_member(root: &File, name: &str) -> Result<File> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
        let parts: Vec<_> = name.split('/').collect();
        super::ordered(root.try_clone()?, &parts, |dir, part, more| {
            let mode = super::component_flags(more, flags | OFlags::DIRECTORY, flags);
            Ok(File::from(openat(&dir, *part, mode, Mode::empty())?))
        })
    }

    // verus-boundary d8d0b15d0b8d595696670e2564d47544a8b9d37b376552210cb8dafa8d5ccabc Project device, inode and nanosecond timestamps for same_input in tar and record snapshots.
    pub(crate) fn identity(file: &Metadata) -> (u64, u64, i64, i64, i64, i64) {
        (
            file.dev(),
            file.ino(),
            file.mtime(),
            file.mtime_nsec(),
            file.ctime(),
            file.ctime_nsec(),
        )
    }

    // verus-boundary 5ab19c2276d7eb28e991d999eb79a729a74c9a1ce2bfbf68bb290080a3713eff Construct the deterministic tar header through the native archive library.
    fn header(size: u64, mode: u32) -> Header {
        let mut header = Header::new_ustar();
        header.set_size(size);
        header.set_mode(mode);
        header.set_uid(0);
        header.set_gid(0);
        header.set_mtime(0);
        header.set_entry_type(tar::EntryType::Regular);
        header
    }

    // verus-boundary 8e14b5b665630424af73c6c5e26f6b4a3a94b8565490765874ae2ef36ccde7a5 Provide file metadata, bounded tar copy and remaining bytes to require, same_input and complete_member.
    fn append<W: Write>(tar: &mut Builder<W>, root: &File, name: &str) -> Result<()> {
        let input = open_member(root, name)?;
        let before = input.metadata()?;
        super::require(before.is_file(), || {
            format!("expected regular cache file: {name}")
        })?;
        let mut stream = input.take(before.len());
        tar.append_data(
            &mut header(before.len(), before.mode() & 0o777),
            name,
            &mut stream,
        )?;
        let after = stream.get_ref().metadata()?;
        super::require(
            complete_member(
                before.len(),
                stream.limit(),
                after.len(),
                super::same_input(identity(&before), identity(&after)),
            ),
            || format!("file changed while packing: {name}"),
        )?;
        Ok(())
    }

    // verus-boundary 63e7c7d25bb76176149a110933414fe3f41403289d27198207c0a3e2e24f6c86 Supply tar appends and flushed positions to ordered and group_size and finish the native streams.
    fn write_groups(
        request: &Request,
        root: &File,
        output: &mut File,
    ) -> Result<BTreeMap<String, u64>> {
        let gz = GzBuilder::new()
            .mtime(0)
            .filename(request.fingerprint.as_bytes())
            .write(output, Compression::fast());
        let mut tar = Builder::new(gz);
        let manifest = request.manifest.as_bytes();
        tar.append_data(
            &mut header(manifest.len() as u64, 0o644),
            &request.manifest_path,
            manifest,
        )?;
        tar.get_mut().flush()?;
        let start = tar.get_mut().get_mut().stream_position()?;
        let (_, _, sizes) = super::ordered(
            (&mut tar, start, BTreeMap::new()),
            &request.groups,
            |(tar, position, mut sizes), group, _| -> Result<_> {
                let tar = super::ordered(tar, &group.paths, |tar, name, _| -> Result<_> {
                    append(tar, root, name)?;
                    Ok(tar)
                })?;
                tar.get_mut().flush()?;
                let end = tar.get_mut().get_mut().stream_position()?;
                sizes.insert(group.id.clone(), super::group_size(position, end)?);
                Ok((tar, end, sizes))
            },
        )?;
        tar.into_inner()?.finish()?.flush()?;
        Ok(sizes)
    }

    // verus-boundary e0087ba94465d244f898c14f492130c9837d5aac20dea9ea6e835e929255627e Gate the native digest and receipt on a completed writer and persist only after successful identification.
    fn pack(root: &Path, output: &Path, request: Request) -> Result<String> {
        validate(&request)?;
        let dir = File::from(open(
            root,
            OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?);
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut temp = NamedTempFile::new_in(parent)?;
        let written = write_groups(&request, &dir, temp.as_file_mut());
        let ready = publish_archive(written, |groups| {
            let (sha256, bytes) = file_identity(temp.path())?;
            let receipt = serde_json::json!({"sha256":sha256, "bytes":bytes, "group_sizes":groups});
            Ok((temp, format!("{receipt}\n")))
        });
        publish_archive(ready, |(temp, receipt)| {
            temp.persist(output)?;
            Ok(receipt)
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct UnpackRequest {
        sha256: String,
        bytes: u64,
        manifest_path: String,
        manifest_max_bytes: u64,
    }

    // verus-boundary 9b486a53b5134faf17e04fb14e6ee412b00d02fe2787e68fd555c02d6c1d00f3 Supply native tar entries, exclusive copies and footer draining to walk_tar, stage_member and exact_copy.
    fn stage_files(archive: &mut File, directory: &Path, request: &UnpackRequest) -> Result<u64> {
        archive.rewind()?;
        let mut decoder = flate2::read::GzDecoder::new(archive);
        let mut tar = tar::Archive::new(&mut decoder);
        let staged = super::walk_tar(
            tar.entries()?,
            |mut entries| {
                let entry = entries.next();
                (entries, entry)
            },
            |entry, count| -> Result<()> {
                let mut entry = entry?;
                let name = std::str::from_utf8(&entry.path_bytes())?.to_owned();
                admit_name(&name)?;
                let size = entry.size();
                super::stage_member(
                    count,
                    name == request.manifest_path,
                    entry.header().entry_type() == tar::EntryType::Regular,
                    size,
                    request.manifest_max_bytes,
                    || "missing or invalid cache archive manifest".to_owned(),
                    || format!("unexpected archive member type: {name}"),
                )?;
                let output = directory.join(name);
                fs::create_dir_all(output.parent().ok_or("missing archive member directory")?)?;
                let mut file = File::create_new(output)?;
                super::exact_copy(io::copy(&mut entry, &mut file)?, size)?;
                file.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
                Ok(())
            },
            "empty cache archive".into(),
            "archive member count overflow".into(),
        );
        // The tar terminator can precede the gzip footer.
        publish_archive(staged, |count| {
            io::copy(&mut decoder, &mut io::sink())?;
            Ok(count)
        })
    }

    // verus-boundary e49b2a789c6e494e4be8d9e88e2c9221ccc1e8ed062e6b960b584bc7a793afa5 Observe file length, bounded capture, tail and digest for authenticate and publish the completed stage exclusively.
    fn unpack(input: &Path, output: &Path, request: UnpackRequest) -> Result<String> {
        admit_name(&request.manifest_path)?;
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let mut file = File::from(open(input, flags, Mode::empty())?);
        let meta = file.metadata()?;
        super::archive_length(meta.is_file(), meta.len(), request.bytes)?;
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        // Capture and authenticate the same bytes the tar reader will consume.
        let mut captured = NamedTempFile::new_in(parent)?;
        let copied = io::copy(&mut (&mut file).take(request.bytes), captured.as_file_mut())?;
        super::authenticate(
            copied,
            request.bytes,
            || -> Result<_> { Ok(file.read(&mut [0; 1])?) },
            || Ok(file_identity(captured.path())?.0 == request.sha256),
            "cache archive digest or length differs".into(),
        )?;
        let stage = tempfile::tempdir_in(parent)?;
        let ready =
            stage_files(captured.as_file_mut(), stage.path(), &request).map(|count| (stage, count));
        publish_archive(ready, |(stage, count)| {
            rustix::fs::renameat_with(
                rustix::fs::CWD,
                stage.path(),
                rustix::fs::CWD,
                output,
                rustix::fs::RenameFlags::NOREPLACE,
            )?;
            Ok(format!(
                "{}\n",
                serde_json::json!({"members":count,"sha256":request.sha256,"bytes":request.bytes})
            ))
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct InstallRequest {
        groups: Vec<Group>,
    }

    // verus-boundary 22b02f809a120b2c9fbababdd9c6f046c5c39a0460b08e55eb7cbb7d55afdfc5 Construct the Unix directory open flags for no-follow traversal.
    fn directory_flags() -> OFlags {
        OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW
    }

    struct Created {
        path: String,
        device: u64,
        inode: u64,
        directory: bool,
    }

    // verus-boundary b9fcff623dcca23458786908ba5750c0eaecbfbd40117015e5672576ab3dce44 Pass device and inode observations to same_created_entry before unlinkat cleanup.
    fn rollback(target: &File, created: &[Created]) -> Result<()> {
        use rustix::fs::{AtFlags, statat, unlinkat};
        for entry in created.iter().rev() {
            let (parent, name) = split_name(&entry.path);
            let Some(dir) = open_parents(target, parent, None)? else {
                continue;
            };
            let live = match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(live) => live,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(err) => return Err(err.into()),
            };
            if !super::same_created_entry(
                live.st_dev as u64,
                live.st_ino as u64,
                entry.device,
                entry.inode,
            ) {
                continue;
            }
            let flag = if entry.directory {
                AtFlags::REMOVEDIR
            } else {
                AtFlags::empty()
            };
            match unlinkat(&dir, name, flag) {
                Ok(()) => (),
                Err(err)
                    if err == rustix::io::Errno::NOENT
                        || (entry.directory && err == rustix::io::Errno::NOTEMPTY) =>
                {
                    ()
                }
                Err(err) => return Err(err.into()),
            }
        }
        Ok(())
    }

    // verus-boundary f61b1a44d2d57a1b4e323bf1d30c08212c2cdf05757d2ad3de42f7ca5c86a36b Open or create the native parent chain and retain ownership coordinates for rollback.
    fn open_parents(
        root: &File,
        parent: &str,
        mut create: Option<&mut Vec<Created>>,
    ) -> Result<Option<File>> {
        let mut dir = root.try_clone()?;
        let mut prefix = String::new();
        for name in parent.split('/').filter(|name| !name.is_empty()) {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(name);
            let next = match openat(&dir, name, directory_flags(), Mode::empty()) {
                Ok(fd) => File::from(fd),
                Err(rustix::io::Errno::NOENT) => {
                    let Some(entries) = create.as_deref_mut() else {
                        return Ok(None);
                    };
                    let ours =
                        match rustix::fs::mkdirat(&dir, name, Mode::from_bits_truncate(0o755)) {
                            Ok(()) => true,
                            Err(rustix::io::Errno::EXIST) => false,
                            Err(err) => return Err(err.into()),
                        };
                    let fd = File::from(openat(&dir, name, directory_flags(), Mode::empty())?);
                    if ours {
                        let meta = fd.metadata()?;
                        entries.push(Created {
                            path: prefix.clone(),
                            device: meta.dev(),
                            inode: meta.ino(),
                            directory: true,
                        });
                    }
                    fd
                }
                Err(err) => return Err(err.into()),
            };
            dir = next;
        }
        Ok(Some(dir))
    }

    // verus-boundary c5e73610170d19f7acc9c0f6d2128a9b801fe1ae67b614e517d8036ba3d4a49a Compare two opened files with native metadata and buffered reads.
    fn same_bytes(left: &mut File, right: &mut File) -> Result<bool> {
        use sha2::{Digest, Sha256};
        if left.metadata()?.len() != right.metadata()?.len() {
            return Ok(false);
        }
        let mut local = digest_io::IoWrapper(Sha256::new());
        let mut staged = digest_io::IoWrapper(Sha256::new());
        io::copy(left, &mut local)?;
        io::copy(right, &mut staged)?;
        Ok(local.0.finalize() == staged.0.finalize())
    }

    // verus-boundary 017fdc9e9b88098d57a9d54a81a90aad17f42348966d88603298c25b867028cb Split the already admitted Unix path into parent and basename for openat.
    fn split_name(path: &str) -> (&str, &str) {
        path.rsplit_once('/').unwrap_or(("", path))
    }

    enum Existing {
        Missing,
        Equal,
        Conflict,
    }

    // verus-boundary fb10d8f7084c720bfd0714c685c580b580c41a6c04c5967b3908c0372abbb908 Read the target directory entry and compare an opened regular file with the staged source.
    fn observe(target: &File, path: &str, source: &mut File) -> Result<Existing> {
        use rustix::fs::{AtFlags, FileType, statat};
        let (parent, name) = split_name(path);
        let Some(dir) = open_parents(target, parent, None)? else {
            return Ok(Existing::Missing);
        };
        let st = match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(st) => st,
            Err(rustix::io::Errno::NOENT) => return Ok(Existing::Missing),
            Err(err) => return Err(err.into()),
        };
        match FileType::from_raw_mode(st.st_mode) {
            FileType::RegularFile => {
                let mut live = open_member(&dir, name)?;
                if !live.metadata()?.is_file() {
                    return Err("live cache entry changed type".into());
                }
                Ok(if same_bytes(&mut live, source)? {
                    Existing::Equal
                } else {
                    Existing::Conflict
                })
            }
            FileType::Symlink => Err(format!("linked cache entry: {path}").into()),
            _ => Ok(Existing::Conflict),
        }
    }

    // verus-boundary 1390bb46ed45522ac0df11d3574fc68671f7ba992a7392233daef98a667ba392 Install missing files through native exclusive handles and retain their device and inode.
    fn install_missing(
        stage: &File,
        target: &File,
        paths: &[String],
        created: &mut Vec<Created>,
    ) -> Result<()> {
        for path in paths {
            let (parent, name) = split_name(path);
            let source_dir =
                open_parents(stage, parent, None)?.ok_or("missing staged directory")?;
            let source = open_member(&source_dir, name)?;
            if !source.metadata()?.is_file() {
                return Err("staged cache member is not regular".into());
            }
            let dest =
                open_parents(target, parent, Some(created))?.ok_or("missing cache directory")?;
            let meta = source.metadata()?;
            rustix::fs::linkat(&source_dir, name, &dest, name, rustix::fs::AtFlags::empty())?;
            created.push(Created {
                path: path.clone(),
                device: meta.dev(),
                inode: meta.ino(),
                directory: false,
            });
        }
        Ok(())
    }

    // verus-boundary 01058e3bd45a61032140ffc7d48ff10f59f213f84fbf2437c52894619cd75d0f Hold the native target lock while group_compatible and accepted_group select staged members and rollback handles failed writes.
    fn install_groups(
        stage: &Path,
        target: &Path,
        request: InstallRequest,
        lock: InstallLock,
    ) -> Result<String> {
        let operation = match lock {
            InstallLock::Blocking => FlockOperation::LockExclusive,
            InstallLock::Try => FlockOperation::NonBlockingLockExclusive,
        };
        let target = File::from(open(target, directory_flags(), Mode::empty())?);
        match flock(&target, operation) {
            Err(Errno::WOULDBLOCK) if matches!(lock, InstallLock::Try) => {
                return Err("cache installation lock is held".into());
            }
            result => result?,
        }
        let stage = File::from(open(stage, directory_flags(), Mode::empty())?);
        let mut names = BTreeSet::new();
        let mut ids = BTreeSet::new();
        let mut accepted = Vec::new();
        let mut missing = Vec::new();
        for group in request.groups {
            if group.id.is_empty() || group.paths.is_empty() || !ids.insert(group.id.clone()) {
                return Err("empty group or duplicate group id".into());
            }
            let mut compatible = true;
            let mut absent = Vec::new();
            for path in group.paths {
                admit_name(&path)?;
                if !names.insert(path.clone()) {
                    return Err(format!("duplicate staged file: {path}").into());
                }
                let mut source = open_member(&stage, &path)?;
                if !source.metadata()?.is_file() {
                    return Err(format!("invalid staged file: {path}").into());
                }
                let state = observe(&target, &path, &mut source)?;
                let absent_file = matches!(state, Existing::Missing);
                compatible =
                    group_compatible(compatible, absent_file, matches!(state, Existing::Equal));
                if absent_file {
                    absent.push(path);
                }
            }
            if let Some((id, absent)) = super::accepted_group(compatible, group.id, absent) {
                accepted.push(id);
                missing.extend(absent);
            }
        }
        let mut created = Vec::new();
        if let Err(err) = install_missing(&stage, &target, &missing, &mut created) {
            rollback(&target, &created)
                .map_err(|failure| format!("{err}; cache installation rollback: {failure}"))?;
            return Err(err);
        }
        let result = serde_json::json!({"restored":accepted,"installed":missing.len()});
        Ok(format!("{result}\n"))
    }

    // verus-boundary 958aa1ed37eddaf98458cb0ba63904b632cb1e914fe0f1ec8d8a8ef449420731 Decode the install request and obtain the requested filesystem lock via select_install_lock.
    pub(super) fn install_command(args: &[String]) -> Result<String> {
        let lock = select_install_lock(args).ok_or(
            "expected install-groups --stage DIRECTORY --host-root DIRECTORY [--try-lock]",
        )?;
        install_groups(
            Path::new(&args[1]),
            Path::new(&args[3]),
            serde_json::from_reader(io::stdin().lock())?,
            lock,
        )
    }

    // verus-boundary 9e5332543114f0ee05cef848d6548f931439f5ef057cefac6a440d2e1c109819 Decode stdin and convert paths after archive_args admits the unpack command.
    pub(super) fn unpack_command(args: &[String]) -> Result<String> {
        let (source, output) = super::archive_args(args, true)?;
        unpack(
            Path::new(source),
            Path::new(output),
            serde_json::from_reader(io::stdin().lock())?,
        )
    }

    // verus-boundary 6de93f4892954e09fa5b4267aabbf4d71e667b3634bf2e38888d8c68c18a40f7 Decode stdin and convert paths after archive_args admits the pack command.
    pub(super) fn dispatch(args: &[String]) -> Result<String> {
        let (source, output) = super::archive_args(args, false)?;
        pack(
            Path::new(source),
            Path::new(output),
            serde_json::from_reader(io::stdin().lock())?,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 33ba15a7668fe99d99fc8be2b0ea839d152a4b5f9e9cc2b6b4b5af6b210fa7ec Render the native tar writer error for the CLI.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    native::dispatch(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1ab95c745015027bde49d7b764dce9c530187ef6c0e19ffefd79b1a89ca3181f Render the native unpack error for the CLI.
pub(crate) fn unpack(args: &[String]) -> Result<String, String> {
    native::unpack_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9644d1e928610bce83e3baedd61319b21971b204c90342431bfd00fc51d0d005 Render the native installation error for the CLI.
pub(crate) fn install(args: &[String]) -> Result<String, String> {
    native::install_command(args).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{admit_name, identity, open_member};
