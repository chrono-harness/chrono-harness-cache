//! Pack selected cache files in caller order and publish the complete archive.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;
use vstd::string::StringExecFns;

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

pub fn accepted_group<T,P>(compatible: bool, id: T, absent: Vec<P>) -> (out: Option<(T,Vec<P>)>)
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

enum Existing { Missing, Equal, Conflict }

fn lock_operation<T>(lock: &InstallLock, wait: T, attempt: T) -> (op:T)
    ensures op == if lock is Try { attempt } else { wait },
{
    match lock { InstallLock::Blocking => wait, InstallLock::Try => attempt }
}

fn locked<E,F: FnOnce() -> E>(lock: InstallLock, result: Result<(),(bool,E)>, busy: F)
    -> (out: Result<(),E>)
    requires busy.requires(()),
    ensures match result {
        Ok(()) => out == Ok::<_,E>(()),
        Err((held,e)) => if held && lock is Try { out matches Err(msg) && busy.ensures((),msg) }
            else { out == Err::<(),_>(e) },
    },
{
    match result {
        Ok(()) => Ok(()),
        Err((true,_)) if matches!(lock,InstallLock::Try) => Err(busy()),
        Err((_,e)) => Err(e),
    }
}

/// Preserve the caller's spelling when an admitted path has no parent.
fn split<'a>(raw: &'a str, parts: Option<(&'a str,&'a str)>) -> (out: (&'a str,&'a str))
    ensures out == match parts { Some(pair) => pair, None => ("",raw) },
{
    match parts { Some(pair) => pair, None => ("",raw) }
}

fn child_path(mut parent:String, name:&str) -> (out:String)
    ensures out@ == if parent@.len() == 0 { name@ } else { parent@ + "/"@ + name@ },
{
    if !parent.is_empty() { parent.append("/"); }
    parent.append(name);
    parent
}

/// Map only the filesystem's ENOENT observation to absence.
fn lookup<T,E>(result: Result<T,(bool,E)>) -> (out:Result<Option<T>,E>)
    ensures out == match result {
        Ok(value) => Ok(Some(value)), Err((true,_)) => Ok(None), Err((false,e)) => Err(e),
    },
{
    match result {
        Ok(value) => Ok(Some(value)), Err((true,_)) => Ok(None), Err((false,e)) => Err(e),
    }
}

fn present<T,V,E,F: FnOnce(T) -> Result<V,E>>(item:Option<T>, absent:V, visit:F)
    -> (out:Result<V,E>)
    requires forall|t:T| visit.requires((t,)),
    ensures match item {
        None => out == Ok::<_,E>(absent), Some(t) => visit.ensures((t,),out),
    },
{
    match item { None => Ok(absent), Some(t) => visit(t) }
}

/// A concurrent mkdir winner owns the directory. Only our successful mkdir
/// may add a rollback entry, and only after reopening the directory.
fn new_parent<D,J,E,O,R>(made:Result<(),(bool,E)>, journal:J, reopen:O, record:R)
    -> (out:Result<(D,J),E>)
    where O:FnOnce() -> Result<D,E>, R:FnOnce(J,&D) -> Result<J,E>,
    requires reopen.requires(()), forall|j:J,d:&D| record.requires((j,d)),
    ensures match made {
        Err((false,e)) => out == Err::<(D,J),_>(e),
        _ => exists|opened:Result<D,E>| #[trigger] reopen.ensures((),opened) &&
            match opened {
                Err(e) => out == Err::<(D,J),_>(e),
                Ok(dir) => if made.is_err() { out == Ok::<_,E>((dir,journal)) }
                    else { match out {
                        Ok((d,j)) => d == dir && record.ensures((journal,&dir),Ok::<_,E>(j)),
                        Err(e) => record.ensures((journal,&dir),Err::<J,_>(e)),
                    } },
            },
    },
{
    if let Err((false,e)) = made { return Err(e); }
    let opened = reopen();
    assert(reopen.ensures((),opened));
    let dir = opened?;
    let entries = if made.is_ok() { record(journal,&dir)? } else { journal };
    Ok((dir,entries))
}

/// Err(None) stops the ordered walk immediately on a read-only miss.
/// All system failures carry their original error in Err(Some(error)).
fn descend<D,J,E,F:FnOnce(J) -> Result<(D,J),E>>(opened:Result<Option<D>,E>,
    journal:Option<J>, create:F) -> (out: Result<(D,Option<J>),Option<E>>)
    requires forall|j:J| create.requires((j,)),
    ensures match opened {
        Err(e) => out == Err::<(D,Option<J>),_>(Some(e)),
        Ok(Some(dir)) => out == Ok::<_,Option<E>>((dir,journal)),
        Ok(None) => match journal {
            None => out == Err::<(D,Option<J>),_>(None::<E>),
            Some(j) => match out {
                Ok((dir,Some(k))) => create.ensures((j,),Ok::<_,E>((dir,k))),
                Err(Some(e)) => create.ensures((j,),Err::<(D,J),_>(e)),
                _ => false,
            }
        },
    },
{
    match opened {
        Err(e) => Err(Some(e)),
        Ok(Some(dir)) => Ok((dir,journal)),
        Ok(None) => match journal {
            None => Err(None),
            Some(j) => match create(j) {
                Err(e) => Err(Some(e)),
                Ok((dir,k)) => Ok((dir,Some(k))),
            },
        },
    }
}

fn parent_result<D,J,E>(walk:Result<(D,J,String),Option<E>>) -> (out:Result<Option<D>,E>)
    ensures out == match walk {
        Ok((dir,_,_)) => Ok(Some(dir)), Err(None) => Ok(None), Err(Some(e)) => Err(e),
    },
{
    match walk {
        Ok((dir,_,_)) => Ok(Some(dir)), Err(None) => Ok(None), Err(Some(e)) => Err(e),
    }
}

fn compare_live<E,L,C>(regular:bool, linked:bool, link_error:L, compare:C)
    -> (out:Result<Existing,E>)
    where L:FnOnce() -> E, C:FnOnce() -> Result<bool,E>,
    requires link_error.requires(()), compare.requires(()),
    ensures if regular {
        match out {
            Ok(Existing::Equal) => compare.ensures((),Ok::<_,E>(true)),
            Ok(Existing::Conflict) => compare.ensures((),Ok::<_,E>(false)),
            Err(e) => compare.ensures((),Err::<bool,_>(e)),
            _ => false,
        }
    } else if linked { out matches Err(e) && link_error.ensures((),e) }
    else { out == Ok::<_,E>(Existing::Conflict) },
{
    if regular {
        if compare()? { Ok(Existing::Equal) } else { Ok(Existing::Conflict) }
    } else if linked { Err(link_error()) } else { Ok(Existing::Conflict) }
}

fn install_id<F:FnOnce() -> bool>(empty:bool, count:usize, insert:F) -> (out:Result<(),&'static str>)
    requires insert.requires(()),
    ensures if empty || count == 0 { out == Err::<(),_>("empty group or duplicate group id") }
        else { (insert.ensures((),true) && out == Ok::<_,&str>(()))
            || (insert.ensures((),false) && out == Err::<(),_>("empty group or duplicate group id")) },
{
    if empty || count == 0 || !insert() { Err("empty group or duplicate group id") } else { Ok(()) }
}

fn consider<T>(compatible:bool, mut absent:Vec<T>, path:T, state:Existing) -> (out:(bool,Vec<T>))
    ensures out.0 == (compatible && !(state is Conflict)),
        out.1@ == if state is Missing { absent@.push(path) } else { absent@ },
{
    let missing = matches!(state,Existing::Missing);
    if missing { absent.push(path); }
    (group_compatible(compatible,missing,matches!(state,Existing::Equal)), absent)
}

fn admit_group<T>(mut ids:Vec<T>, mut pending:Vec<T>, compatible:bool, id:T, absent:Vec<T>)
    -> (out:(Vec<T>,Vec<T>))
    ensures out.0@ == if compatible { ids@.push(id) } else { ids@ },
        out.1@ == if compatible { pending@ + absent@ } else { pending@ },
{
    if let Some((id,mut files)) = accepted_group(compatible,id,absent) {
        ids.push(id);
        pending.append(&mut files);
    }
    (ids,pending)
}

/// Journal entries are appended only after the native link succeeds.
fn log_link<T,E>(result:Result<(),E>, created:&mut Vec<T>, entry:T) -> (out:Result<(),E>)
    ensures out == result, final(created)@ ==
        if result.is_ok() { old(created)@.push(entry) } else { old(created)@ },
{
    result?;
    created.push(entry);
    Ok(())
}

fn remove_owned<E,F>(live:(u64,u64), saved:(u64,u64), directory:bool, unlink:F)
    -> (out:Result<(),E>)
    where F:FnOnce(bool) -> Result<(),(bool,bool,E)>,
    requires unlink.requires((directory,)),
    ensures if live != saved { out == Ok::<_,E>(()) }
        else { exists|r:Result<(),(bool,bool,E)>| #[trigger] unlink.ensures((directory,),r)
            && out == match r {
                Ok(()) => Ok(()),
                Err((gone,not_empty,e)) =>
                    if gone || (directory && not_empty) { Ok(()) } else { Err(e) },
            } },
{
    if !same_created_entry(live.0,live.1,saved.0,saved.1) { return Ok(()); }
    let removed = unlink(directory);
    assert(unlink.ensures((directory,),removed));
    match removed {
        Ok(()) => Ok(()),
        Err((gone,not_empty,e)) => if gone || (directory && not_empty) { Ok(()) } else { Err(e) },
    }
}

/// Children precede parents. Stop at the first unhandled removal error.
fn undo<X,E,F:Fn(&X) -> Result<(),E>>(entries:&[X], remove:F) -> (out:Result<(),E>)
    requires forall|x:&X| remove.requires((x,)),
    ensures match out {
        Ok(()) => forall|i:int| 0 <= i < entries.len() ==>
            #[trigger] remove.ensures((&entries@[i],),Ok::<_,E>(())),
        Err(e) => exists|i:int| 0 <= i < entries.len()
            && #[trigger] remove.ensures((&entries@[i],),Err::<(),_>(e))
            && forall|j:int| i < j < entries.len() ==>
                #[trigger] remove.ensures((&entries@[j],),Ok::<_,E>(())),
    },
{
    let mut i = entries.len();
    while i > 0
        invariant i <= entries.len(), forall|x:&X| remove.requires((x,)),
            forall|j:int| i <= j < entries.len() ==>
                #[trigger] remove.ensures((&entries@[j],),Ok::<_,E>(())),
        decreases i,
    {
        i -= 1;
        remove(&entries[i])?;
    }
    Ok(())
}

/// A successful cleanup does not turn a failed installation into success.
fn finish_install<E,R,J>(written:Result<(),E>, rollback:R, join:J) -> (out:Result<(),E>)
    where R:FnOnce() -> Result<(),E>, J:FnOnce(E,E) -> E,
    requires rollback.requires(()), forall|first:E,second:E| join.requires((first,second)),
    ensures match written {
        Ok(()) => out == Ok::<_,E>(()),
        Err(first) => exists|cleaned: Result<(),E>| #[trigger] rollback.ensures((),cleaned)
            && match cleaned {
                Ok(()) => out == Err::<(),_>(first),
                Err(second) => out matches Err(e) && join.ensures((first,second),e),
            },
    },
{
    match written {
        Ok(()) => Ok(()),
        Err(first) => {
            let cleaned = rollback();
            assert(rollback.ensures((),cleaned));
            match cleaned {
                Ok(()) => Err(first),
                Err(second) => Err(join(first,second)),
            }
        },
    }
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Existing, InstallLock, complete_member, publish_archive, select_install_lock};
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

    // verus-boundary a2b0ce954c5e4ceab360bc6089058a761976cfa75b18ae526dc27053187b501f Supply non-following stat and unlink results to undo and remove_owned, including native missing and nonempty errors.
    fn rollback(target: &File, created: &[Created]) -> Result<()> {
        use rustix::fs::{AtFlags, statat, unlinkat};
        super::undo(created, |entry| {
            let (parent, name) = split_name(&entry.path);
            let dir = open_parents(target, parent, None)?;
            super::present(dir, (), |dir| -> Result<()> {
                let stat = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW);
                let live = super::lookup(stat.map_err(|e| (e == Errno::NOENT, e)))?;
                super::present(live, (), |live| {
                    super::remove_owned(
                        (live.st_dev as u64, live.st_ino as u64),
                        (entry.device, entry.inode),
                        entry.directory,
                        |directory| {
                            let flag = super::component_flags(
                                directory,
                                AtFlags::REMOVEDIR,
                                AtFlags::empty(),
                            );
                            unlinkat(&dir, name, flag)
                                .map_err(|e| (e == Errno::NOENT, e == Errno::NOTEMPTY, e.into()))
                        },
                    )
                })
            })
        })
    }

    // verus-boundary 72965d269a02c914cab49ed54f4502fe3cd0262023c2c381ff1a8a5217e328c4 Supply slash components, no-follow directory handles, mkdir outcomes and metadata to ordered, descend and new_parent.
    fn open_parents(
        root: &File,
        parent: &str,
        create: Option<&mut Vec<Created>>,
    ) -> Result<Option<File>> {
        let names: Vec<_> = parent.split_terminator('/').collect();
        let walk = super::ordered(
            (root.try_clone()?, create, String::new()),
            &names,
            |(dir, journal, prefix), &name, _| {
                let prefix = super::child_path(prefix, name);
                let open_dir =
                    || openat(&dir, name, directory_flags(), Mode::empty()).map(File::from);
                let opened = super::lookup(open_dir().map_err(|e| (e == Errno::NOENT, e.into())));
                let (next, journal) = super::descend(opened, journal, |entries| {
                    let made = rustix::fs::mkdirat(&dir, name, Mode::from_bits_truncate(0o755));
                    super::new_parent(
                        made.map_err(|e| (e == Errno::EXIST, e.into())),
                        entries,
                        || Ok(open_dir()?),
                        |entries, fd| {
                            let meta = fd.metadata()?;
                            entries.push(Created {
                                path: prefix.clone(),
                                device: meta.dev(),
                                inode: meta.ino(),
                                directory: true,
                            });
                            Ok(entries)
                        },
                    )
                })?;
                Ok((next, journal, prefix))
            },
        );
        super::parent_result(walk)
    }

    // verus-boundary 3dc77b4c52a0e037ac2418cc549d896cb059678b234742316a7d10f546de7437 Project file sizes to equal_length and stream the two admitted inputs into SHA-256.
    fn same_bytes(left: &mut File, right: &mut File) -> Result<bool> {
        use sha2::{Digest, Sha256};
        crate::record_stage::equal_length(left.metadata()?.len(), right.metadata()?.len(), || {
            let mut local = digest_io::IoWrapper(Sha256::new());
            let mut staged = digest_io::IoWrapper(Sha256::new());
            io::copy(left, &mut local)?;
            io::copy(right, &mut staged)?;
            Ok(local.0.finalize() == staged.0.finalize())
        })
    }

    // verus-boundary 46290c08cbbc0025e6cea2d763de475ad4a75d19917adacf3137110d030718dd Supply the final slash observation to split for parent and basename selection.
    fn split_name(path: &str) -> (&str, &str) {
        super::split(path, path.rsplit_once('/'))
    }

    // verus-boundary d63c0aa732b987dec4ac320ce9543580f7831475908a952a312f89635a6f2de1 Project stat, type and reopened file observations to lookup, present and compare_live.
    fn observe(target: &File, path: &str, source: &mut File) -> Result<Existing> {
        use rustix::fs::{AtFlags, FileType, statat};
        let (parent, name) = split_name(path);
        let dir = open_parents(target, parent, None)?;
        super::present(dir, Existing::Missing, |dir| {
            let stat = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW);
            let live = super::lookup(stat.map_err(|e| (e == Errno::NOENT, e)))?;
            super::present(live, Existing::Missing, |st| {
                let kind = FileType::from_raw_mode(st.st_mode);
                super::compare_live(
                    kind == FileType::RegularFile,
                    kind == FileType::Symlink,
                    || format!("linked cache entry: {path}").into(),
                    || {
                        let mut live = open_member(&dir, name)?;
                        super::require(
                            live.metadata()?.is_file(),
                            || "live cache entry changed type",
                        )?;
                        same_bytes(&mut live, source)
                    },
                )
            })
        })
    }

    // verus-boundary d792a4b1f5166642173b1553227b67d176d57c75704ada1340201bcddfd5aadd Provide opened staged files and native hard link results to ordered and log_link.
    fn install_missing(
        stage: &File,
        target: &File,
        paths: &[&String],
        created: &mut Vec<Created>,
    ) -> Result<()> {
        super::ordered(created, paths, |created, &path, _| -> Result<_> {
            let (parent, name) = split_name(path);
            let source_dir =
                open_parents(stage, parent, None)?.ok_or("missing staged directory")?;
            let source = open_member(&source_dir, name)?;
            super::require(
                source.metadata()?.is_file(),
                || "staged cache member is not regular",
            )?;
            let dest =
                open_parents(target, parent, Some(created))?.ok_or("missing cache directory")?;
            let meta = source.metadata()?;
            let entry = Created {
                path: path.clone(),
                device: meta.dev(),
                inode: meta.ino(),
                directory: false,
            };
            let linked =
                rustix::fs::linkat(&source_dir, name, &dest, name, rustix::fs::AtFlags::empty());
            super::log_link(linked, created, entry)?;
            Ok(created)
        })?;
        Ok(())
    }

    // verus-boundary 6c645a8cf30798600c914c01cddc746c8bcf9f2011a4a22c648e8c9704086415 Supply flock, request indexes, member observations and rollback to locked, ordered, consider, admit_group and finish_install.
    fn install_groups(
        stage: &Path,
        target: &Path,
        request: InstallRequest,
        lock: InstallLock,
    ) -> Result<String> {
        let operation = super::lock_operation(
            &lock,
            FlockOperation::LockExclusive,
            FlockOperation::NonBlockingLockExclusive,
        );
        let target = File::from(open(target, directory_flags(), Mode::empty())?);
        super::locked(
            lock,
            flock(&target, operation).map_err(|e| {
                (
                    e == Errno::WOULDBLOCK,
                    Box::<dyn std::error::Error>::from(e),
                )
            }),
            || "cache installation lock is held".into(),
        )?;
        let stage = File::from(open(stage, directory_flags(), Mode::empty())?);
        // The target lock is held across the complete preflight, all links and any rollback.
        let (_, _, accepted, missing) = super::ordered(
            (BTreeSet::new(), BTreeSet::new(), Vec::new(), Vec::new()),
            &request.groups,
            |(mut ids, names, accepted, missing), group, _| -> Result<_> {
                super::install_id(group.id.is_empty(), group.paths.len(), || {
                    ids.insert(&group.id)
                })?;
                let (names, compatible, absent) = super::ordered(
                    (names, true, Vec::new()),
                    &group.paths,
                    |(mut names, compatible, absent), path, _| -> Result<_> {
                        admit_name(path)?;
                        super::require(names.insert(path), || {
                            format!("duplicate staged file: {path}")
                        })?;
                        let mut source = open_member(&stage, path)?;
                        super::require(source.metadata()?.is_file(), || {
                            format!("invalid staged file: {path}")
                        })?;
                        let state = observe(&target, path, &mut source)?;
                        let (compatible, absent) = super::consider(compatible, absent, path, state);
                        Ok((names, compatible, absent))
                    },
                )?;
                let (accepted, missing) =
                    super::admit_group(accepted, missing, compatible, &group.id, absent);
                Ok((ids, names, accepted, missing))
            },
        )?;

        let mut created = Vec::new();
        let written = install_missing(&stage, &target, &missing, &mut created);
        super::finish_install(
            written,
            || rollback(&target, &created),
            |err, failure| format!("{err}; cache installation rollback: {failure}").into(),
        )?;
        let result = serde_json::json!({"restored":accepted,"installed":missing.len()});
        Ok(format!("{result}\n"))
    }

    // verus-boundary d847d06eb55c6a3b38df287a0b4081ee7186ad69da1f2cb2162a59c802c45143 Decode the install request and obtain the requested filesystem lock via select_install_lock.
    pub(super) fn install_command(args: &[String]) -> Result<String> {
        let lock = select_install_lock(args).ok_or(
            "expected install-groups --stage DIRECTORY --host-root DIRECTORY [--try-lock]",
        )?;
        let (request, channel) = crate::cli::batch_request("install-groups")?;
        let result = install_groups(Path::new(&args[1]), Path::new(&args[3]), request, lock)?;
        crate::cli::batch_reply(channel.as_ref(), result)
    }

    // verus-boundary 1fb0a22d3305a8aea996bdd6eee539bb6bd7d15e51230ad036d9fc69db993714 Decode stdin and convert paths after archive_args admits the unpack command.
    pub(super) fn unpack_command(args: &[String]) -> Result<String> {
        let (source, output) = super::archive_args(args, true)?;
        let (request, channel) = crate::cli::batch_request("unpack-files")?;
        let result = unpack(Path::new(source), Path::new(output), request)?;
        crate::cli::batch_reply(channel.as_ref(), result)
    }

    // verus-boundary 3abd4361bac60d7a15ac3f2efe3a63674fda00bacb985c9a546c33c5bac117b8 Decode stdin and convert paths after archive_args admits the pack command.
    pub(super) fn dispatch(args: &[String]) -> Result<String> {
        let (source, output) = super::archive_args(args, false)?;
        let (request, channel) = crate::cli::batch_request("pack-files")?;
        let result = pack(Path::new(source), Path::new(output), request)?;
        crate::cli::batch_reply(channel.as_ref(), result)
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
