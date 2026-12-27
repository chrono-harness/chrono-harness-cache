//! Snapshot a bounded collection of named records from multiple producers.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub fn batch_fits(live: usize, batch: usize, limit: usize) -> (fits: bool)
    ensures fits == (live + batch <= limit),
{
    live <= limit && batch <= limit - live
}

pub fn live_records(live: usize, before: Option<Option<u64>>, after: Option<Option<u64>>)
    -> (count: Option<usize>)
    ensures count == match (before, after) {
        (None, Some(Some(_))) => if live == usize::MAX { None } else { Some((live + 1) as usize) },
        (Some(Some(_)), Some(None)) => if live == 0 { None } else { Some((live - 1) as usize) },
        _ => Some(live),
    },
{
    match (before, after) {
        (None, Some(Some(_))) => live.checked_add(1),
        (Some(Some(_)), Some(None)) => live.checked_sub(1),
        _ => Some(live),
    }
}

pub enum RecordAction { Keep, Insert, Conflict }

pub fn record_action(conflicted: bool, present: bool, identical: bool) -> (step: RecordAction)
    ensures
        (step is Keep) == (conflicted || (present && identical)),
        (step is Insert) == (!conflicted && !present),
        (step is Conflict) == (!conflicted && present && !identical),
{
    if conflicted || (present && identical) { RecordAction::Keep }
    else if present { RecordAction::Conflict }
    else { RecordAction::Insert }
}

pub fn record_total(total:u64, size:u64, limit:u64, known:usize, count:usize) -> (next: Option<u64>)
    ensures
        next.is_some() == (known < count && total as int + size <= limit),
        next.is_some() ==> next.unwrap() as int == total as int + size,
{
    if known >= count || total > limit || size > limit-total {None} else {Some(total+size)}
}
pub enum Request { Stage, Combine, Zip }

/// Admit the exact argument shape before reading stdin or creating a directory.
pub fn record_args<'a>(args: &'a [String], command: Request)
    -> (out: Result<(&'a str, &'a str), &'static str>)
    ensures if args.len() != 4 {
        out == Err::<(&str, &str), _>(match command {
            Request::Stage => "expected stage-records --host-root DIR --stage-parent DIR",
            Request::Combine => "expected combine-record-batches --host-root DIR --stage-parent DIR",
            Request::Zip => "expected unpack-zip-records --archive FILE --stage-parent DIR",
        })
    } else if args@[0]@ != (if command is Zip { "--archive"@ } else { "--host-root"@ })
        || args@[2]@ != "--stage-parent"@ {
        out == Err::<(&str, &str), _>(match command {
            Request::Stage => "invalid stage-records options",
            Request::Combine => "invalid combine-record-batches options",
            Request::Zip => "invalid unpack-zip-records options",
        })
    } else { out matches Ok((root, parent)) && root@ == args@[1]@ && parent@ == args@[3]@ },
{
    if args.len() != 4 {
        return Err(match command {
            Request::Stage => "expected stage-records --host-root DIR --stage-parent DIR",
            Request::Combine => "expected combine-record-batches --host-root DIR --stage-parent DIR",
            Request::Zip => "expected unpack-zip-records --archive FILE --stage-parent DIR",
        });
    }
    let first = if matches!(command, Request::Zip) { "--archive" } else { "--host-root" };
    if args[0].as_str() != first || args[2].as_str() != "--stage-parent" {
        return Err(match command {
            Request::Stage => "invalid stage-records options",
            Request::Combine => "invalid combine-record-batches options",
            Request::Zip => "invalid unpack-zip-records options",
        });
    }
    Ok((args[1].as_str(), args[3].as_str()))
}

pub fn snapshot_length(regular: bool, len: u64, limit: u64) -> (out: Result<u64, &'static str>)
    ensures out == if regular && 0 < len <= limit { Ok::<_, &str>(len) }
        else { Err::<u64, _>("invalid record type or size") },
{
    if !regular || len == 0 || len > limit { Err("invalid record type or size") } else { Ok(len) }
}

pub fn finish_snapshot<D>(expected: u64, actual: u64, same: bool, hash: Option<&str>, digest: D)
    -> (out: Result<(), &'static str>)
    where D: FnOnce() -> String,
    requires digest.requires(()),
    ensures if expected != actual || !same { out == Err::<(), _>("record changed during snapshot") }
        else { match hash {
            None => out == Ok::<_, &str>(()),
            Some(h) => exists|observed: String| #[trigger] digest.ensures((), observed)
                && out == if h@ == observed@ { Ok::<_, &str>(()) }
                    else { Err::<(), _>("record content digest differs") },
        } },
{
    if expected != actual || !same { return Err("record changed during snapshot"); }
    if let Some(h) = hash {
        let observed = digest();
        if observed.as_str() != h { return Err("record content digest differs"); }
    }
    Ok(())
}

spec fn block_size(left: u64, width: usize) -> usize {
    if left < width { left as usize } else { width }
}

#[verifier::prophetic]
spec fn advanced<S,E,F>(from: (S,u64), to: (S,u64), width: usize, step: &F) -> bool
    where F: Fn(S, usize) -> Result<(S, usize), E>,
{
    let count = from.1 - to.1;
    0 < count <= block_size(from.1,width)
        && step.ensures((from.0,block_size(from.1,width)), Ok::<_, E>((to.0,count as usize)))
}

#[verifier::prophetic]
spec fn blocks<S, E, F>(start: S, bytes: u64, width: usize, history: Seq<(S, u64)>, step: &F) -> bool
    where F: Fn(S, usize) -> Result<(S, usize), E>,
{
    0 < history.len() && history[0] == (start, bytes)
    && forall|i: int| 0 <= i < history.len()-1 ==>
        #[trigger] advanced(history[i], history[i+1], width, step)
}

/// A zero count signals EOF during capture, or a mismatch during comparison.
/// The native step can advance by a short read, never beyond the requested block.
fn walk_bytes<S, E, F>(start: S, bytes: u64, width: usize, step: F)
    -> (out: Result<bool, E>)
    where F: Fn(S, usize) -> Result<(S, usize), E>,
    requires width > 0, forall|s: S, n: usize| step.requires((s, n)),
    ensures exists|history: Seq<(S, u64)>| #[trigger] blocks(start, bytes, width, history, &step)
        && {
            let (last, left) = history.last();
            let n = block_size(left, width);
            match out {
                Ok(true) => left == 0,
                Ok(false) => left > 0 && exists|state: S, k: usize|
                    #[trigger] step.ensures((last, n), Ok::<_, E>((state,k))) && (k == 0 || k > n),
                Err(e) => left > 0 && step.ensures((last, n), Err::<(S, usize), _>(e)),
            }
        },
{
    let mut state = start;
    let mut left = bytes;
    let ghost history = seq![(start, bytes)];
    while left > 0
        invariant width > 0, history.last() == (state, left),
            blocks(start, bytes, width, history, &step),
            forall|s: S, n: usize| step.requires((s, n)),
        decreases left,
    {
        let n = if left < width as u64 { left as usize } else { width };
        assert(n == block_size(left, width));
        let (next, k) = step(state, n)?;
        assert(step.ensures((state,n), Ok::<_, E>((next,k))));
        if k == 0 || k > n {
            assert(exists|s:S, used:usize| #[trigger] step.ensures((state,n), Ok::<_,E>((s,used)))
                && (used == 0 || used > n));
            return Ok(false);
        }
        let rest = left - k as u64;
        proof {
            let old = history;
            history = history.push((next, rest));
            assert forall|i: int| 0 <= i < history.len()-1 implies
                #[trigger] advanced(history[i],history[i+1],width,&step) by {
                if i < old.len()-1 {
                    assert(advanced(old[i],old[i+1],width,&step));
                } else {
                    assert(advanced((state,left),(next,rest),width,&step));
                }
            }
        }
        state = next;
        left = rest;
    }
    Ok(true)
}

#[verifier::prophetic]
spec fn record_prefix<S, X, E, F>(start: S, rows: Seq<X>, history: Seq<S>, visit: &F) -> bool
    where F: Fn(S, usize, X) -> Result<S,E>,
{
    0 < history.len() <= rows.len() + 1 && history[0] == start &&
        forall|i:int| 0 <= i < history.len()-1 ==>
            #[trigger] visit.ensures((history[i], i as usize, rows[i]), Ok::<_, E>(history[i+1]))
}

/// Consume owned snapshots once in input order. A failed visit ends the walk.
fn consume<S, X, E, F>(start: S, rows: Vec<X>, visit: F) -> (out: Result<S,E>)
    where F: Fn(S, usize, X) -> Result<S,E>,
    requires forall|s:S, i:usize, x:X| visit.requires((s, i, x)),
    ensures exists|history: Seq<S>| #[trigger] record_prefix(start, rows@, history, &visit)
        && match out {
            Ok(state) => history.len() == rows.len()+1 && history.last() == state,
            Err(e) => history.len() <= rows.len() &&
                visit.ensures((history.last(), (history.len()-1) as usize,
                    rows@[history.len()-1]), Err::<S,_>(e)),
        },
{
    let ghost all = rows@;
    let count = rows.len();
    let mut rest = rows.into_iter();
    let mut state = start;
    let ghost history = seq![start];
    let mut i = 0;
    while i < count
        invariant count == all.len(), all == rows@, i <= count,
            vstd::std_specs::iter::IteratorSpec::remaining(&rest) == all.skip(i as int),
            history.len() == i+1, history.last() == state,
            record_prefix(start, all, history, &visit),
            forall|s:S, i:usize, x:X| visit.requires((s, i, x)),
        decreases count - i,
    {
        proof { vstd::seq_lib::lemma_seq_skip_of_skip(all, i as int, 1); }
        let row = rest.next().unwrap();
        let next = visit(state, i, row)?;
        proof {
            let old = history;
            history = history.push(next);
            assert forall|j:int| 0 <= j < history.len()-1 implies
                #[trigger] visit.ensures((history[j], j as usize, all[j]), Ok::<_,E>(history[j+1])) by {
                if j < old.len()-1 {
                    assert(visit.ensures((old[j], j as usize, all[j]), Ok::<_,E>(old[j+1])));
                }
            }
        }
        state = next;
        i += 1;
    }
    Ok(state)
}

pub enum Change { Keep, Delete(u64), Insert(u64) }

/// A tombstone remains final. A new name must fit before publication.
fn change(prior: Option<Option<u64>>, same: bool, size: u64, total: u64,
    known: usize, max_names: usize, max_bytes: u64) -> (out: Result<Change, &'static str>)
    ensures match prior {
        Some(None) => out == Ok::<_, &str>(Change::Keep),
        Some(Some(old)) => out == if same && old == size { Ok::<_, &str>(Change::Keep) }
            else if total < old { Err::<Change,_>("missing conflicting record") }
            else { Ok::<_, &str>(Change::Delete((total-old) as u64)) },
        None => out == if known < max_names && total + size <= max_bytes {
            Ok::<_, &str>(Change::Insert((total+size) as u64))
        } else { Err::<Change,_>("record stage exceeds capacity") },
    },
{
    match record_action(prior == Some(None), prior.is_some(), prior == Some(Some(size)) && same) {
        RecordAction::Keep => Ok(Change::Keep),
        RecordAction::Conflict => match prior {
            Some(Some(old)) if old <= total => Ok(Change::Delete(total-old)),
            _ => Err("missing conflicting record"),
        },
        RecordAction::Insert => match record_total(total,size,max_bytes,known,max_names) {
            Some(next) => Ok(Change::Insert(next)),
            None => Err("record stage exceeds capacity"),
        },
    }
}

fn commit_change<E, R, I>(action: Change, size: u64, remove: R, insert: I)
    -> (out: Result<Option<(u64, Option<u64>)>, E>)
    where R: FnOnce() -> Result<(), E>, I: FnOnce() -> Result<(), E>,
    requires remove.requires(()), insert.requires(()),
    ensures match action {
        Change::Keep => out == Ok::<_,E>(None::<(u64,Option<u64>)>),
        Change::Delete(next) => match out {
            Err(e) => remove.ensures((), Err::<(),_>(e)),
            Ok(row) => remove.ensures((), Ok::<_,E>(())) && row == Some((next,None::<u64>)),
        },
        Change::Insert(next) => match out {
            Err(e) => insert.ensures((), Err::<(),_>(e)),
            Ok(row) => insert.ensures((), Ok::<_,E>(())) && row == Some((next,Some(size))),
        },
    },
{
    match action {
        Change::Keep => Ok(None),
        Change::Delete(next) => { remove()?; Ok(Some((next,None))) },
        Change::Insert(next) => { insert()?; Ok(Some((next,Some(size)))) },
    }
}

fn batch_limit(live: usize, count: usize, names: usize, used: u64, max: u64)
    -> (out: Result<u64, &'static str>)
    ensures out == if live + count > names { Err::<u64,_>("batch exceeds remaining record count") }
        else if used > max { Err::<u64,_>("record stage exceeds capacity") }
        else { Ok::<_,&str>((max-used) as u64) },
{
    if !batch_fits(live, count, names) { Err("batch exceeds remaining record count") }
    else if used > max { Err("record stage exceeds capacity") }
    else { Ok(max-used) }
}

fn member_limit(unique: bool, limit: u64, remaining: u64) -> (out: Result<u64, &'static str>)
    ensures out == if unique { Ok::<_, &str>(if limit <= remaining { limit } else { remaining }) }
        else { Err::<u64, _>("duplicate record in one batch") },
{
    if !unique { Err("duplicate record in one batch") }
    else { Ok(if limit <= remaining { limit } else { remaining }) }
}

/// Reject only the failing preflight. Once merging starts, an error is fatal.
fn apply_batch<S,X,E,F,R>(state: S, index: usize, pending: Result<Vec<X>, E>, reject: R, merge: F)
    -> (out: Result<S, E>)
    where R: FnOnce(S, usize, E) -> S, F: Fn(S, usize, X) -> Result<S,E>,
    requires forall|e:E| reject.requires((state, index, e)),
        forall|s:S, i:usize, x:X| merge.requires((s,i,x)),
    ensures match pending {
        Err(e) => out matches Ok(s) && reject.ensures((state, index, e), s),
        Ok(rows) => exists|history: Seq<S>| #[trigger] record_prefix(state, rows@, history, &merge)
            && match out {
                Ok(last) => history.len() == rows.len()+1 && history.last() == last,
                Err(e) => history.len() <= rows.len() &&
                    merge.ensures((history.last(), (history.len()-1) as usize,
                        rows@[history.len()-1]), Err::<S,_>(e)),
            },
    },
{
    match pending {
        Err(e) => Ok(reject(state, index, e)),
        Ok(rows) => consume(state, rows, merge),
    }
}

fn stage_receipt<T,E,B,K>(total: u64, empty: B, keep: K) -> (out: Result<T,E>)
    where B: FnOnce() -> Result<T,E>, K: FnOnce() -> Result<T,E>,
    requires empty.requires(()), keep.requires(()),
    ensures if total == 0 { empty.ensures((),out) }
        else { keep.ensures((),out) },
{
    if total == 0 { empty() } else { keep() }
}

pub(super) fn equal_length<E,F>(actual: u64, expected: u64, compare: F) -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires compare.requires(()),
    ensures if actual != expected { out == Ok::<_,E>(false) } else { compare.ensures((),out) },
{
    if actual != expected { Ok(false) } else { compare() }
}

fn compared(n: usize, equal: bool) -> (advance: usize)
    ensures advance == if equal { n } else { 0usize },
{
    if equal { n } else { 0 }
}

fn identical_record<E,F>(prior: Option<Option<u64>>, size: u64, compare: F)
    -> (out: Result<bool, E>)
    where F: FnOnce() -> Result<bool,E>,
    requires compare.requires(()),
    ensures if prior == Some(Some(size)) { compare.ensures((),out) } else { out == Ok::<_,E>(false) },
{
    if prior == Some(Some(size)) { compare() } else { Ok(false) }
}

fn finish_copy(complete: bool) -> (out: Result<(), &'static str>)
    ensures out == if complete { Ok::<_,&str>(()) } else { Err::<(),_>("incomplete record snapshot") },
{
    if complete { Ok(()) } else { Err("incomplete record snapshot") }
}

fn hash_block<H, F>(expected: Option<&str>, state: H, update: F) -> (out: H)
    where F: FnOnce(H) -> H,
    requires update.requires((state,)),
    ensures if expected.is_some() { update.ensures((state,),out) } else { out == state },
{
    if expected.is_some() { update(state) } else { state }
}

fn remaining_bytes(left: u64, size: u64) -> (out: Result<u64,&'static str>)
    ensures out == if size <= left { Ok::<_,&str>((left-size) as u64) }
        else { Err::<u64,_>("invalid record type or size") },
{
    if size > left { Err("invalid record type or size") } else { Ok(left-size) }
}

fn remember<T>(mut order: Vec<T>, before: Option<Option<u64>>, name: T) -> (out: Vec<T>)
    ensures out@ == if before.is_none() { order@.push(name) } else { order@ },
{
    if before.is_none() { order.push(name); }
    order
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::archive::{admit_name, identity, open_member};
    use rustix::fs::{Mode, OFlags, open};
    use serde::Deserialize;
    use serde_json::json;
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        fs::{self, File},
        io::{self, Read, Seek, Write},
        path::Path,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        path: String,
        sha256: Option<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Stage {
        records: Vec<Record>,
        max_records: usize,
        max_record_bytes: u64,
        max_bytes: u64,
    }

    // verus-boundary c6e75bc01f608dd982dd92bc85b08475dea7892c95f72f6d40f4cf1325b429d4 Supply descriptor metadata, bounded reads, writes, hashing and permissions to snapshot_length, walk_bytes and finish_snapshot.
    fn snapshot(
        root: &File,
        record: &Record,
        scratch: &Path,
        limit: u64,
    ) -> Result<(tempfile::NamedTempFile, u64)> {
        let mut source = open_member(root, &record.path)?;
        let before = source.metadata()?;
        let size = super::snapshot_length(before.is_file(), before.len(), limit)?;
        let mut candidate = tempfile::NamedTempFile::new_in(scratch)?;
        let mut digest = Sha256::new();
        const BLOCK: usize = 32768;
        let mut buf = [0u8; BLOCK];
        let complete = super::walk_bytes(
            (&mut source, &mut candidate, &mut digest, &mut buf),
            size,
            BLOCK,
            |(input, file, hash, buf), n| -> io::Result<_> {
                let count = input.read(&mut buf[..n])?;
                file.write_all(&buf[..count])?;
                let hash = super::hash_block(record.sha256.as_deref(), hash, |hash| {
                    hash.update(&buf[..count]);
                    hash
                });
                Ok(((input, file, hash, buf), count))
            },
        )?;
        super::finish_copy(complete)?;
        let after = source.metadata()?;
        super::finish_snapshot(
            size,
            after.len(),
            crate::archive::same_input(identity(&before), identity(&after)),
            record.sha256.as_deref(),
            || hex::encode(digest.finalize()),
        )?;
        candidate.as_file().set_permissions(before.permissions())?;
        Ok((candidate, size))
    }

    // verus-boundary 1c65c99744bbfe73931136537dd1b3b945028cb1d8fe3f6f4f34afb1e87812c4 Supply paired exact reads and slice equality to equal_length and walk_bytes.
    fn equal_bytes(existing: &Path, candidate: &mut File, size: u64) -> Result<bool> {
        let mut previous = File::open(existing)?;
        super::equal_length(previous.metadata()?.len(), size, || {
            candidate.rewind()?;
            const BLOCK: usize = 16384;
            let mut left = [0u8; BLOCK];
            let mut right = [0u8; BLOCK];
            super::walk_bytes(
                (&mut previous, candidate, &mut left, &mut right),
                size,
                BLOCK,
                |(file, other, left, right), n| {
                    file.read_exact(&mut left[..n])?;
                    other.read_exact(&mut right[..n])?;
                    let read = super::compared(n, left[..n] == right[..n]);
                    Ok(((file, other, left, right), read))
                },
            )
        })
    }

    #[derive(Default)]
    struct Index {
        names: BTreeMap<String, Option<u64>>,
        total: u64,
    }

    // verus-boundary c548f0f9975aa604b6770cefc75c64db93fe5ab599102b7e25b1bf73a024532a Project native map entries and supply comparison, removal and no-clobber persistence for change and commit_change.
    fn merge_record(
        name: &str,
        mut candidate: tempfile::NamedTempFile,
        size: u64,
        target: &Path,
        index: &mut Index,
        max_records: usize,
        max_bytes: u64,
    ) -> Result<()> {
        let prior = index.names.get(name).copied();
        let same = super::identical_record(prior, size, || {
            equal_bytes(target, candidate.as_file_mut(), size)
        })?;
        let action = super::change(
            prior,
            same,
            size,
            index.total,
            index.names.len(),
            max_records,
            max_bytes,
        )?;
        let updated = super::commit_change(
            action,
            size,
            || -> Result<()> { Ok(fs::remove_file(target)?) },
            || -> Result<()> {
                candidate.persist_noclobber(target)?;
                Ok(())
            },
        )?;
        if let Some((total, row)) = updated {
            index.total = total;
            index.names.insert(name.to_owned(), row);
        }
        Ok(())
    }

    // verus-boundary 5bc7eee4bdca7ffa769395dc01def152a39bf20be5077337f141d2f41a5705c1 Decode stdin, open the private directory and project snapshot and merge_record results through consume and stage_receipt.
    pub(super) fn stage(args: &[String]) -> Result<String> {
        let (root, parent) = super::record_args(args, super::Request::Stage)?;
        let (spec, channel) = crate::cli::batch_request::<Stage>("stage-records")?;
        let empty = || {
            crate::cli::batch_reply(
                channel.as_ref(),
                json!({"path":null,"records":0,"bytes":0}).to_string() + "\n",
            )
        };
        super::stage_receipt(spec.records.len() as u64, empty, || {
            let root = File::from(open(
                root,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
                Mode::empty(),
            )?);
            let dir = tempfile::Builder::new()
                .prefix("upload-")
                .tempdir_in(parent)?;
            let index = super::consume(
                Index::default(),
                spec.records,
                |mut index, _, record| -> Result<_> {
                    admit_name(&record.path)?;
                    let name = record
                        .path
                        .rsplit('/')
                        .next()
                        .ok_or("missing record name")?;
                    let (candidate, size) =
                        snapshot(&root, &record, dir.path(), spec.max_record_bytes)?;
                    merge_record(
                        name,
                        candidate,
                        size,
                        &dir.path().join(name),
                        &mut index,
                        spec.max_records,
                        spec.max_bytes,
                    )?;
                    Ok(index)
                },
            )?;
            super::stage_receipt(index.total, empty, || {
                let kept = index.names.values().filter(|x| x.is_some()).count();
                let receipt = json!({"path":dir.path(),"records":kept,"bytes":index.total})
                    .to_string()
                    + "\n";
                let receipt = crate::cli::batch_reply(channel.as_ref(), receipt)?;
                let _ = dir.keep();
                Ok(receipt)
            })
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Batches {
        batches: Vec<Vec<Record>>,
        max_records: usize,
        max_record_bytes: u64,
        max_bytes: u64,
    }

    #[derive(Default)]
    struct Combined {
        index: Index,
        live: usize,
        order: Vec<String>,
        rejected: Vec<serde_json::Value>,
    }

    // verus-boundary abdcd9f8f75b53a9b388f3e60b7cb55d1ba7582b0fa3579b6d5d44204d15b531 Project ordered JSON batches and native snapshots into consume and apply_batch. Supply names, sizes and diagnostics for the receipt.
    pub(super) fn combine(args: &[String]) -> Result<String> {
        let (root, parent) = super::record_args(args, super::Request::Combine)?;
        let (spec, channel) = crate::cli::batch_request::<Batches>("combine-record-batches")?;
        let root = File::from(open(
            root,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?);
        let dir = tempfile::Builder::new()
            .prefix("records-")
            .tempdir_in(parent)?;
        let combined = super::consume(Combined::default(), spec.batches, |state, index, batch| {
            // Preflight all inputs against the remaining live capacity before any merge.
            let pending = (|| -> Result<Vec<_>> {
                let remaining = super::batch_limit(
                    state.live,
                    batch.len(),
                    spec.max_records,
                    state.index.total,
                    spec.max_bytes,
                )?;
                let (_, _, files) = super::consume(
                    (remaining, std::collections::BTreeSet::new(), Vec::new()),
                    batch,
                    |(left, mut seen, mut files), _, record| -> Result<_> {
                        admit_name(&record.path)?;
                        let name = record
                            .path
                            .rsplit('/')
                            .next()
                            .ok_or("missing record name")?
                            .to_owned();
                        let limit = super::member_limit(
                            seen.insert(name.clone()),
                            spec.max_record_bytes,
                            left,
                        )?;
                        let (file, size) = snapshot(&root, &record, dir.path(), limit)?;
                        files.push((name, file, size));
                        Ok((super::remaining_bytes(left, size)?, seen, files))
                    },
                )?;
                Ok(files)
            })();
            super::apply_batch(
                state,
                index,
                pending,
                |mut state, batch, error| {
                    state
                        .rejected
                        .push(json!({"batch":batch,"error":error.to_string()}));
                    state
                },
                |mut state, _, (name, file, size)| {
                    let before = state.index.names.get(&name).copied();
                    // Tombstones only count against the single-stage quota.
                    merge_record(
                        &name,
                        file,
                        size,
                        &dir.path().join(&name),
                        &mut state.index,
                        usize::MAX,
                        spec.max_bytes,
                    )?;
                    state.live = super::live_records(
                        state.live,
                        before,
                        state.index.names.get(&name).copied(),
                    )
                    .ok_or("invalid live record count")?;
                    state.order = super::remember(state.order, before, name);
                    Ok(state)
                },
            )
        })?;
        let Combined {
            index,
            live,
            order,
            rejected,
        } = combined;
        let first_seen = order
            .into_iter()
            .map(|name| {
                let kept = index.names[&name].is_some();
                json!({"name":name,"kept":kept})
            })
            .collect::<Vec<_>>();
        let receipt=json!({"path":dir.path(),"records":live,"bytes":index.total,"conflicts":index.names.len()-live,"first_seen":first_seen,"rejected":rejected}).to_string()+"\n";
        let receipt = crate::cli::batch_reply(channel.as_ref(), receipt)?;
        let _ = dir.keep();
        Ok(receipt)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6aa1b2a1d4e29ba74c0dc9bb79272c53af1b6ee14068793b4e9e85fd0887af2 Forward the native staging result to the CLI.
pub(crate) fn dispatch(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::stage(args)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa0c6ea59a344daa93de5f1dbe59f5b07a79ce97feffb1978f9565aac88c06bd Forward the native merge result to the CLI.
pub(crate) fn combine(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::combine(args)
}
