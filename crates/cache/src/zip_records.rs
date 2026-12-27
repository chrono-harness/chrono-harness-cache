//! Restore a flat ZIP of independently produced records into a private staging directory.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringExecFns;

verus! {
pub fn zip_header(same_name: bool, same_method: bool, encrypted: bool) -> (ok: bool)
    ensures ok == (same_name && same_method && !encrypted),
{
    same_name && same_method && !encrypted
}

/// The native decoder supplies ranges sorted by local header offset.
pub fn ranges_disjoint(ranges: &[(u64,u64)]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 < i < ranges.len() ==> ranges@[i-1].1 <= ranges@[i].0),
{
    let mut i = 1usize;
    while i < ranges.len()
        invariant 1 <= i, forall|j:int| 0 < j < i ==> ranges@[j-1].1 <= ranges@[j].0,
        decreases ranges.len()-i,
    {
        if ranges[i-1].1 > ranges[i].0 { return false; }
        i += 1;
    }
    true
}

pub fn zip_member(kind: u32, method: u16, encrypted: bool, size: u64, limit: u64) -> (ok: bool)
    ensures ok == ((kind == 0 || kind == 8) && (method == 0 || method == 8)
                    && !encrypted && size <= limit),
{
    (kind == 0 || kind == 8) && (method == 0 || method == 8) && !encrypted && size <= limit
}
fn source_length(regular: bool, length: u64, max: u64) -> (out: Result<u64,&'static str>)
    ensures out == if regular && length <= max { Ok::<_,&str>(length) }
        else { Err::<u64,_>("invalid ZIP source type or size") },
{
    if regular && length <= max { Ok(length) } else { Err("invalid ZIP source type or size") }
}

fn zip_length(expected: u64, actual: u64, member: bool) -> (out: Result<(), &'static str>)
    ensures out == if expected == actual { Ok::<_,&str>(()) }
        else if member { Err::<(),_>("ZIP record size differs") }
        else { Err::<(),_>("ZIP source length changed") },
{
    if expected == actual { Ok(()) }
    else if member { Err("ZIP record size differs") }
    else { Err("ZIP source length changed") }
}

fn admit_entry(slash: bool, backslash: bool, has_name: bool, kind: u32, method: u16,
    encrypted: bool, size: u64, limit: u64) -> (out: Result<bool,&'static str>)
    ensures out == if slash || backslash || !has_name { Err::<bool,_>("expected a flat ZIP record name") }
        else if (kind == 0 || kind == 8) && (method == 0 || method == 8)
                && !encrypted && size <= limit { Ok::<_,&str>(method == 8) }
        else { Err::<bool,_>("invalid ZIP record type, method or size") },
{
    if slash || backslash || !has_name { return Err("expected a flat ZIP record name"); }
    if !zip_member(kind, method, encrypted, size, limit) {
        return Err("invalid ZIP record type, method or size");
    }
    Ok(method == 8)
}

fn check_local(same_name: bool, same_method: bool, encrypted: bool, end: u64, directory: u64)
    -> (out: Result<(), &'static str>)
    ensures out == if !same_name || !same_method || encrypted {
        Err::<(),_>("ZIP record differs from its local header")
    } else if end > directory { Err::<(),_>("ZIP member intersects its directory") }
    else { Ok::<_,&str>(()) },
{
    if !zip_header(same_name, same_method, encrypted) {
        Err("ZIP record differs from its local header")
    } else if end > directory { Err("ZIP member intersects its directory") }
    else { Ok(()) }
}

fn finish_zip<F>(count: usize, expected: u64, disjoint: F) -> (out: Result<(), &'static str>)
    where F: FnOnce() -> bool,
    requires disjoint.requires(()),
    ensures if count != expected { out == Err::<(),_>("ZIP entry count differs") }
        else { (disjoint.ensures((), true) && out == Ok::<_,&str>(()))
            || (disjoint.ensures((), false) && out == Err::<(),_>("overlapping ZIP records")) },
{
    if count as u64 != expected { return Err("ZIP entry count differs"); }
    if !disjoint() { return Err("overlapping ZIP records"); }
    Ok(())
}

#[verifier::prophetic]
spec fn zipped<S,X,N,C>(state: S, total: u64, index: usize, max: u64, limit: usize,
    next: &N, copy: &C, out: Result<(S, Option<u64>), String>) -> bool
    where N: Fn(S) -> Result<(S, Option<(X,u64)>), String>, C: Fn(S, X, u64) -> Result<S,String>,
{
    exists|read: Result<(S, Option<(X,u64)>), String>| #[trigger] next.ensures((state,),read)
        && match read {
            Err(e) => out == Err::<(S, Option<u64>),_>(e),
            Ok((s,None)) => out == Ok::<_,String>((s,None::<u64>)),
            Ok((s,Some((entry,size)))) =>
                if index >= limit || total + size > max {
                    out matches Err(e) && e@ == "ZIP records exceed capacity"@
                } else {
                    match out {
                        Err(e) => copy.ensures((s,entry,size),Err::<S,_>(e)),
                        Ok((written,Some(sum))) => sum == total + size
                            && copy.ensures((s,entry,size),Ok::<_,String>(written)),
                        _ => false,
                    }
                },
        }
}

fn zip_step<S,X,N,C>(state: S, total: u64, index: usize, max: u64, limit: usize,
    next: &N, copy: &C) -> (out: Result<(S, Option<u64>), String>)
    where N: Fn(S) -> Result<(S, Option<(X,u64)>), String>, C: Fn(S, X, u64) -> Result<S,String>,
    requires forall|s:S| next.requires((s,)), forall|s:S,x:X,size:u64| copy.requires((s,x,size)),
    ensures zipped(state,total,index,max,limit,next,copy,out),
        out matches Ok((_,Some(sum))) ==> index < limit && total <= sum <= max,
{
    let (s, member) = next(state)?;
    let (entry, size) = match member {
        None => return Ok((s,None)),
        Some(pair) => pair,
    };
    match super::record_stage::record_total(total,size,max,index,limit) {
        None => Err("ZIP records exceed capacity".to_string()),
        Some(sum) => Ok((copy(s,entry,size)?, Some(sum))),
    }
}

#[verifier::prophetic]
spec fn zip_prefix<S,X,N,C>(start: S, history: Seq<(S,u64)>, max: u64, limit: usize,
    next: &N, copy: &C) -> bool
    where N: Fn(S) -> Result<(S, Option<(X,u64)>), String>, C: Fn(S, X, u64) -> Result<S,String>,
{
    0 < history.len() <= limit + 1 && history[0] == (start, 0u64)
        && forall|i:int| 0 <= i < history.len()-1 ==>
            #[trigger] zipped(history[i].0,history[i].1,i as usize,max,limit,next,copy,
                Ok::<_,String>((history[i+1].0,Some(history[i+1].1))))
}

/// Stream the central directory. Charge each member before opening it.
/// Normal termination requires the actual end marker, even at capacity.
fn walk_zip<S,X,N,C>(start: S, max: u64, limit: usize, next: N, copy: C)
    -> (out: Result<(S,usize,u64),String>)
    where N: Fn(S) -> Result<(S, Option<(X,u64)>), String>, C: Fn(S, X, u64) -> Result<S,String>,
    requires forall|s:S| next.requires((s,)), forall|s:S,x:X,size:u64| copy.requires((s,x,size)),
    ensures exists|history: Seq<(S,u64)>| #[trigger] zip_prefix(start,history,max,limit,&next,&copy)
        && match out {
            Ok((s,count,total)) => count+1 == history.len() && total == history.last().1
                && total <= max && zipped(history.last().0,total,count,max,limit,&next,&copy,
                    Ok::<_,String>((s,None::<u64>))),
            Err(e) => zipped(history.last().0,history.last().1,(history.len()-1) as usize,max,limit,
                &next,&copy,Err::<(S,Option<u64>),_>(e)),
        },
{
    let mut state = start;
    let mut total = 0u64;
    let mut i = 0usize;
    let ghost history = seq![(start, 0u64)];
    loop
        invariant i <= limit, total <= max, history.len() == i+1, history.last() == (state,total),
            zip_prefix(start,history,max,limit,&next,&copy),
            forall|s:S| next.requires((s,)), forall|s:S,x:X,size:u64| copy.requires((s,x,size)),
        decreases limit-i,
    {
        let (written, sum) = zip_step(state,total,i,max,limit,&next,&copy)?;
        let value = match sum {
            None => return Ok((written,i,total)),
            Some(value) => value,
        };
        proof {
            let old = history;
            history = history.push((written,value));
            assert forall|j:int| 0 <= j < history.len()-1 implies
                #[trigger] zipped(history[j].0,history[j].1,j as usize,max,limit,&next,&copy,
                    Ok::<_,String>((history[j+1].0,Some(history[j+1].1)))) by {
                if j < old.len()-1 {
                    assert(zipped(old[j].0,old[j].1,j as usize,max,limit,&next,&copy,
                        Ok::<_,String>((old[j+1].0,Some(old[j+1].1)))));
                }
            }
        }
        state = written;
        total = value;
        i += 1;
    }
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        archive::admit_name,
        record_stage::{Request, record_args},
    };
    use flate2::bufread::DeflateDecoder;
    use rawzip::ZipArchive;
    use serde::Deserialize;
    use std::{
        fs::{File, OpenOptions},
        io::{self, Read},
        path::Path,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Limits {
        max_archive_bytes: u64,
        max_record_bytes: u64,
        max_bytes: u64,
        max_records: usize,
    }

    // verus-boundary 966709d7c0b84b0fb2f9269e9e237d3e6f2bbc0b58b32543a7202ebefc0a2443 Supply rawzip metadata, native decoding and file writes to walk_zip, entry admission, byte checks and finish_zip.
    pub(super) fn unpack(args: &[String]) -> Result<String> {
        let (path, parent) = record_args(args, Request::Zip)?;
        let (limits, channel) = crate::cli::batch_request::<Limits>("unpack-zip-records")?;
        use std::os::unix::fs::OpenOptionsExt;
        let flags = rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK;
        let source = OpenOptions::new()
            .read(true)
            .custom_flags(flags.bits() as i32)
            .open(path)?;
        let metadata = source.metadata()?;
        let length =
            super::source_length(metadata.is_file(), metadata.len(), limits.max_archive_bytes)?;
        let mut bytes = Vec::new();
        source
            .take(length.saturating_add(1))
            .read_to_end(&mut bytes)?;
        super::zip_length(length, bytes.len() as u64, false)?;
        let archive = ZipArchive::from_slice(&bytes)?;
        let dir = tempfile::Builder::new()
            .prefix("records-")
            .tempdir_in(parent)?;
        let ((_, names, mut ranges), count, total) = super::walk_zip(
            (archive.entries(), Vec::new(), Vec::new()),
            limits.max_bytes,
            limits.max_records,
            |(mut entries, names, ranges)| {
                let entry = entries.next_entry().map_err(|e| e.to_string())?;
                let member = entry
                    .map(|entry| -> Result<_> {
                        let name = std::str::from_utf8(entry.file_path().as_bytes())?;
                        admit_name(name)?;
                        let method = entry.compression_method();
                        let size = entry.uncompressed_size_hint();
                        let deflated = super::admit_entry(
                            name.contains('/'),
                            name.contains('\\'),
                            Path::new(name).file_name().is_some(),
                            entry.external_attributes() >> 28,
                            method.as_u16(),
                            entry.flags().is_encrypted(),
                            size,
                            limits.max_record_bytes,
                        )?;
                        Ok((
                            (
                                name,
                                method,
                                deflated,
                                entry.wayfinder(),
                                entry.local_header_offset(),
                            ),
                            size,
                        ))
                    })
                    .transpose()
                    .map_err(|e| e.to_string())?;
                Ok(((entries, names, ranges), member))
            },
            |(entries, mut names, mut ranges), (name, method, deflated, location, offset), size| {
                let local = archive.get_entry(location).map_err(|e| e.to_string())?;
                let header = local.local_header();
                let (_, end) = local.compressed_data_range();
                super::check_local(
                    header.file_path().as_bytes() == name.as_bytes(),
                    header.compression_method() == method,
                    header.flags().is_encrypted(),
                    end,
                    archive.directory_offset(),
                )?;
                let mut target =
                    File::create_new(dir.path().join(name)).map_err(|e| e.to_string())?;
                let data = local.data();
                let reader: Box<dyn Read> = if deflated {
                    Box::new(DeflateDecoder::new(data))
                } else {
                    Box::new(data)
                };
                let copied = io::copy(
                    &mut local.verifying_reader(reader).take(size.saturating_add(1)),
                    &mut target,
                )
                .map_err(|e| e.to_string())?;
                super::zip_length(size, copied, true)?;
                names.push(name);
                ranges.push((offset, end));
                Ok((entries, names, ranges))
            },
        )?;
        super::finish_zip(count, archive.entries_hint(), || {
            ranges.sort_unstable();
            super::ranges_disjoint(&ranges)
        })?;
        let receipt =
            serde_json::json!({"path":dir.path(),"names":names,"bytes":total}).to_string() + "\n";
        let receipt = crate::cli::batch_reply(channel.as_ref(), receipt)?;
        let _ = dir.keep();
        Ok(receipt)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 62a8d7dd5876e3a0a1d34eb666d15795c296f02384685f633e9b190f35100343 Forward the native ZIP decoder result to CLI dispatch.
pub(crate) fn dispatch(args: &[String]) -> std::result::Result<String, Box<dyn std::error::Error>> {
    native::unpack(args)
}
