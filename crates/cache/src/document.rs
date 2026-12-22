//! Reject ambiguous cache input documents before deserializing their declared types.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
spec fn at(raw: Seq<u8>, start: int, token: Seq<u8>) -> bool {
    0 <= start && start + token.len() <= raw.len()
        && forall|j:int| 0 <= j < token.len() ==> raw[start + j] == token[j]
}

fn token_at(raw: &[u8], start: usize, token: &[u8]) -> (found: bool)
    ensures found == at(raw@, start as int, token@),
{
    if start > raw.len() || token.len() > raw.len() - start { return false; }
    let mut j = 0;
    while j < token.len()
        invariant j <= token.len(), start + token.len() <= raw.len(),
            forall|k:int| 0 <= k < j ==> raw@[start + k] == token@[k],
        decreases token.len() - j,
    {
        if raw[start + j] != token[j] {
            assert(!at(raw@, start as int, token@));
            return false;
        }
        j += 1;
    }
    true
}

spec fn location(raw: Seq<u8>, i: int) -> bool {
    at(raw, 0, "duplicate entry with key ".spec_bytes())
        && "duplicate entry with key ".spec_bytes().len() <= i
        && at(raw, i, " at line ".spec_bytes())
}

/// A quoted JSON key can itself contain " at line ". Only the final separator
/// introduces the parser location, and only for a duplicate-key diagnostic.
fn duplicate_fields(raw: &[u8]) -> (out: Option<(usize, usize, usize)>)
    ensures match out {
        None => forall|i:int| !location(raw@, i),
        Some((start, end, suffix)) => start == "duplicate entry with key ".spec_bytes().len()
            && location(raw@, end as int) && suffix == end + " at line ".spec_bytes().len()
            && start <= end && suffix <= raw.len()
            && forall|j:int| j > end ==> !location(raw@, j),
    },
{
    let prefix = "duplicate entry with key ".as_bytes();
    let marker = " at line ".as_bytes();
    if !token_at(raw, 0, prefix) || marker.len() > raw.len() { return None; }
    let mut end = raw.len() - marker.len();
    while end >= prefix.len()
        invariant end + marker.len() <= raw.len(), at(raw@, 0, prefix@),
            marker@ == " at line ".spec_bytes(), prefix@ == "duplicate entry with key ".spec_bytes(),
            forall|j:int| j > end ==> !location(raw@, j),
        decreases end,
    {
        if token_at(raw, end, marker) {
            return Some((prefix.len(), end, end + marker.len()));
        }
        assert(!location(raw@, end as int));
        if end == 0 { return None; }
        end -= 1;
    }
    None
}

/// Adopt a duplicate-key diagnostic only when the parser supplied a quoted key that decodes.
pub fn duplicate_diagnostic<K, D, L, E, P, F>(fields: Option<(K,L)>, parse: P, format: F) -> (out: Option<E>)
    where P: FnOnce(K) -> Option<D>, F: FnOnce(D,L) -> E,
    requires forall|key: K| parse.requires((key,)), forall|key: D, loc: L| format.requires((key,loc)),
    ensures match fields {
        None => out.is_none(),
        Some((quoted, loc)) => exists|key: Option<D>| #[trigger] parse.ensures((quoted,),key) &&
            match key { None => out.is_none(), Some(value) =>
                match out { Some(e) => format.ensures((value,loc),e), None => false } },
    },
{
    let (quoted, loc) = match fields { None => return None, Some(pair) => pair };
    let key = parse(quoted);
    assert(parse.ensures((quoted,),key));
    match key { None => None, Some(value) => Some(format(value,loc)) }
}

/// The strict parse precedes conversion to the requested document type. Preserve the first error.
pub fn decode_document<P, J, V, E, C, D>(
    parsed: Result<P, E>, convert: C, decode: D,
) -> (out: Result<V, E>)
    where C: FnOnce(P) -> Result<J, E>, D: FnOnce(J) -> Result<V, E>,
    requires forall|p: P| convert.requires((p,)), forall|j: J| decode.requires((j,)),
    ensures match parsed {
        Err(error) => out == Err::<V, E>(error),
        Ok(p) => exists|json: Result<J,E>| #[trigger] convert.ensures((p,), json) &&
            match json { Err(error) => out == Err::<V,E>(error), Ok(value) => decode.ensures((value,), out) },
    },
{
    let value = match parsed { Err(error) => return Err(error), Ok(p) => p };
    let converted = convert(value);
    assert(convert.ensures((value,), converted));
    match converted { Err(error) => Err(error), Ok(json) => decode(json) }
}

/// Pass the original bytes to the parser. Preserve its error unless both the
/// duplicate fields and their quoted key could be recovered.
fn strict_json<T, P, R>(bytes: &[u8], parse: P, render: R) -> (out: Result<T, String>)
    where P: FnOnce(&[u8]) -> Result<T, String>,
        R: FnOnce(&str, usize, usize, usize) -> Option<String>,
    requires parse.requires((bytes,)),
        forall|s:&str, a:usize, b:usize, c:usize| a <= b && c <= s.spec_bytes().len()
            ==> render.requires((s, a, b, c)),
    ensures exists|parsed:Result<T, String>| #[trigger] parse.ensures((bytes,), parsed)
        && match parsed {
            Ok(value) => out == Ok::<T, String>(value),
            Err(error) => exists|s:&str| s@ == error@ && ({
                let raw = #[trigger] s.spec_bytes();
                if exists|i:int| location(raw, i) {
                    exists|a:usize, b:usize, c:usize, formatted:Option<String>|
                        #[trigger] render.ensures((s, a, b, c), formatted)
                        && a == "duplicate entry with key ".spec_bytes().len()
                        && location(raw, b as int) && c == b + " at line ".spec_bytes().len()
                        && (forall|i:int| i > b ==> !location(raw, i))
                        && out == Err::<T, String>(match formatted { Some(v) => v, None => error })
                } else { out == Err::<T, String>(error) }
            }),
        },
{
    let parsed = parse(bytes);
    assert(parse.ensures((bytes,), parsed));
    match parsed {
        Ok(value) => Ok(value),
        Err(message) => {
            let text = message.as_str();
            let raw = text.as_bytes();
            match duplicate_fields(raw) {
                None => Err(message),
                Some((start, end, suffix)) => {
                    assert(exists|i:int| location(raw@, i));
                    let formatted = render(text, start, end, suffix);
                    assert(render.ensures((text, start, end, suffix), formatted));
                    Err(formatted.unwrap_or(message))
                },
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2fb815a07a495f32a0ee46ea2d80c1fe50bb47b37a54962ed06e1fda68fb85df Supply Serde parsing, UTF-8 field slices, literal decoding and typed conversion to strict_json, duplicate_diagnostic and decode_document.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    decode_document(
        strict_json(
            bytes,
            |raw| serde_json::from_slice::<serde_yaml_ng::Value>(raw).map_err(|e| e.to_string()),
            |message, start, end, suffix| {
                duplicate_diagnostic(
                    Some((message.get(start..end)?, message.get(suffix..)?)),
                    |quoted| litrs::StringLit::parse(quoted).ok(),
                    |key, location| {
                        format!("duplicate JSON member {} at line {location}", key.value())
                    },
                )
            },
        ),
        |value| serde_json::to_value(value).map_err(|error| error.to_string()),
        |json| serde_json::from_value(json).map_err(|error| error.to_string()),
    )
}
