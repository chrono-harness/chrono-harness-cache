//! Explicit cache key preparation. A plan is not a cache hit or a build verdict.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    accepts_relative, host_relative, plan_recovery_caches, recovery_plan_prefix, restore_prefix,
    restore_prefix_matches,
};
#[cfg(not(verus_keep_ghost))]
use verified_planner::{accepts_relative, plan_recovery_caches, restore_prefix};
use vstd::hash_set::StringHashSet;
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum RegistrationError {
    Empty,
    FailedRestore,
    UnconfirmedRestore,
    SaveOnFailure,
    RefreshSources,
    VerifyContents,
    MissingCacheInputs,
}

pub open spec fn literal_byte(byte: u8) -> bool {
    byte != 0 && byte != 10 && byte != 13 && byte != 92 && byte != 42 && byte != 63 && byte != 91 && byte != 93
}

pub fn literal_path(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && forall|j:int| 0 <= j < bytes.len() ==> literal_byte(#[trigger] bytes@[j])),
{
    if bytes.len() == 0 { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> literal_byte(#[trigger] bytes@[j]),
        decreases bytes.len()-i,
    {
        if matches!(bytes[i], 0 | 10 | 13 | 92 | 42 | 63 | 91 | 93) { return false; }
        i += 1;
    }
    true
}

/// Unix Path::components retains a leading relative dot and every parent component.
/// Interior dots, repeated separators and a leading root are normalized by the host.
spec fn forbidden_component(raw: Seq<u8>, i: int) -> bool
    recommends 0 <= i < raw.len(),
{
    raw[i] == 46 && (i == 0 || raw[i-1] == 47) && (
        (i == 0 && (raw.len() == 1 || raw[1] == 47))
        || (i + 1 < raw.len() && raw[i+1] == 46 && (i + 2 == raw.len() || raw[i+2] == 47))
    )
}

fn resolve_literal<P, A, R>(value: &str, absolute: A, relative: R) -> (out: Result<P, String>)
    where A: FnOnce(&str) -> Result<P, String>, R: FnOnce(&str) -> Result<P, String>,
    requires absolute.requires((value,)), relative.requires((value,)),
    ensures ({
        let bytes = value.spec_bytes();
        if bytes.len() == 0 || (exists|i:int| 0 <= i < bytes.len() && !literal_byte(bytes[i])) {
            out matches Err(e) && e@ == "E_CACHE_PATH: expected a literal path"@
        } else if exists|i:int| 0 <= i < bytes.len() && forbidden_component(bytes, i) {
            out matches Err(e) && e@ == "E_CACHE_PATH: nonliteral path component"@
        } else if bytes[0] == 47 { absolute.ensures((value,), out) }
        else { relative.ensures((value,), out) }
    }),
{
    let raw = value.as_bytes();
    if !literal_path(raw) {
        return Err("E_CACHE_PATH: expected a literal path".to_string());
    }
    let mut i = 0usize;
    while i < raw.len()
        invariant i <= raw.len(), forall|j:int| 0 <= j < i ==> !forbidden_component(raw@, j),
            raw@ == value.spec_bytes(), raw.len() > 0,
            forall|j:int| 0 <= j < raw.len() ==> literal_byte(raw@[j]),
            absolute.requires((value,)), relative.requires((value,)),
        decreases raw.len()-i,
    {
        if raw[i] == 46 && (i == 0 || raw[i-1] == 47)
            && ((i == 0 && (raw.len() == 1 || raw[1] == 47))
                || (raw.len()-i >= 2 && raw[i+1] == 46 && (raw.len()-i == 2 || raw[i+2] == 47)))
        {
            assert(forbidden_component(raw@, i as int));
            assert(exists|j:int| 0 <= j < raw.len() && forbidden_component(raw@, j));
            return Err("E_CACHE_PATH: nonliteral path component".to_string());
        }
        i += 1;
    }
    if raw[0] == 47 { absolute(value) } else { relative(value) }
}

pub fn selected_edge(kinds: &[String], kind: Option<&str>, reached: bool) -> (follow: bool)
    ensures follow == (reached && (kind matches Some(k) && exists|i:int| 0 <= i < kinds.len() && kinds@[i]@ == k@)),
{
    reached && matches!(kind,Some(k) if for_consumer(kinds,k))
}

fn project_rows<T>(v2: bool, rows: Option<T>) -> (out: Result<T, &'static str>)
    ensures out == if !v2 { Err("E_CACHE_INPUT: registered files require FILEMAP v2") }
        else { match rows { Some(r) => Ok(r), None => Err("E_CACHE_INPUT: project edges missing") } },
{
    if !v2 { return Err("E_CACHE_INPUT: registered files require FILEMAP v2"); }
    rows.ok_or("E_CACHE_INPUT: project edges missing")
}

type ProjectEdge<'a> = (&'a str, &'a str, &'a str);

fn project_edge<'a>(kind: Option<&'a str>, from: Option<&'a str>, to: Option<&'a str>)
    -> (out: Result<ProjectEdge<'a>, &'static str>)
    ensures out == match (kind, from, to) {
        (None, _, _) => Err("E_CACHE_INPUT: edge kind"),
        (_, None, _) => Err("E_CACHE_INPUT: edge source"),
        (_, _, None) => Err("E_CACHE_INPUT: edge destination"),
        (Some(k), Some(f), Some(t)) => Ok((f, k, t)),
    },
{
    let k = kind.ok_or("E_CACHE_INPUT: edge kind")?;
    let f = from.ok_or("E_CACHE_INPUT: edge source")?;
    let t = to.ok_or("E_CACHE_INPUT: edge destination")?;
    Ok((f, k, t))
}

spec fn follows(edge: ProjectEdge, kinds: Seq<String>, nodes: Set<Seq<char>>) -> bool {
    nodes.contains(edge.2@) && exists|i:int| 0 <= i < kinds.len() && kinds[i]@ == edge.1@
}

spec fn closed(root: Seq<char>, edges: Seq<ProjectEdge>, kinds: Seq<String>,
    nodes: Set<Seq<char>>) -> bool
{
    nodes.contains(root) && forall|i:int| 0 <= i < edges.len()
        && follows(#[trigger] edges[i], kinds, nodes) ==> nodes.contains(edges[i].0@)
}

spec fn minimal(root: Seq<char>, edges: Seq<ProjectEdge>, kinds: Seq<String>,
    nodes: Set<Seq<char>>) -> bool
{
    forall|other:Set<Seq<char>>| #[trigger] closed(root, edges, kinds, other)
        ==> nodes.subset_of(other)
}

fn follow(edge: ProjectEdge, kinds: &[String], nodes: &StringHashSet) -> (yes: bool)
    requires nodes.well_formed(),
    ensures yes == follows(edge, kinds@, nodes@),
{
    selected_edge(kinds, Some(edge.1), nodes.contains(edge.2))
}

/// The start-of-pass nodes must all be expanded, even for reverse-ordered
/// declarations. Every addition is forced in any closed set containing root.
fn registered_nodes(root: &str, edges: &[ProjectEdge], kinds: &[String])
    -> (out: StringHashSet)
    ensures out.well_formed(), closed(root@, edges@, kinds@, out@),
        minimal(root@, edges@, kinds@, out@),
{
    let mut nodes = StringHashSet::new();
    nodes.insert(root.to_string());
    assert(minimal(root@, edges@, kinds@, nodes@));
    loop
        invariant nodes.well_formed(), nodes@.contains(root@),
            minimal(root@, edges@, kinds@, nodes@),
        decreases usize::MAX - nodes@.len(),
    {
        let before = nodes.len();
        let ghost start = nodes@;
        let mut i = 0usize;
        while i < edges.len()
            invariant i <= edges.len(), nodes.well_formed(),
                start.subset_of(nodes@), minimal(root@, edges@, kinds@, nodes@),
                forall|j:int| 0 <= j < i && follows(#[trigger] edges@[j], kinds@, start)
                    ==> nodes@.contains(edges@[j].0@),
            decreases edges.len() - i,
        {
            let edge = edges[i];
            if follow(edge, kinds, &nodes) {
                let ghost previous = nodes@;
                if !nodes.contains(edge.0) {
                    nodes.insert(edge.0.to_string());
                }
                assert forall|other:Set<Seq<char>>| #[trigger] closed(root@, edges@, kinds@, other)
                    implies nodes@.subset_of(other) by {
                    assert(previous.subset_of(other));
                    assert(follows(edges@[i as int], kinds@, other));
                    assert(other.contains(edge.0@));
                }
            }
            i += 1;
        }
        proof { vstd::set_lib::lemma_len_subset(start, nodes@); }
        if before == nodes.len() {
            proof { vstd::set_lib::lemma_subset_equality(start, nodes@); }
            assert(closed(root@, edges@, kinds@, nodes@));
            return nodes;
        }
    }
}

fn file_edge<'a>(kind: Option<&'a str>, to: Option<&'a str>, kinds: &[String],
    nodes: &StringHashSet) -> (out: Option<(&'a str, &'a str)>)
    requires nodes.well_formed(),
    ensures out == match (kind, to) {
        (Some(k), Some(t)) if nodes@.contains(t@)
            && (exists|i:int| 0 <= i < kinds.len() && kinds@[i]@ == k@) => Some((k,t)),
        _ => None,
    },
{
    match (kind, to) {
        (Some(k), Some(t)) if selected_edge(kinds, Some(k), nodes.contains(t)) => Some((k,t)),
        _ => None,
    }
}

/// An unselected row does not require a path. For selected rows retain
/// the first IO error before diagnosing a duplicate observation.
fn record_file<S, T, F>(files: S, selected: Option<usize>, path: Option<&str>, read: F)
    -> (out: (S, Result<(), String>))
    where F: FnOnce(S, &str) -> (S, Result<Option<T>, String>),
    requires forall|p:&str| read.requires((files,p)),
    ensures if selected.is_none() {
        out.0 == files && (out.1 matches Err(e) && e@ == "E_CACHE_INPUT: file edges missing"@)
    } else if selected == Some(0) { out == (files, Ok::<(),String>(())) }
        else { match path {
            None => out.0 == files && (out.1 matches Err(e) && e@ == "E_CACHE_INPUT: file path"@),
            Some(p) => exists|result:Result<Option<T>,String>| #[trigger] read.ensures((files,p),(out.0,result))
                && match result {
                    Err(e) => out.1 == Err::<(),String>(e),
                    Ok(None) => out.1.is_ok(),
                    Ok(Some(_)) => out.1 matches Err(e) && e@ == "E_CACHE_INPUT: duplicate selected file"@,
                },
        } },
{
    let Some(count) = selected else { return (files, Err("E_CACHE_INPUT: file edges missing".to_string())); };
    if count == 0 { return (files, Ok(())); }
    let Some(name) = path else { return (files, Err("E_CACHE_INPUT: file path".to_string())); };
    let ghost initial = files;
    let (files, result) = read(files, name);
    let ghost reply = result;
    let status = match result {
        Err(error) => Err(error),
        Ok(None) => Ok(()),
        Ok(Some(_)) => Err("E_CACHE_INPUT: duplicate selected file".to_string()),
    };
    let out = (files, status);
    assert(read.ensures((initial,name),(out.0,reply)));
    out
}

fn finish_files(status: Result<(),String>, empty: bool, node: &str) -> (out: Result<(),String>)
    ensures match status {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) if empty => out matches Err(e) && e@ == "E_CACHE_INPUT: no registered files for "@ + node@,
        Ok(()) => out.is_ok(),
    },
{
    status?;
    if empty {
        return Err("E_CACHE_INPUT: no registered files for ".to_string().concat(node));
    }
    Ok(())
}

#[derive(Clone, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename = "Input", tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum InputDeclaration<V,C,R> {
    File {
        path: String,
        presence: Presence,
    },
    JsonValue {
        path: String,
        pointer: String,
    },
    Environment {
        name: String,
        presence: Presence,
    },
    Literal {
        value: V,
    },
    Command {
        command: C,
        inherit: Vec<String>,
        result: R,
    },
    RegisteredFiles {
        registry: String,
        node: String,
        edges: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum Presence {
    Present,
    Absent,
}

#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(untagged))]
enum Reading<V> {
    Plain { observation: V },
    Projected { observation: V, source_file: V },
    Probe { observation: V, original: V },
}

spec fn plain<V>(value: Result<V,String>) -> Result<Reading<V>,String> {
    match value {
        Ok(observation) => Ok(Reading::Plain { observation }),
        Err(e) => Err(e),
    }
}

spec fn with_evidence<V>(value: Result<(V,V),String>, probe: bool) -> Result<Reading<V>,String> {
    match value {
        Ok((observation, side)) => if probe {
            Ok(Reading::Probe { observation, original: side })
        } else { Ok(Reading::Projected { observation, source_file: side }) },
        Err(e) => Err(e),
    }
}

fn plain_reading<V>(value: Result<V,String>) -> (out: Result<Reading<V>,String>)
    ensures out == plain(value),
{
    Ok(Reading::Plain { observation: value? })
}

/// The deserialized declaration selects the reader. Opaque JSON, command
/// and result types are supplied by the native host.
fn read_input<V,C,R,F,J,E,L,P,G>(input: &InputDeclaration<V,C,R>,
    file: F, json: J, env: E, literal: L, probe: P, registered: G) -> (out: Result<Reading<V>,String>)
    where F: FnOnce(&String,bool) -> Result<V,String>, J: FnOnce(&String,&String) -> Result<(V,V),String>,
        E: FnOnce(&String,bool) -> Result<V,String>, L: FnOnce(&V) -> Result<V,String>,
        P: FnOnce(&C,&Vec<String>,&R) -> Result<(V,V),String>, G: FnOnce(&String,&String,&Vec<String>) -> Result<V,String>,
    requires
        forall|s:&String, b:bool| file.requires((s,b)) && env.requires((s,b)),
        forall|s:&String,t:&String| json.requires((s,t)), forall|v:&V| literal.requires((v,)),
        forall|c:&C,i:&Vec<String>,r:&R| probe.requires((c,i,r)),
        forall|s:&String,n:&String,k:&Vec<String>| registered.requires((s,n,k)),
    ensures match input {
        InputDeclaration::File { path, presence } => {
            let present = *presence == Presence::Present;
            exists|r:Result<V,String>| #[trigger] file.ensures((path, present), r)
                && out == plain(r)
        },
        InputDeclaration::JsonValue { path, pointer } =>
            exists|r:Result<(V,V),String>| #[trigger] json.ensures((path,pointer),r)
                && out == with_evidence(r,false),
        InputDeclaration::Environment { name, presence } => {
            let present = *presence == Presence::Present;
            exists|r:Result<V,String>| #[trigger] env.ensures((name, present), r)
                && out == plain(r)
        },
        InputDeclaration::Literal { value } =>
            exists|r:Result<V,String>| #[trigger] literal.ensures((value,),r) && out == plain(r),
        InputDeclaration::Command { command, inherit, result } =>
            exists|r:Result<(V,V),String>| #[trigger] probe.ensures((command,inherit,result),r)
                && out == with_evidence(r,true),
        InputDeclaration::RegisteredFiles { registry,node,edges } =>
            exists|r:Result<V,String>| #[trigger] registered.ensures((registry,node,edges),r)
                && out == plain(r),
    },
{
    match input {
        InputDeclaration::File { path, presence } =>
            plain_reading(file(path, matches!(presence, Presence::Present))),
        InputDeclaration::JsonValue { path, pointer } => {
            let read = json(path,pointer);
            assert(json.ensures((path,pointer),read));
            let (observation,source_file) = read?;
            Ok(Reading::Projected { observation, source_file })
        },
        InputDeclaration::Environment { name, presence } =>
            plain_reading(env(name, matches!(presence, Presence::Present))),
        InputDeclaration::Literal { value } => plain_reading(literal(value)),
        InputDeclaration::Command { command,inherit,result } => {
            let read = probe(command,inherit,result);
            assert(probe.ensures((command,inherit,result),read));
            let (observation,original) = read?;
            Ok(Reading::Probe { observation, original })
        },
        InputDeclaration::RegisteredFiles { registry,node,edges } =>
            plain_reading(registered(registry,node,edges)),
    }
}

/// JSON null is a selected value. Only absence of the pointer is an error.
fn selected_json<T,F: FnOnce(&str) -> Option<T>>(path: &str, pointer: &str, select: F)
    -> (out: Result<T,String>)
    requires select.requires((pointer,)),
    ensures exists|v:Option<T>| #[trigger] select.ensures((pointer,),v) && match v {
        Some(value) => out == Ok::<T,String>(value),
        None => out matches Err(e) && e@ == "E_CACHE_INPUT: missing JSON value "@ + path@ + "#"@ + pointer@,
    },
{
    let v = select(pointer);
    assert(select.ensures((pointer,), v));
    match v {
        Some(value) => Ok(value),
        None => Err("E_CACHE_INPUT: missing JSON value ".to_string().concat(path).concat("#").concat(pointer)),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "presence", rename_all = "lowercase"))]
enum ObservedBytes {
    Absent,
    Present { sha256: String, length: u64 },
}

/// A missing optional input is recorded without asking for a digest.
/// A failed identity check must still stop planning.
fn observed_bytes<T,F: FnOnce(T) -> Result<(String,u64),String>>(
    checked: Result<Option<T>,String>, identity: F,
) -> (out: Result<ObservedBytes,String>)
    requires forall|v:T| identity.requires((v,)),
    ensures match checked {
        Err(e) => out == Err::<ObservedBytes,String>(e),
        Ok(None) => out == Ok::<ObservedBytes,String>(ObservedBytes::Absent),
        Ok(Some(v)) => exists|r:Result<(String,u64),String>| #[trigger] identity.ensures((v,),r)
            && match r {
                Err(e) => out == Err::<ObservedBytes,String>(e),
                Ok((sha256,length)) => out == Ok::<ObservedBytes,String>(ObservedBytes::Present {sha256,length}),
            },
    },
{
    let Some(v) = checked? else { return Ok(ObservedBytes::Absent); };
    let result = identity(v);
    assert(identity.ensures((v,),result));
    let (sha256,length) = result?;
    Ok(ObservedBytes::Present {sha256,length})
}

/// Whole-file and command provenance stay in the receipt. Neither belongs
/// to the key, including on replay of previously observed inputs.
fn key_observation<T,F: Fn(T,&'static str) -> T>(value: T, omit: F) -> (out: T)
    requires forall|v:T,k:&'static str| omit.requires((v,k)),
    ensures exists|projected:T| #[trigger] omit.ensures((value,"original"),projected)
        && omit.ensures((projected,"source_file"),out),
{
    let projected = omit(value, "original");
    assert(omit.ensures((value,"original"),projected));
    omit(projected, "source_file")
}

pub open spec fn known_option(key: Seq<char>, seal: bool) -> bool {
    (key == "--host-root"@ || key == "--config"@
        || key == "--github-output"@ || (if seal {
            key == "--plan"@ || key == "--cache"@ || key == "--steps-env"@
            || key == "--work"@ || key == "--bootstrap"@ || key == "--save-caches"@
            || key == "--save-after-bootstrap"@
        } else { key == "--consumer"@ || key == "--plan-output"@ }))
}

pub fn option_allowed(key: &str, seal: bool, count: usize, duplicate: bool) -> (ok: bool)
    ensures ok == (count == 2 && !duplicate && known_option(key@, seal)),
{
    count == 2 && !duplicate && (key == "--host-root" || key == "--config" || key == "--github-output"
        || (if seal {
            key == "--plan" || key == "--cache" || key == "--steps-env" || key == "--work"
            || key == "--bootstrap" || key == "--save-caches" || key == "--save-after-bootstrap"
        } else { key == "--consumer" || key == "--plan-output" }))
}

spec fn option_key(args: Seq<String>, i: int) -> Seq<char> { args[2*i]@ }

spec fn valid_pairs(args: Seq<String>, seal: bool, n: int) -> bool {
    0 <= 2*n <= args.len()
    && (forall|i:int| 0 <= i < n ==> known_option(option_key(args, i), seal))
    && (forall|i:int, j:int| 0 <= i < j < n ==> option_key(args, i) != option_key(args, j))
}

/// Keep the original strings. There are at most ten admitted names per command.
struct Options<'a> { args: &'a [String] }

impl<'a> Options<'a> {
    fn get(&self, key: &str) -> (out: Option<&'a str>)
        ensures match out {
            None => forall|i:int| 0 <= i < self.args.len()/2 ==> option_key(self.args@, i) != key@,
            Some(value) => exists|i:int| 0 <= i < self.args.len()/2
                && option_key(self.args@, i) == key@ && self.args@[2*i+1]@ == value@,
        },
    {
        let mut i = 0usize;
        while i < self.args.len()/2
            invariant i <= self.args.len()/2, forall|j:int| 0 <= j < i ==> option_key(self.args@, j) != key@,
            decreases self.args.len()/2 - i,
        {
            if self.args[2*i].as_str() == key {
                assert(option_key(self.args@, i as int) == key@);
                return Some(self.args[2*i+1].as_str());
            }
            i += 1;
        }
        None
    }
}

fn parse_options(args: &[String], seal: bool) -> (out: Option<Options<'_>>)
    ensures out.is_some() == (args.len()%2 == 0 && valid_pairs(args@, seal, (args.len()/2) as int)),
        out matches Some(options) ==> options.args == args,
{
    if args.len()%2 != 0 { return None; }
    let n = args.len()/2;
    let mut i = 0usize;
    while i < n
        invariant i <= n, 2*n == args.len(), n == args.len()/2, valid_pairs(args@, seal, i as int),
        decreases n - i,
    {
        let key = args[2*i].as_str();
        let prefix = Options { args: args.split_at(2*i).0 };
        let previous = prefix.get(key);
        assert(option_key(args@, i as int) == key@);
        if !option_allowed(key, seal, 2, previous.is_some()) {
            proof {
                if previous.is_some() {
                    let j = choose|j:int| 0 <= j < prefix.args.len()/2
                        && option_key(prefix.args@, j) == key@ && prefix.args@[2*j+1]@ == previous.unwrap()@;
                    assert(option_key(args@, j) == option_key(args@, i as int));
                }
                assert(!valid_pairs(args@, seal, n as int));
            }
            return None;
        }
        assert forall|j:int| 0 <= j < i implies option_key(args@, j) != key@ by {
            assert(option_key(prefix.args@, j) != key@);
        }
        i += 1;
    }
    Some(Options { args })
}

spec fn supplied(args: Seq<String>, key: Seq<char>, value: &str) -> bool {
    exists|i:int| 0 <= i < args.len()/2 && option_key(args, i) == key && args[2*i+1]@ == value@
}

fn plan_inputs<'a>(options: &Options<'a>) -> (out: Option<(&'a str, &'a str, &'a str)>)
    ensures match out {
        Some((root, config, consumer)) => supplied(options.args@, "--host-root"@, root)
            && supplied(options.args@, "--config"@, config)
            && supplied(options.args@, "--consumer"@, consumer),
        None => !(exists|r:&str, c:&str, name:&str| supplied(options.args@, "--host-root"@, r)
            && supplied(options.args@, "--config"@, c)
            && supplied(options.args@, "--consumer"@, name)),
    },
{
    match (options.get("--host-root"), options.get("--config"), options.get("--consumer")) {
        (Some(root), Some(config), Some(consumer)) => Some((root, config, consumer)),
        _ => None,
    }
}

/// Missing contracts are rejected before checking unused or empty declarations.
fn missing_contract<'a>(consumers: &[(&'a String, Option<usize>)]) -> (out: Option<&'a String>)
    ensures match out {
        None => forall|i:int| 0 <= i < consumers.len() ==> consumers@[i].1.is_some(),
        Some(id) => exists|i:int| 0 <= i < consumers.len() && consumers@[i] == (id, None::<usize>)
            && forall|j:int| 0 <= j < i ==> consumers@[j].1.is_some(),
    },
{
    let mut i = 0usize;
    while i < consumers.len()
        invariant i <= consumers.len(), forall|j:int| 0 <= j < i ==> consumers@[j].1.is_some(),
        decreases consumers.len() - i,
    {
        let (id, count) = consumers[i];
        if let Some(ConsumerContractError::Missing) = check_consumer_contract(true, count) {
            return Some(id);
        }
        i += 1;
    }
    None
}

/// Each list has its own namespace. A producer may belong to both.
fn known_selection<F: Fn(&String) -> bool>(ids: &[String], known: &F) -> (ok: bool)
    requires forall|id:&String| known.requires((id,)),
    ensures if ok {
        (forall|i:int| 0 <= i < ids.len() ==> known.ensures((&ids@[i],), true))
        && (forall|i:int,j:int| 0 <= i < j < ids.len() ==> ids@[i]@ != ids@[j]@)
    } else {
        (exists|i:int| 0 <= i < ids.len() && known.ensures((&ids@[i],), false))
        || (exists|i:int,j:int| 0 <= i < j < ids.len() && ids@[i]@ == ids@[j]@)
    },
{
    first_bad_reference(ids, known).is_none()
}

enum ReferenceFault<'a> {
    Invalid(&'a String),
    Duplicate(&'a String),
}

#[verifier::prophetic]
spec fn accepted_references(ids: Seq<String>, known: &impl Fn(&String) -> bool, n: int) -> bool {
    0 <= n <= ids.len()
    && (forall|i:int| 0 <= i < n ==> known.ensures((&ids[i],), true))
    && (forall|i:int,j:int| 0 <= i < j < n ==> ids[i]@ != ids[j]@)
}

/// Stop at the first malformed or repeated reference in declaration order.
fn first_bad_reference<'a, F: Fn(&String) -> bool>(ids: &'a [String], known: &F)
    -> (out: Option<ReferenceFault<'a>>)
    requires forall|id:&String| known.requires((id,)),
    ensures match out {
        None => accepted_references(ids@, known, ids.len() as int),
        Some(error) => exists|i:int| 0 <= i < ids.len() && accepted_references(ids@, known, i)
            && match error {
                ReferenceFault::Invalid(id) => id == &ids@[i] && known.ensures((id,), false),
                ReferenceFault::Duplicate(id) => id == &ids@[i] && known.ensures((id,), true)
                    && exists|j:int| 0 <= j < i && ids@[j]@ == id@,
            },
    },
{
    let mut seen = StringHashSet::new();
    let mut i = 0usize;
    while i < ids.len()
        invariant i <= ids.len(), seen.well_formed(), forall|id:&String| known.requires((id,)),
            forall|k:int| 0 <= k < i ==> known.ensures((&ids@[k],), true),
            forall|j:int,k:int| 0 <= j < k < i ==> ids@[j]@ != ids@[k]@,
            forall|s:Seq<char>| #[trigger] seen@.contains(s)
                <==> (exists|k:int| 0 <= k < i && ids@[k]@ == s),
        decreases ids.len()-i,
    {
        let id = &ids[i];
        let registered = known(id);
        assert(known.ensures((&ids@[i as int],), registered));
        let ghost previous = seen@;
        assert(accepted_references(ids@, known, i as int));
        if !registered { return Some(ReferenceFault::Invalid(id)); }
        if !seen.insert(id.as_str().to_string()) {
            assert(previous.contains(id@));
            return Some(ReferenceFault::Duplicate(id));
        }
        assert forall|j:int| 0 <= j < i implies ids@[j]@ != id@ by {
            if ids@[j]@ == id@ { assert(previous.contains(id@)); }
        }
        assert forall|s:Seq<char>| #[trigger] seen@.contains(s)
            <==> (exists|k:int| 0 <= k < i+1 && ids@[k]@ == s) by {
            if s == id@ { assert(ids@[i as int]@ == s); }
            else if previous.contains(s) {
                let k = choose|k:int| 0 <= k < i && ids@[k]@ == s;
                assert(0 <= k < i+1 && ids@[k]@ == s);
            } else if exists|k:int| 0 <= k < i+1 && ids@[k]@ == s {
                let k = choose|k:int| 0 <= k < i+1 && ids@[k]@ == s;
                assert(k < i);
                assert(previous.contains(s));
            }
        }
        i += 1;
    }
    None
}

pub fn for_consumer(consumers: &[String], name: &str) -> (selected: bool)
    ensures selected == (exists|i:int| 0 <= i < consumers.len() && consumers@[i]@ == name@),
{
    let mut i = 0usize;
    while i < consumers.len()
        invariant i <= consumers.len(), forall|j:int| 0 <= j < i ==> consumers@[j]@ != name@,
        decreases consumers.len()-i,
    {
        if consumers[i].as_str() == name { return true; }
        i += 1;
    }
    false
}

pub fn compatible_keys(prefix: String, compatible: bool) -> (keys: Vec<String>)
    ensures keys@ == if compatible { seq![prefix] } else { Seq::empty() },
{
    let mut keys = Vec::new();
    if compatible { keys.push(prefix); }
    keys
}

pub open spec fn registration_error(current: bool, has_caches: bool, primary: bool,
    failed: bool, unconfirmed: bool) -> Option<RegistrationError>
{
    if !current || !has_caches { Some(RegistrationError::Empty) }
    else if failed && !primary { Some(RegistrationError::FailedRestore) }
    else if unconfirmed && !failed { Some(RegistrationError::UnconfirmedRestore) }
    else { None }
}

pub fn check_registration(current: bool, has_caches: bool, primary: bool,
    failed: bool, unconfirmed: bool) -> (error: Option<RegistrationError>)
    ensures error == registration_error(current, has_caches, primary, failed, unconfirmed),
{
    if !current || !has_caches { Some(RegistrationError::Empty) }
    else if failed && !primary { Some(RegistrationError::FailedRestore) }
    else if unconfirmed && !failed { Some(RegistrationError::UnconfirmedRestore) }
    else { None }
}

pub open spec fn cache_recovery_error(save: bool, verify: bool, refresh: bool,
    failed: bool, unconfirmed: bool) -> Option<RegistrationError>
{
    if save && !verify { Some(RegistrationError::SaveOnFailure) }
    else if refresh && !failed { Some(RegistrationError::RefreshSources) }
    else if verify && !unconfirmed { Some(RegistrationError::VerifyContents) }
    else { None }
}

pub fn check_cache_recovery(save: bool, verify: bool, refresh: bool,
    failed: bool, unconfirmed: bool) -> (error: Option<RegistrationError>)
    ensures error == cache_recovery_error(save, verify, refresh, failed, unconfirmed),
{
    if save && !verify { Some(RegistrationError::SaveOnFailure) }
    else if refresh && !failed { Some(RegistrationError::RefreshSources) }
    else if verify && !unconfirmed { Some(RegistrationError::VerifyContents) }
    else { None }
}

pub fn check_cache_inputs(consumers: bool, artifacts: bool, compatibility: bool,
    source: bool) -> (error: Option<RegistrationError>)
    ensures error.is_none() == (consumers && artifacts && compatibility && source),
        error.is_some() ==> error == Some(RegistrationError::MissingCacheInputs),
{
    if consumers && artifacts && compatibility && source { None }
    else { Some(RegistrationError::MissingCacheInputs) }
}

pub open spec fn registered_name_byte(byte: u8) -> bool {
    (48 <= byte <= 57) || (65 <= byte <= 90) || (97 <= byte <= 122)
        || byte == 45 || byte == 95 || byte == 46 || byte == 58
}

pub fn registered_name(raw: &[u8]) -> (valid: bool)
    ensures valid == valid_registered_name(raw@),
{
    if raw.len() == 0 || raw.len() > 128 { return false; }
    let mut index = 0;
    while index < raw.len()
        invariant index <= raw@.len(),
            forall|i: int| 0 <= i < index ==> registered_name_byte(raw@[i]),
        decreases raw.len() - index,
    {
        let byte = raw[index];
        if !((48 <= byte && byte <= 57) || (65 <= byte && byte <= 90)
            || (97 <= byte && byte <= 122) || byte == 45 || byte == 95 || byte == 46 || byte == 58)
        {
            assert(!registered_name_byte(raw@[index as int]));
            return false;
        }
        index += 1;
    }
    true
}

/// Hash exactly the selected index bytes after Git succeeds with at least one entry.
pub fn index_digest<D, H: FnOnce(Vec<u8>) -> D>(
    success: bool, listing: Vec<u8>, hash: H,
) -> (out: Option<D>)
    requires hash.requires((listing,)),
    ensures
        out.is_some() == (success && listing@.len() > 0),
        match out {
            Some(value) => hash.ensures((listing,), value),
            None => true,
        },
{
    if success && !listing.is_empty() {
        Some(hash(listing))
    } else {
        None
    }
}

/// Preserve an existing cache namespace when the input is identified by its raw digest.
pub fn raw_file_key(prefix: &str, digest: &str) -> (key: Option<String>)
    ensures
        key.is_some() == valid_registered_name(prefix.spec_bytes()),
        match key {
            Some(value) => value@ == prefix@ + "-"@ + digest@,
            None => true,
        },
{
    if !registered_name(prefix.as_bytes()) {
        return None;
    }
    let mut key = prefix.to_string();
    key.append("-");
    key.append(digest);
    Some(key)
}

#[derive(Debug, PartialEq, Eq)]
pub enum ConsumerContractError {
    Missing,
    UnusedOrEmpty,
}

pub fn check_consumer_contract(referenced: bool, source_count: Option<usize>)
    -> (error: Option<ConsumerContractError>)
    ensures error == match source_count {
        None if referenced => Some(ConsumerContractError::Missing),
        Some(count) if !referenced || count == 0 => Some(ConsumerContractError::UnusedOrEmpty),
        _ => None,
    },
{
    match source_count {
        None if referenced => Some(ConsumerContractError::Missing),
        Some(count) if !referenced || count == 0 => Some(ConsumerContractError::UnusedOrEmpty),
        _ => None,
    }
}

pub fn valid_operation_source(host_path: bool, has_pointer: bool, first: bool) -> (valid: bool)
    ensures valid == (host_path && has_pointer && first),
{
    host_path && has_pointer && first
}

fn registered_file_fields(registry: &str, node: &str, edges: &[String]) -> (admit: bool)
    ensures admit == (restore_prefix_matches(registry, Some(".chrono-harness/"))
        && node.spec_bytes().len() > 0 && edges.len() > 0),
{
    restore_prefix(registry, Some(".chrono-harness/"))
        && node.as_bytes().len() > 0 && edges.len() > 0
}

struct DeclaredSource<'a> {
    registry: &'a str,
    pointer: &'a str,
    first: bool,
}

struct DeclaredContract<'a> {
    consumer: &'a str,
    referenced: bool,
    sources: Vec<DeclaredSource<'a>>,
}

enum ContractFault<'a> {
    Name(&'a str),
    UnusedOrEmpty(&'a str),
    Path(&'a str),
    Source(&'a str),
}

spec fn valid_source(row: DeclaredSource) -> bool {
    host_relative(row.registry.spec_bytes())
        && restore_prefix_matches(row.registry, Some(".chrono-harness/"))
        && restore_prefix_matches(row.pointer, Some("/")) && row.first
}

spec fn valid_contract(row: DeclaredContract) -> bool {
    valid_registered_name(row.consumer.spec_bytes()) && row.referenced && row.sources.len() > 0
        && forall|j:int| 0 <= j < row.sources.len() ==> valid_source(row.sources@[j])
}

spec fn contract_fault(row: DeclaredContract, error: ContractFault) -> bool {
    if !valid_registered_name(row.consumer.spec_bytes()) {
        error == ContractFault::Name(row.consumer)
    } else if !row.referenced || row.sources.len() == 0 {
        error == ContractFault::UnusedOrEmpty(row.consumer)
    } else {
        exists|j:int| 0 <= j < row.sources.len() && !valid_source(row.sources@[j])
            && (forall|k:int| 0 <= k < j ==> valid_source(row.sources@[k]))
            && if !host_relative(row.sources@[j].registry.spec_bytes()) {
                error == ContractFault::Path(row.sources@[j].registry)
            } else {
                error == ContractFault::Source(row.consumer)
            }
    }
}

fn check_contract<'a>(row: &DeclaredContract<'a>) -> (out: Result<(), ContractFault<'a>>)
    ensures match out {
        Ok(()) => valid_contract(*row),
        Err(error) => contract_fault(*row, error),
    },
{
    if !registered_name(row.consumer.as_bytes()) {
        return Err(ContractFault::Name(row.consumer));
    }
    if let Some(ConsumerContractError::UnusedOrEmpty) =
        check_consumer_contract(row.referenced, Some(row.sources.len()))
    {
        return Err(ContractFault::UnusedOrEmpty(row.consumer));
    }
    let mut j = 0usize;
    while j < row.sources.len()
        invariant j <= row.sources.len(), valid_registered_name(row.consumer.spec_bytes()),
            row.referenced, row.sources.len() > 0,
            forall|k:int| 0 <= k < j ==> valid_source(row.sources@[k]),
        decreases row.sources.len() - j,
    {
        let source = &row.sources[j];
        if !accepts_relative(source.registry.as_bytes()) {
            assert(!valid_source(*source));
            return Err(ContractFault::Path(source.registry));
        }
        if !valid_operation_source(restore_prefix(source.registry, Some(".chrono-harness/")),
            restore_prefix(source.pointer, Some("/")), source.first)
        {
            assert(!valid_source(*source));
            return Err(ContractFault::Source(row.consumer));
        }
        assert(valid_source(*source));
        j += 1;
    }
    Ok(())
}

/// All declarations matter, including ones that do not select this invocation.
fn check_contracts<'a>(rows: &[DeclaredContract<'a>]) -> (out: Result<(), ContractFault<'a>>)
    ensures match out {
        Ok(()) => forall|i:int| 0 <= i < rows.len() ==> valid_contract(rows@[i]),
        Err(error) => exists|i:int| 0 <= i < rows.len() && contract_fault(rows@[i], error)
            && forall|k:int| 0 <= k < i ==> valid_contract(rows@[k]),
    },
{
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), forall|k:int| 0 <= k < i ==> valid_contract(rows@[k]),
        decreases rows.len() - i,
    {
        check_contract(&rows[i])?;
        i += 1;
    }
    Ok(())
}

#[verifier::prophetic]
spec fn checked_rows<T, F: Fn((), usize, &T) -> ((), Result<(), String>)>(
    rows: Seq<T>, check: &F, result: Result<(), String>) -> bool
{
    exists|states: Seq<()>| #[trigger] recovery_plan_prefix(rows, states, (), check)
        && match result {
            Ok(()) => states.len() == rows.len() + 1,
            Err(e) => states.len() <= rows.len() && check.ensures(
                ((), (states.len()-1) as usize, &rows[states.len()-1]), ((), Err::<(), String>(e))),
        }
}

/// An input error outranks any artifact error. Inspect cache subscriptions last.
fn validate_declarations<I, A, C, F, G, H>(
    inputs: &[I], artifacts: &[A], caches: &[C], input: &F, artifact: &G, cache: &H,
) -> (out: Result<(), String>)
    where F: Fn((), usize, &I) -> ((), Result<(), String>),
        G: Fn((), usize, &A) -> ((), Result<(), String>),
        H: Fn((), usize, &C) -> ((), Result<(), String>),
    requires forall|i:usize, row:&I| input.requires(((), i, row)),
        forall|i:usize, row:&A| artifact.requires(((), i, row)),
        forall|i:usize, row:&C| cache.requires(((), i, row)),
    ensures (out.is_err() && checked_rows(inputs@, input, out))
        || (checked_rows(inputs@, input, Ok(())) && (
            (out.is_err() && checked_rows(artifacts@, artifact, out))
            || (checked_rows(artifacts@, artifact, Ok(())) && checked_rows(caches@, cache, out)))),
{
    plan_recovery_caches((), inputs, input).1?;
    plan_recovery_caches((), artifacts, artifact).1?;
    plan_recovery_caches((), caches, cache).1
}

pub fn operation_values<'a, T>(scalar: Option<&'a T>, array: Option<&'a [T]>)
    -> (selected: Option<OperationValues<'a, T>>)
    ensures match scalar {
        Some(v) => selected == Some(OperationValues::Scalar(v)),
        None => match array {
            Some(values) => selected == Some(OperationValues::Array(values)),
            None => selected.is_none(),
        },
    },
{
    match scalar {
        Some(v) => Some(OperationValues::Scalar(v)),
        None => match array { Some(values) => Some(OperationValues::Array(values)), None => None },
    }
}

enum SourceError {
    Missing,
    WrongType,
}

fn source_values<'a, T>(fields: Option<(Option<&'a T>, Option<&'a [T]>)>)
    -> (out: Result<OperationValues<'a, T>, SourceError>)
    ensures out == match fields {
        None => Err(SourceError::Missing),
        Some((Some(value), _)) => Ok(OperationValues::Scalar(value)),
        Some((None, Some(rows))) => Ok(OperationValues::Array(rows)),
        Some((None, None)) => Err(SourceError::WrongType),
    },
{
    let (scalar, array) = fields.ok_or(SourceError::Missing)?;
    operation_values(scalar, array).ok_or(SourceError::WrongType)
}

#[derive(Debug, PartialEq, Eq)]
pub enum OperationError<'a> {
    Empty,
    NotText,
    InvalidName(&'a str),
    Duplicate(&'a str),
}

pub open spec fn valid_registered_name(raw: Seq<u8>) -> bool {
    0 < raw.len() <= 128
        && forall|i: int| 0 <= i < raw.len() ==> registered_name_byte(raw[i])
}

pub open spec fn operation_name_valid(name: &str) -> bool {
    valid_registered_name(name.spec_bytes())
}

pub open spec fn operation_rows(input: Seq<Option<&str>>, selected: Seq<&str>) -> bool {
    input.len() == selected.len()
        && (forall|i: int| 0 <= i < input.len() ==> input[i] == Some(selected[i])
            && operation_name_valid(selected[i]))
        && (forall|i: int, j: int| 0 <= i < j < selected.len() ==> selected[i]@ != selected[j]@)
}

pub open spec fn operation_prefix(input: Seq<Option<&str>>, selected: Seq<&str>,
    seen: Set<Seq<char>>) -> bool
{
    operation_rows(input,selected)
        && (forall|text: Seq<char>| #[trigger] seen.contains(text) <==>
            exists|i: int| 0 <= i < selected.len() && selected[i]@ == text)
}

pub open spec fn operation_projection<'a>(values: Seq<Option<&'a str>>,
    out: Result<Vec<&'a str>, OperationError<'a>>) -> bool
{
    if values.len() == 0 {
        out == Err::<Vec<&str>, OperationError>(OperationError::Empty)
    } else if values[0].is_none() {
        out == Err::<Vec<&str>, OperationError>(OperationError::NotText)
    } else {
        match out {
            Ok(selected) => operation_rows(values, selected@),
            Err(error) => exists|i: int, prefix: Seq<&str>, seen: Set<Seq<char>>|
                0 <= i < values.len() && operation_prefix(values.take(i), prefix, seen)
                && match values[i] {
                    None => error == OperationError::NotText,
                    Some(name) => if !operation_name_valid(name) { error == OperationError::InvalidName(name) }
                        else { seen.contains(name@) && error == OperationError::Duplicate(name) },
                },
        }
    }
}

/// Compare names within one source. The same operation occurring in different
/// sources remains valid and is deduplicated by the consumer's union.
pub fn admit_operation_ids<'a>(values: &[Option<&'a str>])
    -> (out: Result<Vec<&'a str>, OperationError<'a>>)
    ensures operation_projection(values@,out),
{
    if values.len() == 0 { return Err(OperationError::Empty); }
    if values[0].is_none() { return Err(OperationError::NotText); }
    let mut selected: Vec<&str> = Vec::new();
    let mut seen = StringHashSet::new();
    let mut index = 0;
    proof {
        assert(operation_prefix(values@.take(0), selected@, seen@));
    }
    while index < values.len()
        invariant 0 < values@.len(), index <= values@.len(), seen.well_formed(),
            values@[0].is_some(),
            operation_prefix(values@.take(index as int), selected@, seen@),
        decreases values.len() - index,
    {
        let ghost prefix = selected@;
        let ghost previous = seen@;
        let name = match values[index] {
            Some(name) => name,
            None => {
                assert(operation_prefix(values@.take(index as int), prefix, previous));
                return Err(OperationError::NotText);
            },
        };
        if !registered_name(name.as_bytes()) {
            assert(!operation_name_valid(name));
            return Err(OperationError::InvalidName(name));
        }
        assert(operation_name_valid(name));
        if !seen.insert(name.to_string()) {
            assert(previous.contains(name@));
            return Err(OperationError::Duplicate(name));
        }
        assert(!previous.contains(name@));
        selected.push(name);
        proof {
            assert(values@.take(index + 1) =~= values@.take(index as int).push(Some(name)));
            assert forall|i: int| 0 <= i < prefix.len() implies prefix[i]@ != name@ by {
                if prefix[i]@ == name@ { assert(previous.contains(name@)); }
            }
            assert forall|text: Seq<char>| #[trigger] seen@.contains(text) <==>
                (exists|i: int| 0 <= i < selected@.len() && selected@[i]@ == text) by {
                if seen@.contains(text) {
                    if text == name@ {
                        assert(selected@[index as int]@ == text);
                    } else {
                        assert(previous.contains(text));
                        let i = choose|i: int| 0 <= i < prefix.len() && prefix[i]@ == text;
                        assert(selected@[i]@ == text);
                    }
                } else if exists|i: int| 0 <= i < selected@.len() && selected@[i]@ == text {
                    let i = choose|i: int| 0 <= i < selected@.len() && selected@[i]@ == text;
                    if i < index {
                        assert(prefix[i]@ == text);
                        assert(previous.contains(text));
                    } else {
                        assert(text == name@);
                    }
                }
            }
            assert(operation_prefix(values@.take(index + 1),selected@,seen@));
        }
        index += 1;
    }
    assert(values@.take(index as int) =~= values@);
    assert(operation_prefix(values@,selected@,seen@));
    Ok(selected)
}

fn registration_diagnostic(error: RegistrationError, id: &str) -> (out: String)
    ensures out@ == match error {
        RegistrationError::Empty =>
            "E_CACHE_CONFIG: expected nonempty chrono-cache/v2 registration"@,
        RegistrationError::FailedRestore =>
            "E_CACHE_RECOVERY: failed-restore recovery requires primary-checkout protection"@,
        RegistrationError::UnconfirmedRestore =>
            "E_CACHE_RECOVERY: unconfirmed-restore recovery requires adopted failed-restore recovery"@,
        RegistrationError::SaveOnFailure =>
            "E_CACHE_CONTENT: save_on_failure requires content verification"@,
        RegistrationError::RefreshSources =>
            "E_CACHE_FRESHNESS: source refresh requires primary-checkout restore recovery"@,
        RegistrationError::VerifyContents =>
            "E_CACHE_CONTENT: content verification requires primary-checkout restore recovery"@,
        RegistrationError::MissingCacheInputs =>
            "E_CACHE_CONFIG: cache "@ + id@ + " requires consumers, artifacts and both input classes"@,
    },
{
    match error {
        RegistrationError::Empty =>
            "E_CACHE_CONFIG: expected nonempty chrono-cache/v2 registration".to_string(),
        RegistrationError::FailedRestore =>
            "E_CACHE_RECOVERY: failed-restore recovery requires primary-checkout protection".to_string(),
        RegistrationError::UnconfirmedRestore =>
            "E_CACHE_RECOVERY: unconfirmed-restore recovery requires adopted failed-restore recovery".to_string(),
        RegistrationError::SaveOnFailure =>
            "E_CACHE_CONTENT: save_on_failure requires content verification".to_string(),
        RegistrationError::RefreshSources =>
            "E_CACHE_FRESHNESS: source refresh requires primary-checkout restore recovery".to_string(),
        RegistrationError::VerifyContents =>
            "E_CACHE_CONTENT: content verification requires primary-checkout restore recovery".to_string(),
        RegistrationError::MissingCacheInputs =>
            "E_CACHE_CONFIG: cache ".to_string().concat(id).concat(" requires consumers, artifacts and both input classes"),
    }
}

fn operation_diagnostic<'a, Q: FnOnce(&'a str) -> String>(error: OperationError<'a>, quote: Q)
    -> (out: String)
    requires forall|name:&'a str| quote.requires((name,)),
    ensures match error {
        OperationError::NotText => out@ == "E_CACHE_CONSUMER: operation ID must be a string"@,
        OperationError::Empty => out@ == "E_CACHE_CONSUMER: operation source is empty"@,
        OperationError::InvalidName(name) => exists|quoted:String| #[trigger] quote.ensures((name,), quoted)
            && out@ == "E_CACHE_CONSUMER: E_CACHE_CONFIG: invalid registered name "@ + quoted@,
        OperationError::Duplicate(name) => out@ == "E_CACHE_CONSUMER: duplicate operation "@ + name@,
    },
{
    match error {
        OperationError::NotText => "E_CACHE_CONSUMER: operation ID must be a string".to_string(),
        OperationError::Empty => "E_CACHE_CONSUMER: operation source is empty".to_string(),
        OperationError::InvalidName(name) => {
            let quoted = quote(name);
            assert(quote.ensures((name,), quoted));
            "E_CACHE_CONSUMER: E_CACHE_CONFIG: invalid registered name ".to_string().concat(quoted.as_str())
        },
        OperationError::Duplicate(name) => "E_CACHE_CONSUMER: duplicate operation ".to_string().concat(name),
    }
}

pub enum OperationValues<'a, T> {
    Scalar(&'a T),
    Array(&'a [T]),
}

enum OwnerFault<'a> {
    Unknown(&'a String),
    Mismatch(&'a String),
}

#[verifier::prophetic]
spec fn owner_matches<'b, F: Fn(&String) -> Option<&'b str>>(id: &String, owner: &str,
    lookup: &F) -> bool
{
    exists|actual:&str| #[trigger] lookup.ensures((id,), Some(actual)) && actual@ == owner@
}

#[verifier::prophetic]
spec fn owns_prefix<'b, F: Fn(&String) -> Option<&'b str>>(ids: Seq<String>, owner: &str,
    lookup: &F, n: int) -> bool
{
    0 <= n <= ids.len() && forall|j:int| 0 <= j < n ==>
        #[trigger] owner_matches(&ids[j], owner, lookup)
}

/// A missing registration and an owner mismatch have distinct diagnostics.
fn artifact_owners<'a, 'b, F>(ids: &'a [String], owner: &str, lookup: &F)
    -> (out: Result<(), OwnerFault<'a>>)
    where F: Fn(&String) -> Option<&'b str>,
    requires forall|id:&String| lookup.requires((id,)),
    ensures match out {
        Ok(()) => owns_prefix(ids@, owner, lookup, ids.len() as int),
        Err(error) => exists|i:int| 0 <= i < ids.len() && owns_prefix(ids@, owner, lookup, i)
            && match error {
                OwnerFault::Unknown(id) => id == &ids@[i] && lookup.ensures((id,), None),
                OwnerFault::Mismatch(id) => id == &ids@[i] && exists|actual:&str|
                    #[trigger] lookup.ensures((id,), Some(actual)) && actual@ != owner@,
            },
    },
{
    let mut i = 0usize;
    while i < ids.len()
        invariant i <= ids.len(), forall|id:&String| lookup.requires((id,)),
            owns_prefix(ids@, owner, lookup, i as int),
        decreases ids.len() - i,
    {
        let id = &ids[i];
        let found = lookup(id);
        assert(lookup.ensures((&ids@[i as int],), found));
        match found {
            None => return Err(OwnerFault::Unknown(id)),
            Some(actual) => {
                if actual != owner { return Err(OwnerFault::Mismatch(id)); }
            },
        }
        assert(owner_matches(&ids@[i as int], owner, lookup));
        assert(owns_prefix(ids@, owner, lookup, i + 1));
        i += 1;
    }
    Ok(())
}

/// The producer check and the sorted JSON receipt consume the same union.
struct OperationUnion {
    members: StringHashSet,
    names: Vec<String>,
}

spec fn complete_union(all: &OperationUnion) -> bool {
    all.members.well_formed()
    && (forall|s:Seq<char>| #[trigger] all.members@.contains(s) <==>
        exists|j:int| 0 <= j < all.names.len() && all.names@[j]@ == s)
    && forall|j:int,k:int| 0 <= j < k < all.names.len() ==> all.names@[j]@ != all.names@[k]@
}

fn empty_operations() -> (all: OperationUnion)
    ensures complete_union(&all), all.members@ == Set::<Seq<char>>::empty(),
{
    OperationUnion { members: StringHashSet::new(), names: Vec::new() }
}

fn add_operations(all: &mut OperationUnion, ids: &[&str])
    requires complete_union(old(all)),
    ensures complete_union(final(all)),
        forall|s:Seq<char>| #[trigger] final(all).members@.contains(s) <==> old(all).members@.contains(s)
            || exists|i:int| 0 <= i < ids.len() && s == ids@[i]@,
{
    let mut i = 0usize;
    while i < ids.len()
        invariant complete_union(all), i <= ids.len(),
            forall|s:Seq<char>| #[trigger] all.members@.contains(s) <==> old(all).members@.contains(s)
                || exists|k:int| 0 <= k < i && s == ids@[k]@,
        decreases ids.len()-i,
    {
        let ghost prior = all.members@;
        let ghost names = all.names@;
        let id = ids[i];
        if all.members.insert(id.to_string()) {
            all.names.push(id.to_string());
            assert forall|j:int| 0 <= j < names.len() implies names[j]@ != id@ by {
                if names[j]@ == id@ { assert(prior.contains(id@)); }
            }
            assert forall|s:Seq<char>| #[trigger] all.members@.contains(s) <==>
                exists|j:int| 0 <= j < all.names.len() && all.names@[j]@ == s by {
                if s == id@ {
                    assert(all.names@[names.len() as int]@ == s);
                } else if prior.contains(s) {
                    let j = choose|j:int| 0 <= j < names.len() && names[j]@ == s;
                    assert(all.names@[j]@ == s);
                } else if exists|j:int| 0 <= j < all.names.len() && all.names@[j]@ == s {
                    let j = choose|j:int| 0 <= j < all.names.len() && all.names@[j]@ == s;
                    assert(j < names.len());
                    assert(prior.contains(s));
                }
            }
        } else {
            assert(all.members@ =~= prior);
        }
        assert(complete_union(all));
        assert forall|s:Seq<char>| #[trigger] all.members@.contains(s) <==>
            old(all).members@.contains(s) || exists|k:int| 0 <= k <= i && s == ids@[k]@ by {
            if s == id@ {
                assert(exists|k:int| 0 <= k <= i && s == ids@[k]@);
            } else if exists|k:int| 0 <= k <= i && s == ids@[k]@ {
                let k = choose|k:int| 0 <= k <= i && s == ids@[k]@;
                assert(k < i);
                assert(prior.contains(s));
            }
        }
        i += 1;
    }
}

/// A failed source contributes nothing, including its valid prefix.
fn merge_source<'a>(all: &mut OperationUnion, values: &[Option<&'a str>])
    -> (out: Result<Vec<&'a str>, OperationError<'a>>)
    requires complete_union(old(all)),
    ensures operation_projection(values@, out), complete_union(final(all)),
        match out {
            Err(_) => *final(all) == *old(all),
            Ok(ids) => forall|s:Seq<char>| #[trigger] final(all).members@.contains(s)
                <==> old(all).members@.contains(s)
                    || exists|i:int| 0 <= i < ids.len() && s == ids@[i]@,
        },
{
    let ids = admit_operation_ids(values)?;
    add_operations(all, &ids);
    Ok(ids)
}

struct Subscription<'a> {
    cache: &'a str,
    consumers: &'a [String],
    producer: &'a str,
}

spec fn subscribed(row: Subscription, consumer: &str) -> bool {
    exists|i:int| 0 <= i < row.consumers.len() && row.consumers@[i]@ == consumer@
}

/// Check the complete selected set against the union from all operation sources.
fn missing_producer<'a>(rows: &[Subscription<'a>], consumer: &str, active: &OperationUnion)
    -> (out: Option<(&'a str, &'a str)>)
    requires complete_union(active),
    ensures match out {
        None => forall|i:int| 0 <= i < rows.len() && subscribed(rows@[i], consumer)
            ==> active.members@.contains(rows@[i].producer@),
        Some((cache, producer)) => exists|i:int| 0 <= i < rows.len()
            && subscribed(rows@[i], consumer)
            && cache == rows@[i].cache && producer == rows@[i].producer
            && !active.members@.contains(producer@)
            && forall|j:int| 0 <= j < i && subscribed(rows@[j], consumer)
                ==> active.members@.contains(rows@[j].producer@),
    },
{
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), complete_union(active),
            forall|j:int| 0 <= j < i && subscribed(rows@[j], consumer)
                ==> active.members@.contains(rows@[j].producer@),
        decreases rows.len()-i,
    {
        let row = &rows[i];
        let selected = for_consumer(row.consumers, consumer);
        assert(selected == subscribed(rows@[i as int], consumer));
        if !includes_producer(selected, active.members.contains(row.producer)) {
            return Some((row.cache, row.producer));
        }
        i += 1;
    }
    None
}

/// A failed source outranks a missing producer. Only release the receipt
/// names after every subscription for this consumer has been accounted for.
fn finish_sources(status: Result<(), String>, rows: &[Subscription], consumer: &str, all: OperationUnion)
    -> (out: Result<Vec<String>, String>)
    requires complete_union(&all),
    ensures match status {
        Err(e) => out == Err::<Vec<String>, String>(e),
        Ok(()) => match out {
            Ok(names) => names == all.names && forall|i:int| 0 <= i < rows.len()
                && subscribed(rows@[i], consumer) ==> all.members@.contains(rows@[i].producer@),
            Err(e) => exists|i:int| 0 <= i < rows.len() && subscribed(rows@[i], consumer)
                && !all.members@.contains(rows@[i].producer@)
                && e@ == "E_CACHE_CONSUMER: "@ + consumer@ + " does not register producer "@
                    + rows@[i].producer@ + " for cache "@ + rows@[i].cache@
                && forall|j:int| 0 <= j < i && subscribed(rows@[j], consumer)
                    ==> all.members@.contains(rows@[j].producer@),
        },
    },
{
    status?;
    if let Some((cache, producer)) = missing_producer(rows, consumer, &all) {
        return Err("E_CACHE_CONSUMER: ".to_string().concat(consumer)
            .concat(" does not register producer ").concat(producer).concat(" for cache ").concat(cache));
    }
    Ok(all.names)
}

pub fn includes_producer(selected: bool, registered: bool) -> (admit: bool)
    ensures admit == (!selected || registered),
{
    !selected || registered
}

pub fn unique_known_input(registered: bool, first: bool) -> (admit: bool)
    ensures admit == (registered && first),
{
    registered && first
}

pub fn admit_artifact_binding(row: Option<(bool, bool, bool)>) -> (admit: bool)
    ensures admit == match row {
        Some((owner, untracked, execution_evidence)) => owner && untracked && !execution_evidence,
        None => false,
    },
{
    match row {
        Some((owner, untracked, execution_evidence)) => owner && untracked && !execution_evidence,
        None => false,
    }
}

pub fn conflicting_paths(first_inside_second: bool, second_inside_first: bool) -> (overlap: bool)
    ensures overlap == (first_inside_second || second_inside_first),
{
    first_inside_second || second_inside_first
}

pub fn use_primary_checkout(physical_git: bool, shared: bool) -> (primary: bool)
    ensures primary == (physical_git && !shared),
{
    physical_git && !shared
}

/// Only an existing name permits a readback. A failed write or read keeps its original error.
pub fn retain_original_bytes<F, E, W, R, T>(
    opened: Result<F, (u32, E)>, already_exists: u32, write: W, identical: R, render: T,
) -> (out: Result<(), String>)
    where W: FnOnce(F) -> Result<(), String>, R: FnOnce() -> Result<bool, String>,
        T: FnOnce(E) -> String,
    requires
        forall|f: F| write.requires((f,)),
        identical.requires(()),
        forall|e: E| render.requires((e,)),
    ensures retained_bytes_result(opened, already_exists, write, identical, render,
        "E_CACHE_ORIGINAL: retained original differs", out),
{
    retain_bytes(opened, already_exists, write, identical, render,
        "E_CACHE_ORIGINAL: retained original differs")
}

#[verifier::prophetic]
pub open spec fn retained_bytes_result<F, E, W, R, T>(
    opened: Result<F, (u32, E)>, already_exists: u32, write: W, identical: R, render: T,
    conflict: &str, out: Result<(), String>,
) -> bool
    where W: FnOnce(F) -> Result<(), String>, R: FnOnce() -> Result<bool, String>,
        T: FnOnce(E) -> String,
{
    match opened {
        Ok(file) => write.ensures((file,), out),
        Err((kind, error)) => if kind == already_exists {
            exists|same: Result<bool, String>| #[trigger] identical.ensures((), same)
                && match same {
                    Ok(true) => out == Ok::<(), String>(()),
                    Ok(false) => match out {
                        Err(e) => e@ == conflict@,
                        _ => false,
                    },
                    Err(e) => out == Err::<(), String>(e),
                }
        } else { match out { Err(e) => render.ensures((error,), e), _ => false } },
    }
}

fn retain_bytes<F, E, W, R, T>(
    opened: Result<F, (u32, E)>, already_exists: u32, write: W, identical: R, render: T, conflict: &str,
) -> (out: Result<(), String>)
    where W: FnOnce(F) -> Result<(), String>, R: FnOnce() -> Result<bool, String>,
        T: FnOnce(E) -> String,
    requires
        forall|f: F| write.requires((f,)),
        identical.requires(()),
        forall|e: E| render.requires((e,)),
    ensures retained_bytes_result(opened, already_exists, write, identical, render, conflict, out),
{
    match opened {
        Ok(file) => write(file),
        Err((kind, _)) if kind == already_exists => {
            let same = identical();
            assert(identical.ensures((), same));
            match same {
                Ok(true) => Ok(()),
                Ok(false) => Err(conflict.to_string()),
                Err(error) => Err(error),
            }
        }
        Err((_, error)) => Err(render(error)),
    }
}

fn same_plan(expected: &[u8], observed: &[u8]) -> (same: bool)
    ensures same == (expected@ =~= observed@),
{
    if expected.len() != observed.len() { return false; }
    let mut i = 0usize;
    while i < expected.len()
        invariant expected.len() == observed.len(), i <= expected.len(),
            forall|j:int| 0 <= j < i ==> expected@[j] == observed@[j],
        decreases expected.len()-i,
    {
        if expected[i] != observed[i] { return false; }
        i += 1;
    }
    true
}

/// Only a plan without command originals needs a local create-or-compare.
fn publish_unbound<F, E, O, W, R, T>(enrolled: Result<bool, String>, open: O, already_exists: u32,
    write: W, identical: R, render: T) -> (out: Result<(), String>)
    where O: FnOnce() -> Result<F, (u32, E)>, W: FnOnce(F) -> Result<(), String>,
        R: FnOnce() -> Result<bool, String>, T: FnOnce(E) -> String,
    requires open.requires(()), forall|f:F| write.requires((f,)), identical.requires(()),
        forall|e:E| render.requires((e,)),
    ensures match enrolled {
        Err(error) => out == Err::<(), String>(error),
        Ok(true) => out == Ok::<(), String>(()),
        Ok(false) => exists|opened:Result<F, (u32, E)>| #[trigger] open.ensures((), opened)
            && retained_bytes_result(opened, already_exists, write, identical, render,
                "E_CACHE_OUTPUT: retained plan differs", out),
    },
{
    if enrolled? { return Ok(()); }
    let opened = open();
    assert(open.ensures((), opened));
    retain_bytes(opened, already_exists, write, identical, render, "E_CACHE_OUTPUT: retained plan differs")
}

#[verifier::prophetic]
spec fn github_delivery<R, W>(path: Option<&str>, render: R, append: W, out: Result<(), String>) -> bool
    where R: FnOnce() -> Result<String, String>, W: FnOnce(&str, String) -> Result<(), String>,
{
    match path {
        None => out == Ok::<(), String>(()),
        Some(name) => exists|text:Result<String, String>| #[trigger] render.ensures((), text)
            && match text {
                Err(error) => out == Err::<(), String>(error),
                Ok(body) => append.ensures((name, body), out),
            },
    }
}

/// Publish the retained plan first. Do not open the output until the whole body is ready.
fn deliver_plan<P, R, W>(path: Option<&str>, github: Option<&str>, publish: P, render: R, append: W)
    -> (out: Result<(), String>)
    where P: FnOnce(&str) -> Result<(), String>, R: FnOnce() -> Result<String, String>,
        W: FnOnce(&str, String) -> Result<(), String>,
    requires forall|name:&str| publish.requires((name,)), render.requires(()),
        forall|name:&str, text:String| append.requires((name, text)),
    ensures match path {
        None => github_delivery(github, render, append, out),
        Some(name) => exists|result:Result<(), String>| #[trigger] publish.ensures((name,), result)
            && match result {
                Err(error) => out == Err::<(), String>(error),
                Ok(()) => github_delivery(github, render, append, out),
            },
    },
{
    if let Some(name) = path {
        let result = publish(name);
        assert(publish.ensures((name,), result));
        result?;
    }
    if let Some(name) = github {
        let body = render();
        assert(render.ensures((), body));
        append(name, body?)
    } else {
        Ok(())
    }
}

fn output_header(recovery: bool, verified: bool, method: &str) -> (out: String)
    ensures ({
        let base = if recovery { "cache_recovery=discard-failed-host-restores\n"@ } else { Seq::empty() };
        out@ == if verified { base + "cache_content_verification="@ + method@ + "\n"@ } else { base }
    }),
{
    let mut text = String::new();
    if recovery { text.append("cache_recovery=discard-failed-host-restores\n"); }
    if verified {
        text.append("cache_content_verification=");
        text.append(method);
        text.append("\n");
    }
    text
}

fn cache_flags(mut text: String, prefix: &str, method: Option<&str>, save: bool) -> (out: String)
    ensures ({
        let base = match method {
            Some(m) => text@ + prefix@ + "_verification="@ + m@ + "\n"@, None => text@,
        };
        out@ == if save { base + prefix@ + "_save_on_failure=true\n"@ } else { base }
    }),
{
    if let Some(m) = method {
        text.append(prefix);
        text.append("_verification=");
        text.append(m);
        text.append("\n");
    }
    if save {
        text.append(prefix);
        text.append("_save_on_failure=true\n");
    }
    text
}

fn output_fields<'a>(key: &'a str, paths: &'a str, restore: &'a str)
    -> (out: [(&'static str, &'a str); 3])
    ensures out[0] == ("key", key), out[1] == ("paths", paths), out[2] == ("restore", restore),
{
    [("key", key), ("paths", paths), ("restore", restore)]
}

fn append_field(mut text: String, prefix: &str, suffix: &str, value: &str, delimiter: &str,
    collision: bool) -> (out: (String, Result<(), String>))
    ensures if collision {
        out.0 == text && (out.1 matches Err(error) && error@ == "E_CACHE_OUTPUT: delimiter collision"@)
    } else {
        out.1.is_ok() && out.0@ == text@ + prefix@ + "_"@ + suffix@ + "<<"@ + delimiter@
            + "\n"@ + value@ + "\n"@ + delimiter@ + "\n"@
    },
{
    if collision { return (text, Err("E_CACHE_OUTPUT: delimiter collision".to_string())); }
    text.append(prefix);
    text.append("_");
    text.append(suffix);
    text.append("<<");
    text.append(delimiter);
    text.append("\n");
    text.append(value);
    text.append("\n");
    text.append(delimiter);
    text.append("\n");
    (text, Ok(()))
}

/// An absent declaration accepts only a missing object. Other read errors
/// (including non-Unicode values) remain errors even for absent inputs.
pub fn input_presence<T, E, F: FnOnce() -> E>(present: bool, observed: Result<T, (bool, E)>,
    unexpected: F) -> (out: Result<Option<T>, E>)
    requires unexpected.requires(()),
    ensures match observed {
        Err((missing, e)) => if missing && !present { out == Ok::<Option<T>, E>(None) }
            else { out == Err::<Option<T>, E>(e) },
        Ok(value) => if present { out == Ok::<Option<T>, E>(Some(value)) }
            else { out matches Err(error) && unexpected.ensures((), error) },
    },
{
    match observed {
        Err((missing, _)) if missing && !present => Ok(None),
        Err((_, e)) => Err(e),
        Ok(value) if present => Ok(Some(value)),
        Ok(_) => Err(unexpected()),
    }
}

pub fn inherited_value<T, E>(observed: Result<T, (bool, E)>) -> (out: Result<Option<T>, E>)
    ensures out == match observed {
        Ok(value) => Ok(Some(value)), Err((true, _)) => Ok(None), Err((false, e)) => Err(e),
    },
{
    match observed {
        Ok(value) => Ok(Some(value)), Err((true, _)) => Ok(None), Err((false, e)) => Err(e),
    }
}

pub fn observe_command<C, T, F: FnOnce(C) -> Result<T, String>>(attempt: Option<C>, run: F)
    -> (out: Result<T, String>)
    requires forall|c: C| run.requires((c,)),
    ensures match attempt {
        None => out matches Err(e) && e@ == "E_CACHE_ATTEMPT: missing probe owner"@,
        Some(owner) => run.ensures((owner,), out),
    },
{
    match attempt {
        None => Err("E_CACHE_ATTEMPT: missing probe owner".to_owned()),
        Some(owner) => run(owner),
    }
}

/// Skip a previously observed ID. Missing optional values leave the state
/// unchanged. A lookup error stops this list with its exact preceding state.
#[verifier::prophetic]
pub open spec fn input_step<S, V, K, R, A>(before: S, id: &String, known: &K, read: &R, add: &A,
    out: (S, Result<(), String>)) -> bool
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
{
    (known.ensures((&before, id), true) && out == (before, Ok::<(), String>(())))
    || (known.ensures((&before, id), false)
        && exists|value: Result<Option<V>, String>| #[trigger] read.ensures((id,), value)
            && match value {
                Err(e) => out == (before, Err::<(), String>(e)),
                Ok(None) => out == (before, Ok::<(), String>(())),
                Ok(Some(v)) => out.1 == Ok::<(), String>(()) && add.ensures((before, id, v), out.0),
            })
}

fn input_row<S, V, K, R, A>(state: S, id: &String, known: &K, read: &R, add: &A)
    -> (out: (S, Result<(), String>))
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
    requires known.requires((&state, id)), read.requires((id,)),
        forall|v: V| add.requires((state, id, v)),
    ensures input_step(state, id, known, read, add, out),
{
    if known(&state, id) { return (state, Ok(())); }
    let value = read(id);
    assert(read.ensures((id,), value));
    match value {
        Err(error) => (state, Err(error)),
        Ok(None) => (state, Ok(())),
        Ok(Some(v)) => (add(state, id, v), Ok(())),
    }
}

#[verifier::prophetic]
pub open spec fn input_prefix<S, V, K, R, A>(initial: S, ids: Seq<String>, states: Seq<S>,
    known: &K, read: &R, add: &A) -> bool
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
{
    0 < states.len() <= ids.len() + 1 && states[0] == initial &&
        forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] input_step(states[i], &ids[i], known, read, add, (states[i+1], Ok::<(), String>(())))
}

#[verifier::prophetic]
pub open spec fn input_result<S, V, K, R, A>(initial: S, ids: &[String], known: &K, read: &R,
    add: &A, out: (S, Result<(), String>)) -> bool
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
{
    exists|states: Seq<S>| #[trigger] input_prefix(initial, ids@, states, known, read, add)
        && match out.1 {
            Ok(()) => states.len() == ids.len() + 1 && out.0 == states.last(),
            Err(_) => states.len() <= ids.len() &&
                input_step(states.last(), &ids@[states.len()-1], known, read, add, out),
        }
}

/// Source inputs run only after the compatibility group succeeds. Both
/// inherit the observations of earlier caches and preserve the first error.
pub fn collect_plan_inputs<S, V, K, R, A>(initial: S, compatibility: &[String], source: &[String],
    known: &K, read: &R, add: &A) -> (out: (S, Result<(), String>))
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
    requires forall|s: &S, id: &String| known.requires((s, id)),
        forall|id: &String| read.requires((id,)),
        forall|s: S, id: &String, v: V| add.requires((s, id, v)),
    ensures exists|first: (S, Result<(), String>)|
        #[trigger] input_result(initial, compatibility, known, read, add, first)
        && if first.1.is_err() { out == first }
           else { input_result(first.0, source, known, read, add, out) },
{
    let first = collect_inputs(initial, compatibility, known, read, add);
    assert(input_result(initial, compatibility, known, read, add, first));
    if first.1.is_err() { return first; }
    collect_inputs(first.0, source, known, read, add)
}

/// The same ordered traversal consumes inherited variables and plan inputs.
/// Only the latter may reuse a value from a previous cache.
pub fn collect_inputs<S, V, K, R, A>(initial: S, ids: &[String], known: &K, read: &R, add: &A)
    -> (out: (S, Result<(), String>))
    where K: Fn(&S, &String) -> bool, R: Fn(&String) -> Result<Option<V>, String>,
          A: Fn(S, &String, V) -> S,
    requires forall|s: &S, id: &String| known.requires((s, id)),
        forall|id: &String| read.requires((id,)),
        forall|s: S, id: &String, v: V| add.requires((s, id, v)),
    ensures input_result(initial, ids, known, read, add, out),
{
    let mut state = initial;
    let ghost mut states = seq![initial];
    let mut i = 0usize;
    while i < ids.len()
        invariant i <= ids.len(), states.len() == i + 1, states.last() == state,
            input_prefix(initial, ids@, states, known, read, add),
            forall|s: &S, id: &String| known.requires((s, id)),
            forall|id: &String| read.requires((id,)),
            forall|s: S, id: &String, v: V| add.requires((s, id, v)),
        decreases ids.len() - i,
    {
        let (next, result) = input_row(state, &ids[i], known, read, add);
        if let Err(error) = result {
            assert(input_step(state, &ids@[i as int], known, read, add, (next, Err::<(), String>(error))));
            assert(input_prefix(initial, ids@, states, known, read, add));
            return (next, Err(error));
        }
        proof {
            let previous = states;
            states = states.push(next);
            assert forall|j: int| 0 <= j < states.len()-1 implies
                #[trigger] input_step(states[j], &ids@[j], known, read, add, (states[j+1], Ok::<(), String>(()))) by {
                if j < i {
                    assert(input_step(previous[j], &ids@[j], known, read, add, (previous[j+1], Ok::<(), String>(()))));
                }
            }
        }
        state = next;
        i += 1;
    }
    (state, Ok(()))
}

/// A plan with saved inputs never starts a new observation to replace a missing or changed one.
pub fn select_plan_input<P, V, C, A, O>(
    prior: Option<Option<P>>, matches: C, adopt: A, observe: O,
) -> (out: Result<V, String>)
    where C: FnOnce(&P) -> Result<bool, String>, A: FnOnce(P) -> V,
        O: FnOnce() -> Result<V, String>,
    requires prior.is_none() ==> observe.requires(()),
        forall|p: P| matches.requires((&p,)) && adopt.requires((p,)),
    ensures match prior {
        None => observe.ensures((), out),
        Some(None) => match out { Err(e) => e@ == "E_CACHE_RECOVERY: missing original input"@, _ => false },
        Some(Some(value)) => exists|check: Result<bool, String>|
            #[trigger] matches.ensures((&value,), check) && match check {
                Err(e) => out == Err::<V, String>(e),
                Ok(false) => match out { Err(e) => e@ == "E_CACHE_RECOVERY: original input declaration differs"@, _ => false },
                Ok(true) => match out { Ok(v) => adopt.ensures((value,), v), _ => false },
            },
    },
{
    match prior {
        None => observe(),
        Some(None) => Err("E_CACHE_RECOVERY: missing original input".to_string()),
        Some(Some(value)) => {
            let check = matches(&value);
            assert(matches.ensures((&value,), check));
            match check {
                Err(error) => Err(error),
                Ok(false) => Err("E_CACHE_RECOVERY: original input declaration differs".to_string()),
                Ok(true) => Ok(adopt(value)),
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
mod archive;
#[cfg(not(verus_keep_ghost))]
mod attempt;
#[cfg(not(verus_keep_ghost))]
pub mod cli;
#[cfg(not(verus_keep_ghost))]
mod content;
#[cfg(not(verus_keep_ghost))]
mod document;
#[cfg(not(verus_keep_ghost))]
mod files;
#[cfg(not(verus_keep_ghost))]
mod freshness;
#[cfg(not(verus_keep_ghost))]
mod probe;
#[cfg(not(verus_keep_ghost))]
mod record_stage;
#[cfg(not(verus_keep_ghost))]
mod recovery;
#[cfg(not(verus_keep_ghost))]
mod retention;
#[cfg(not(verus_keep_ghost))]
pub mod verified_planner;
#[cfg(not(verus_keep_ghost))]
mod zip_records;
#[cfg(not(verus_keep_ghost))]
use document::decode;
#[cfg(not(verus_keep_ghost))]
use files::{digest, file_identity, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2d9d9a492826484c617559d01bef5ae73188e5b7d03bdd5f5b3e8bce44f1b416 Read the running executable path and its native file identity.
pub(crate) fn current_executable_identity() -> Result<Value, String> {
    let executable =
        fs::canonicalize(std::env::current_exe().map_err(|e| format!("E_CACHE_EXECUTABLE: {e}"))?)
            .map_err(|e| format!("E_CACHE_EXECUTABLE: {e}"))?;
    let (sha256, bytes) = file_identity(&executable)?;
    Ok(json!({
        "executable": executable,
        "sha256": sha256,
        "bytes": bytes,
        "version": env!("CARGO_PKG_VERSION"),
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ec7cf3530363dc318e1e58d760ed1afe739a834fab231e369f2cce3173f8aa7 Provide the retained file descriptor, readback and byte writes to retain_original_bytes.
pub(crate) fn retain_original(
    root: &Path,
    directory: &str,
    stem: &str,
    raw: &[u8],
) -> Result<retention::Original, String> {
    let digest = sha256(raw);
    let path = format!("{directory}{stem}-{digest}.json");
    let target = files::prepare_publication(root, &path)?;
    let opened = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&target)
        .map_err(|error| (error.kind() as u32, error));
    retain_original_bytes(
        opened,
        std::io::ErrorKind::AlreadyExists as u32,
        |mut file| file.write_all(raw).map_err(|error| error.to_string()),
        || {
            fs::read(target)
                .map(|bytes| bytes == raw)
                .map_err(|error| error.to_string())
        },
        |error| format!("E_CACHE_ORIGINAL: {error}"),
    )?;
    Ok(retention::Original {
        path,
        sha256: digest,
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub namespace: String,
    pub artifact_registry: String,
    pub inputs: BTreeMap<String, Input>,
    pub artifacts: BTreeMap<String, Artifact>,
    pub caches: BTreeMap<String, Cache>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub consumer_operations: BTreeMap<String, Vec<OperationSource>>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub require_primary_checkout: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub recover_failed_restores: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub recover_unconfirmed_restores: bool,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OperationSource {
    pub registry: String,
    pub pointer: String,
}

#[cfg(not(verus_keep_ghost))]
pub type Input = InputDeclaration<Value, retention::CommandSpec, probe::ResultKind>;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Artifact {
    pub owner: String,
    pub path: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Cache {
    pub owner: String,
    pub producer: String,
    pub consumers: Vec<String>,
    pub artifacts: Vec<String>,
    pub compatibility_inputs: Vec<String>,
    pub source_inputs: Vec<String>,
    pub restore: Restore,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub verify_contents: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub save_on_failure: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub refresh_sources: bool,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Restore {
    Exact,
    Compatible,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6832318d10d3ca721ad82e288d33b76b12f96ee03a1092d992d4234a18efcbc0 Render the failing registered_name input in the host diagnostic.
fn name(value: &str) -> Result<(), String> {
    if !registered_name(value.as_bytes()) {
        return Err(format!("E_CACHE_CONFIG: invalid registered name {value:?}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 001c0e8d45c9e9297dd0eda4cc2106372cd70231aa0a8e3685f33b080e86f011 Render the original invalid or repeated reference returned by first_bad_reference and registered_name.
fn unique(values: &[String]) -> Result<(), String> {
    match first_bad_reference(values, &|value| registered_name(value.as_bytes())) {
        None => Ok(()),
        Some(ReferenceFault::Invalid(value)) => {
            Err(format!("E_CACHE_CONFIG: invalid registered name {value:?}"))
        }
        Some(ReferenceFault::Duplicate(value)) => {
            Err(format!("E_CACHE_CONFIG: duplicate reference {value}"))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d7f128fc8df13b42574307f71bbf989556433c330a642246416216fed95627aa Supply native root stripping and no_symlink_parents to resolve_literal.
fn path(root: &Path, value: &str) -> Result<PathBuf, String> {
    resolve_literal(
        value,
        |absolute| {
            let relative = Path::new(absolute)
                .strip_prefix("/")
                .map_err(|e| e.to_string())?;
            no_symlink_parents(
                Path::new("/"),
                relative.to_str().ok_or("E_CACHE_PATH: non-UTF8 path")?,
            )
        },
        |relative| no_symlink_parents(root, relative),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e1f479a223ea0c91f9834bbacb3677e936cf35fbe800dd9c549fb305c98a5dc8 Project the registration maps, source pair insertions, input kinds and ownership facts for check_contracts, validate_declarations, command_allowed, first_bad_reference and artifact_owners.
pub fn validate(c: &Config) -> Result<(), String> {
    if let Some(error) = check_registration(
        verified_planner::current_registration(&c.schema),
        !c.caches.is_empty(),
        c.require_primary_checkout,
        c.recover_failed_restores,
        c.recover_unconfirmed_restores,
    ) {
        return Err(registration_diagnostic(error, ""));
    }
    let consumers: BTreeSet<_> = c.caches.values().flat_map(|c| &c.consumers).collect();
    let counts: Vec<_> = consumers
        .iter()
        .map(|&name| (name, c.consumer_operations.get(name).map(Vec::len)))
        .collect();
    if let Some(consumer) = missing_contract(&counts) {
        return Err(format!(
            "E_CACHE_CONSUMER: missing operation contract for {consumer}"
        ));
    }
    let contracts: Vec<_> = c
        .consumer_operations
        .iter()
        .map(|(consumer, sources)| {
            let mut seen = BTreeSet::new();
            DeclaredContract {
                consumer,
                referenced: consumers.contains(consumer),
                sources: sources
                    .iter()
                    .map(|source| DeclaredSource {
                        registry: &source.registry,
                        pointer: &source.pointer,
                        first: seen.insert((&source.registry, &source.pointer)),
                    })
                    .collect(),
            }
        })
        .collect();
    check_contracts(&contracts).map_err(|error| match error {
        ContractFault::Name(id) => format!("E_CACHE_CONFIG: invalid registered name {id:?}"),
        ContractFault::UnusedOrEmpty(id) => {
            format!("E_CACHE_CONSUMER: unused or empty operation contract for {id}")
        }
        ContractFault::Path(path) => format!("invalid relative path: {path:?}"),
        ContractFault::Source(id) => format!("E_CACHE_CONSUMER: invalid operation source for {id}"),
    })?;
    name(&c.namespace)?;
    if !verified_planner::restore_prefix(&c.artifact_registry, Some(".chrono-harness/")) {
        return Err("E_CACHE_CONFIG: artifact registry must belong to host .chrono-harness".into());
    }
    files::relative_path(&c.artifact_registry)?;
    let validate_input = |(id, input): &(&String, &Input)| -> Result<(), String> {
        name(id)?;
        match input {
            Input::JsonValue { pointer, .. } => {
                if !verified_planner::json_pointer(pointer.as_bytes()) {
                    return Err("E_CACHE_CONFIG: json-value requires an RFC 6901 pointer".into());
                }
            }
            Input::RegisteredFiles {
                registry,
                node,
                edges,
            } => {
                files::relative_path(registry)?;
                if !registered_file_fields(registry, node, edges) {
                    return Err("E_CACHE_CONFIG: registered file inputs need a host registry, node and edge kinds".into());
                }
                unique(edges)?;
            }
            Input::Command {
                command, inherit, ..
            } => {
                command.validate()?;
                if !known_selection(inherit, &|name| {
                    retention::command_field(name.as_bytes(), true)
                        && !command.env.contains_key(name)
                }) {
                    return Err("E_CACHE_CONFIG: invalid or ambiguous probe environment".into());
                }
            }
            Input::Environment { name, .. } => {
                if !retention::command_field(name.as_bytes(), true) {
                    return Err("E_CACHE_CONFIG: invalid environment name".into());
                }
            }
            Input::File { .. } | Input::Literal { .. } => {}
        }
        Ok(())
    };
    let validate_artifact = |(id, artifact): &(&String, &Artifact)| -> Result<(), String> {
        name(id)?;
        name(&artifact.owner)?;
        files::relative_path(&artifact.path)
            .map_err(|e| format!("E_CACHE_PATH: artifact {id} must be relative to the host: {e}"))
    };
    let validate_cache = |&(id, cache): &(&String, &Cache)| -> Result<(), String> {
        if let Some(error) = check_cache_recovery(
            cache.save_on_failure,
            cache.verify_contents,
            cache.refresh_sources,
            c.recover_failed_restores,
            c.recover_unconfirmed_restores,
        ) {
            return Err(registration_diagnostic(error, id));
        }
        name(id)?;
        name(&cache.owner)?;
        name(&cache.producer)?;
        if let Some(error) = check_cache_inputs(
            !cache.consumers.is_empty(),
            !cache.artifacts.is_empty(),
            !cache.compatibility_inputs.is_empty(),
            !cache.source_inputs.is_empty(),
        ) {
            return Err(registration_diagnostic(error, id));
        }
        unique(&cache.consumers)?;
        unique(&cache.artifacts)?;
        unique(&cache.compatibility_inputs)?;
        unique(&cache.source_inputs)?;
        let inputs: Vec<_> = cache
            .compatibility_inputs
            .iter()
            .chain(&cache.source_inputs)
            .collect();
        verified_planner::plan_recovery_caches(BTreeSet::new(), &inputs, &|mut seen, _, &input| {
            let admitted = unique_known_input(c.inputs.contains_key(input), seen.insert(input));
            let result = if admitted {
                Ok(())
            } else {
                Err(format!(
                    "E_CACHE_CONFIG: missing or repeated input {input} in {id}"
                ))
            };
            (seen, result)
        })
        .1?;
        artifact_owners(&cache.artifacts, &cache.owner, &|artifact| {
            c.artifacts.get(artifact).map(|a| a.owner.as_str())
        })
        .map_err(|error| match error {
            OwnerFault::Unknown(artifact) => format!("E_CACHE_CONFIG: unknown artifact {artifact}"),
            OwnerFault::Mismatch(artifact) => {
                format!("E_CACHE_CONFIG: artifact {artifact} owner differs from cache {id}")
            }
        })
    };
    validate_declarations(
        &c.inputs.iter().collect::<Vec<_>>(),
        &c.artifacts.iter().collect::<Vec<_>>(),
        &c.caches.iter().collect::<Vec<_>>(),
        &|(), _, row| ((), validate_input(row)),
        &|(), _, row| ((), validate_artifact(row)),
        &|(), _, row| ((), validate_cache(row)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 23dda2b24ea20ff2a261ca1f407c1fdbc65b210ff8b738b8380f24a555b01018 Read each JSON registry through its map entry and supply pointer projections to source_values, merge_source and finish_sources. Sort and encode the receipts.
fn consumer_operations(root: &Path, c: &Config, consumer: &str) -> Result<Value, String> {
    let declared = &c.consumer_operations[consumer];
    let read_source = |registries: &mut BTreeMap<String, Result<(String, Value), String>>,
                       operations: &mut OperationUnion,
                       sources: &mut Vec<Value>,
                       source: &OperationSource|
     -> Result<(), String> {
        // One observation per registry, even when several pointers refer to it.
        let (digest, registry) = registries
            .entry(source.registry.clone())
            .or_insert_with(|| {
                let raw = fs::read(no_symlink_parents(root, &source.registry)?)
                    .map_err(|e| format!("E_CACHE_CONSUMER: {}: {e}", source.registry))?;
                let value: Value = decode(&raw)?;
                Ok((sha256(&raw), value))
            })
            .as_ref()
            .map_err(Clone::clone)?;
        let fields = registry.pointer(&source.pointer).map(|value| {
            (
                value.is_string().then_some(value),
                value.as_array().map(Vec::as_slice),
            )
        });
        let selected = source_values(fields).map_err(|error| match error {
            SourceError::Missing => format!(
                "E_CACHE_CONSUMER: missing {}#{} for {consumer}",
                source.registry, source.pointer
            ),
            SourceError::WrongType => format!(
                "E_CACHE_CONSUMER: expected operation IDs at {}#{}",
                source.registry, source.pointer
            ),
        })?;
        let values = match selected {
            OperationValues::Scalar(operation) => std::slice::from_ref(operation),
            OperationValues::Array(operations) => operations,
        };
        let observed: Vec<_> = values.iter().map(Value::as_str).collect();
        let mut selected = merge_source(operations, &observed)
            .map_err(|error| operation_diagnostic(error, |name| format!("{name:?}")))?;
        selected.sort_unstable();
        sources.push(json!({"registry":source.registry,"pointer":source.pointer,
            "sha256":digest,"operations":selected}));
        Ok(())
    };
    let ((_, operations, sources), status) = verified_planner::plan_recovery_caches(
        (BTreeMap::new(), empty_operations(), Vec::new()),
        declared,
        &|(mut registries, mut operations, mut sources), _, source| {
            let result = read_source(&mut registries, &mut operations, &mut sources, source);
            ((registries, operations, sources), result)
        },
    );
    let subscriptions: Vec<_> = c
        .caches
        .iter()
        .map(|(id, cache)| Subscription {
            cache: id,
            consumers: &cache.consumers,
            producer: &cache.producer,
        })
        .collect();
    let mut names = finish_sources(status, &subscriptions, consumer, operations)?;
    names.sort_unstable();
    Ok(json!({"status":"declared","operations":names,"sources":sources}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 180f87048f4960303690a7262f2acf46cbd413133253be3532b3ed769063690e Supply file, environment, JSON and command observations to read_input and serialize the value and provenance.
fn observe(
    root: &Path,
    input: &Input,
    attempt: Option<&attempt::Attempt>,
    input_id: &str,
) -> Result<Value, String> {
    #[derive(Serialize)]
    struct Receipt<'a> {
        declaration: &'a Input,
        #[serde(flatten)]
        reading: Reading<Value>,
    }
    let reading = read_input(
        input,
        |value, present| {
            let file = path(root, value)?;
            let metadata = fs::symlink_metadata(&file).map_err(|e| {
                (
                    e.kind() == std::io::ErrorKind::NotFound,
                    format!("E_CACHE_INPUT: {value}: {e}"),
                )
            });
            let checked = input_presence(present, metadata, || {
                format!("E_CACHE_INPUT: expected absent file {value}")
            });
            Ok(json!(observed_bytes(checked, |_| file_identity(&file))?))
        },
        |value, pointer| {
            let raw =
                fs::read(path(root, value)?).map_err(|e| format!("E_CACHE_INPUT: {value}: {e}"))?;
            let document: Value = decode(&raw)?;
            let selected = selected_json(value, pointer, |key| document.pointer(key))?;
            Ok((
                json!({"sha256":digest(selected)?}),
                json!({"sha256":sha256(&raw),"length":raw.len()}),
            ))
        },
        |name, present| {
            let observed = std::env::var(name).map_err(|e| match e {
                std::env::VarError::NotPresent => {
                    (true, format!("E_CACHE_INPUT: missing variable {name}"))
                }
                std::env::VarError::NotUnicode(_) => {
                    (false, format!("E_CACHE_INPUT: non-UTF8 variable {name}"))
                }
            });
            let checked = input_presence(present, observed, || {
                format!("E_CACHE_INPUT: expected absent variable {name}")
            });
            let bytes = observed_bytes(checked, |value| {
                Ok((sha256(value.as_bytes()), value.len() as u64))
            })?;
            Ok(json!(bytes))
        },
        |value| Ok(json!({"declaration_sha256":digest(value)?})),
        |command, inherit, result| {
            observe_command(attempt, |owner| {
                probe::observe(root, command, inherit, result, owner, input_id)
            })
        },
        |registry, node, edges| registered_files(root, registry, node, edges),
    )?;
    serde_json::to_value(Receipt {
        declaration: input,
        reading,
    })
    .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a04cb44d95b60915181d95a6b09aa1c1392668b6ec9fdc45be47309371f47cf1 Decode FILEMAP rows, supply selected memberships and file identities to record_file and serialize the least closed graph in sorted sets.
fn registered_files(
    root: &Path,
    registry: &str,
    node: &str,
    kinds: &[String],
) -> Result<Value, String> {
    let registry: Value =
        decode(&fs::read(no_symlink_parents(root, registry)?).map_err(|e| e.to_string())?)?;
    let declared = project_rows(
        registry["schema_version"] == 2,
        registry["project_edges"].as_array(),
    )?;
    let links = declared
        .iter()
        .map(|edge| {
            project_edge(
                edge["kind"].as_str(),
                edge["from"].as_str(),
                edge["to"].as_str(),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let reached = registered_nodes(node, &links, kinds);
    let edges: BTreeSet<_> = links
        .into_iter()
        .filter(|edge| follow(*edge, kinds, &reached))
        .collect();
    let nodes: BTreeSet<_> = std::iter::once(node)
        .chain(edges.iter().map(|edge| edge.0))
        .collect();

    let rows = registry["files"]
        .as_array()
        .ok_or("E_CACHE_INPUT: files missing")?;
    let (files, status) = plan_recovery_caches(BTreeMap::new(), rows, &|files, _, file| {
        let selected = file["edges"].as_array().map(|memberships| {
            memberships
                .iter()
                .filter_map(|edge| {
                    file_edge(edge["kind"].as_str(), edge["to"].as_str(), kinds, &reached)
                })
                .collect::<BTreeSet<_>>()
        });
        let count = selected.as_ref().map(BTreeSet::len);
        record_file(files, count, file["path"].as_str(), |mut files, name| {
            let read = || file_identity(&no_symlink_parents(root, name)?);
            let inserted = read().map(|(digest, length)| {
                let row = json!({"sha256":digest,"length":length,"edges":selected});
                files.insert(name.to_owned(), row)
            });
            (files, inserted)
        })
    });
    finish_files(status, files.is_empty(), node)?;
    Ok(json!({"nodes":nodes,"edges":edges,"files":files}))
}

/// Read only the selected consumer's explicitly named inputs. Literal values are
/// declarations; hashing them does not turn them into toolchain observations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2ad5d86785ca7530da16e7bd3b11ed25f6b79e49652f17e723182deef56ac5fc Provide the public filesystem entry to the cache attempt owner.
pub fn prepare(root: &Path, c: &Config, consumer: &str) -> Result<Value, String> {
    attempt::prepare(root, c, consumer, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d0ed5cef9b891ab207d231c9e7e5fd1e2c641867f9d168a934ded01816aec850 Forward the native retained JSON observations into prepare_inputs.
fn prepare_with_inputs(
    root: &Path,
    c: &Config,
    consumer: &str,
    prior: Option<&Value>,
) -> Result<Value, String> {
    prepare_inputs(root, c, consumer, prior, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2dbcc18c4f26653c89f8628b1c5f55e88d34b4d91682aabbc8252b7beb81614f Read checkout, artifact and path facts for use_primary_checkout, admit_artifact_binding and conflicting_paths. Supply selected inputs to collect_plan_inputs, select_plan_input and key_observation and encode cache identities and compatible_keys.
fn prepare_inputs(
    root: &Path,
    c: &Config,
    consumer: &str,
    prior: Option<&Value>,
    attempt: Option<&attempt::Attempt>,
) -> Result<Value, String> {
    validate(c)?;
    name(consumer)?;
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    if c.require_primary_checkout {
        let git = root.join(".git");
        let metadata = fs::symlink_metadata(&git).map_err(|e| format!("E_CACHE_OWNERSHIP: {e}"))?;
        let shared = match fs::symlink_metadata(git.join("commondir")) {
            Ok(_) => true,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            Err(error) => return Err(format!("E_CACHE_OWNERSHIP: {error}")),
        };
        if !use_primary_checkout(metadata.is_dir(), shared) {
            return Err(
                "E_CACHE_OWNERSHIP: this cache transport requires a primary Git checkout".into(),
            );
        }
    }
    let selected: BTreeMap<_, _> = c
        .caches
        .iter()
        .filter(|(_, cache)| crate::for_consumer(&cache.consumers, consumer))
        .collect();
    if selected.is_empty() {
        return Err(format!("E_CACHE_CONSUMER: no registration for {consumer}"));
    }
    let operation_contract = consumer_operations(&root, c, consumer)?;
    let registry: Value = decode(
        &fs::read(no_symlink_parents(&root, &c.artifact_registry)?).map_err(|e| e.to_string())?,
    )?;
    let registered = registry["artifacts"]
        .as_array()
        .ok_or("E_CACHE_CONFIG: artifact registry needs an artifacts array")?;
    let mut observations: BTreeMap<String, Value> = BTreeMap::new();
    let mut paths = BTreeSet::new();
    let mut entries = BTreeMap::new();
    for (id, cache) in selected {
        let mut artifacts = BTreeMap::new();
        let mut bindings = BTreeMap::new();
        for artifact_id in &cache.artifacts {
            let artifact = &c.artifacts[artifact_id];
            let found: Vec<_> = registered
                .iter()
                .filter(|row| row["path"] == artifact.path)
                .collect();
            let binding = match found.as_slice() {
                [row] => Some((
                    row["owner"] == artifact.owner,
                    row["tracked"] == false,
                    row["kind"] == "execution-evidence",
                )),
                _ => None,
            };
            if !admit_artifact_binding(binding) {
                return Err(format!(
                    "E_CACHE_ARTIFACT: {artifact_id} requires one matching untracked, nonevidence artifact registration"
                ));
            }
            bindings.insert(artifact_id, found[0]);
            let absolute = path(&root, &artifact.path)?;
            if !absolute.starts_with(&root) {
                return Err("E_CACHE_PATH: host artifact escaped its root".into());
            }
            for protected in [root.join(".git"), root.join(".chrono-harness/state")] {
                if conflicting_paths(
                    absolute.starts_with(&protected),
                    protected.starts_with(&absolute),
                ) {
                    return Err(
                        "E_CACHE_PATH: Git metadata and execution state cannot be cached".into(),
                    );
                }
            }
            if paths.iter().any(|p: &PathBuf| {
                conflicting_paths(p.starts_with(&absolute), absolute.starts_with(p))
            }) {
                return Err("E_CACHE_PATH: selected cache artifacts overlap".into());
            }
            paths.insert(absolute);
            artifacts.insert(artifact_id, artifact);
        }
        let (next, checked) = collect_plan_inputs(
            observations,
            &cache.compatibility_inputs,
            &cache.source_inputs,
            &|seen, id| seen.contains_key(id),
            &|input_id| {
                select_plan_input(
                    prior.map(|inputs| inputs.get(input_id)),
                    |value| {
                        let declared = serde_json::to_value(&c.inputs[input_id])
                            .map_err(|error| error.to_string())?;
                        Ok(value["declaration"] == declared)
                    },
                    |value| value.clone(),
                    || observe(&root, &c.inputs[input_id], attempt, input_id),
                )
                .map(Some)
            },
            &|mut seen, id, value| {
                seen.insert(id.clone(), value);
                seen
            },
        );
        checked?;
        observations = next;
        let values = |ids: &[String]| -> BTreeMap<_, _> {
            ids.iter()
                .map(|id| {
                    let value = key_observation(observations[id].clone(), |mut value, field| {
                        value
                            .as_object_mut()
                            .expect("validated observation")
                            .remove(field);
                        value
                    });
                    (id.clone(), value)
                })
                .collect()
        };
        let mut identity = json!({"schema":c.schema,"namespace":c.namespace,"cache":id,
            "owner":cache.owner,"producer":cache.producer,
            "restore":cache.restore,"artifacts":artifacts,
            "artifact_registry":c.artifact_registry,"artifact_bindings":bindings,
            "inputs":values(&cache.compatibility_inputs)});
        if cache.verify_contents {
            identity["content_verification"] = json!(content::METHOD);
        }
        if cache.refresh_sources {
            identity["source_freshness"] = json!(freshness::METHOD);
        }
        let compatibility = digest(&identity)?;
        let source = digest(&values(&cache.source_inputs))?;
        let prefix = format!("chrono-v2-{compatibility}-");
        entries.insert(
            id,
            json!({"owner":cache.owner,"producer":cache.producer,
            "artifacts":artifacts,"key":format!("{prefix}{source}"),
            "restore_keys":compatible_keys(prefix, cache.restore == Restore::Compatible),
            "handling":"registered-build-required","status":"prepared-unrestored"}),
        );
        if cache.verify_contents {
            entries.get_mut(id).unwrap()["content_verification"] = json!(content::METHOD);
        }
        if cache.save_on_failure {
            entries.get_mut(id).unwrap()["save_on_failure"] = json!(true);
        }
        if cache.refresh_sources {
            entries.get_mut(id).unwrap()["source_freshness"] = json!(freshness::METHOD);
        }
    }
    for source in &c.consumer_operations[consumer] {
        let input = no_symlink_parents(&root, &source.registry)?;
        if paths.iter().any(|artifact| input.starts_with(artifact)) {
            return Err(format!(
                "E_CACHE_PATH: consumer registry {} is inside a selected cache artifact",
                source.registry
            ));
        }
    }
    for id in observations.keys() {
        let mut inputs = Vec::new();
        if let Input::File { path: input, .. } | Input::JsonValue { path: input, .. } =
            &c.inputs[id]
        {
            inputs.push(path(&root, input)?);
        }
        if matches!(c.inputs[id], Input::Command { .. }) {
            for value in [
                &observations[id]["observation"]["executable"],
                &observations[id]["observation"]["file"]["path"],
            ] {
                if let Some(value) = value.as_str() {
                    inputs.push(fs::canonicalize(value).map_err(|e| e.to_string())?);
                }
            }
        }
        if matches!(c.inputs[id], Input::RegisteredFiles { .. }) {
            for name in observations[id]["observation"]["files"]
                .as_object()
                .ok_or("E_CACHE_INPUT: file observations")?
                .keys()
            {
                inputs.push(path(&root, name)?);
            }
        }
        for input in inputs {
            if paths.iter().any(|artifact| input.starts_with(artifact)) {
                return Err(format!(
                    "E_CACHE_PATH: registered input {id} is inside a selected cache artifact"
                ));
            }
        }
    }
    let mut plan = json!({"schema":"chrono-cache-plan/v2",
        "consumer":consumer,"caches":entries,"inputs":observations,
        "input_completeness_proven":false,"execution":"not-started",
        "planner":current_executable_identity()?,"consumer_operations":operation_contract});
    if c.recover_failed_restores {
        plan["recovery"] = json!({"method":"discard-failed-host-restores","host_root":root,
            "registration_sha256":digest(c)?});
        if c.recover_unconfirmed_restores {
            plan["recovery"]["unconfirmed"] = json!(true);
        }
    }
    Ok(plan)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b54249d6fe5b4c568c9271fea2679c3ce458d57f70b50c530e55d1135184883a Supply argv, native command adapters, host Git, plan JSON, sorted cache fields and file IO to cache_command, parse_options, publish_unbound, append_field and deliver_plan.
pub fn dispatch(args: &[String]) -> Result<String, String> {
    use verified_planner::cli::CacheCommand::*;
    match verified_planner::cli::cache_command(args.first().map(String::as_str)) {
        Zip => {
            return zip_records::dispatch(&args[1..]).map_err(|e| e.to_string());
        }
        Combine => {
            return record_stage::combine(&args[1..]).map_err(|e| e.to_string());
        }
        Stage => {
            return record_stage::dispatch(&args[1..]).map_err(|e| e.to_string());
        }
        Install => {
            return archive::install(&args[1..]);
        }
        Unpack => {
            return archive::unpack(&args[1..]);
        }
        Pack => {
            return archive::dispatch(&args[1..]);
        }
        Index => {
            let [_, host, root, patterns @ ..] = args else {
                return Err("expected index-digest --host-root DIR GLOB...".into());
            };
            if host != "--host-root" || patterns.is_empty() {
                return Err("expected index-digest --host-root DIR GLOB...".into());
            }
            let output = std::process::Command::new("git")
                .current_dir(root)
                .args(["ls-files", "--stage", "-z", "--"])
                .args(patterns.iter().map(|pattern| format!(":(glob){pattern}")))
                .output()
                .map_err(|error| format!("git ls-files: {error}"))?;
            let digest = index_digest(output.status.success(), output.stdout, |bytes| {
                sha256(&bytes)
            })
            .ok_or_else(|| {
                if output.status.success() {
                    "patterns select no tracked file".to_owned()
                } else {
                    format!(
                        "git ls-files: {}",
                        String::from_utf8_lossy(&output.stderr).trim()
                    )
                }
            })?;
            return Ok(format!("{digest}\n"));
        }
        FileKey => {
            let [_, host, root, prefix, file] = args else {
                return Err("expected file-key --host-root DIR PREFIX FILE".into());
            };
            if host != "--host-root" {
                return Err("expected file-key --host-root DIR PREFIX FILE".into());
            }
            let path = no_symlink_parents(Path::new(root), file)?;
            let (digest, _) = file_identity(&path)?;
            let key = raw_file_key(prefix, &digest).ok_or("invalid file-key prefix")?;
            return Ok(format!("{key}\n"));
        }
        Seal => {
            return content::dispatch(&args[1..]);
        }
        Recover => {
            return recovery::dispatch(&args[1..]);
        }
        Unknown => {
            return Err("expected chrono-cache plan".into());
        }
        Plan => {}
    }
    let options = parse_options(&args[1..], false)
        .ok_or("plan requires unique host-root/config/consumer and optional github-output")?;
    let (root, config, consumer) =
        plan_inputs(&options).ok_or("plan requires host-root/config/consumer")?;
    let root = Path::new(root);
    let began = std::time::Instant::now();
    tracing::debug!(
        event_id = "cache.plan.preparing",
        consumer,
        "preparing cache plan"
    );
    let _activity = retention::Session::scope(root)?;
    if !verified_planner::restore_prefix(config, Some(".chrono-harness/")) {
        return Err("E_CACHE_CONFIG: registration must belong to host .chrono-harness".into());
    }
    if let Some(path) = options.get("--plan-output") {
        if !verified_planner::restore_prefix(path, Some(".chrono-harness/state/")) {
            return Err("E_CACHE_OUTPUT: plan must belong to retained host state".into());
        }
        no_symlink_parents(root, path)?;
    }
    let c: Config =
        decode(&fs::read(no_symlink_parents(root, config)?).map_err(|e| e.to_string())?)?;
    let plan = attempt::prepare(root, &c, consumer, options.get("--plan-output"))?;
    tracing::debug!(
        event_id = "cache.plan.prepared",
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "cache attempt returned its prepared plan"
    );
    deliver_plan(
        options.get("--plan-output"),
        options.get("--github-output"),
        |path| {
            let target = no_symlink_parents(root, path)?;
            fs::create_dir_all(target.parent().ok_or("E_CACHE_OUTPUT: plan parent")?)
                .map_err(|e| e.to_string())?;
            let raw = serde_json::to_vec(&plan).map_err(|e| e.to_string())?;
            publish_unbound(
                attempt::publish_plan(root, path, &plan),
                || {
                    fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(&target)
                        .map_err(|error| (error.kind() as u32, error))
                },
                std::io::ErrorKind::AlreadyExists as u32,
                |mut file| file.write_all(&raw).map_err(|e| e.to_string()),
                || {
                    fs::read(&target)
                        .map(|bytes| same_plan(&raw, &bytes))
                        .map_err(|e| e.to_string())
                },
                |error| format!("E_CACHE_OUTPUT: {error}"),
            )?;
            tracing::debug!(
                event_id = "cache.plan.published",
                elapsed_seconds = began.elapsed().as_secs_f64(),
                "cache plan output publication returned"
            );
            Ok(())
        },
        || {
            let caches = plan["caches"]
                .as_object()
                .ok_or("E_CACHE_OUTPUT: caches object")?;
            // The provider uses the same lexical ordering of the exact selected set.
            let mut selected: Vec<_> = caches.iter().collect();
            selected.sort_unstable_by_key(|(id, _)| *id);
            let header = output_header(
                c.recover_failed_restores,
                caches
                    .values()
                    .any(|cache| cache.get("content_verification").is_some()),
                content::METHOD,
            );
            let (text, status) = verified_planner::plan_recovery_caches(
                header,
                &selected,
                &|text, index, &(_, cache)| {
                    let prefix = format!("cache_{index}");
                    let text = cache_flags(
                        text,
                        &prefix,
                        cache["content_verification"].as_str(),
                        cache["save_on_failure"] == true,
                    );
                    let fields = (|| -> Result<_, String> {
                        let paths = cache["artifacts"]
                            .as_object()
                            .ok_or("E_CACHE_OUTPUT: artifacts object")?
                            .values()
                            .map(|a| a["path"].as_str().ok_or("E_CACHE_OUTPUT: artifact path"))
                            .collect::<Result<Vec<_>, _>>()?
                            .join("\n");
                        let restore = cache["restore_keys"]
                            .as_array()
                            .ok_or("E_CACHE_OUTPUT: restore keys")?
                            .iter()
                            .map(|v| v.as_str().ok_or("E_CACHE_OUTPUT: restore key"))
                            .collect::<Result<Vec<_>, _>>()?
                            .join("\n");
                        let key = cache["key"].as_str().ok_or("E_CACHE_OUTPUT: key")?;
                        Ok((key, paths, restore))
                    })();
                    let (key, paths, restore) = match fields {
                        Ok(values) => values,
                        Err(error) => return (text, Err(error)),
                    };
                    verified_planner::plan_recovery_caches(
                        text,
                        &output_fields(key, &paths, &restore),
                        &|body, _, &(suffix, value)| {
                            let delimiter = format!("chrono_{}", sha256(value.as_bytes()));
                            append_field(
                                body,
                                &prefix,
                                suffix,
                                value,
                                &delimiter,
                                value.lines().any(|line| line == delimiter),
                            )
                        },
                    )
                },
            );
            status?;
            Ok(text)
        },
        |output, text| {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)
                .map_err(|e| format!("E_CACHE_OUTPUT: {e}"))?;
            file.write_all(text.as_bytes())
                .map_err(|e| format!("E_CACHE_OUTPUT: {e}"))
        },
    )?;
    Ok(serde_json::to_string(&plan).map_err(|e| e.to_string())? + "\n")
}
