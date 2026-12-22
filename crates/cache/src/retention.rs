//! The installed runner owns publication locks, original process streams and retention metadata.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub open spec fn safe_field(bytes: Seq<u8>, key: bool) -> bool {
    (!key || bytes.len() > 0) && forall|i:int| 0 <= i < bytes.len() ==>
        bytes[i] != 0 && (!key || bytes[i] != 61)
}

pub fn command_field(bytes: &[u8], key: bool) -> (ok: bool)
    ensures ok == safe_field(bytes@, key),
{
    if key && bytes.len() == 0 { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), !key || bytes.len() > 0,
            forall|j:int| 0 <= j < i ==> bytes@[j] != 0 && (!key || bytes@[j] != 61),
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 || (key && bytes[i] == 61) { return false; }
        i += 1;
    }
    true
}

pub fn command_limits(program: &[u8], timeout: u64, limit: usize) -> (ok: bool)
    ensures ok == (program.len() > 0 && safe_field(program@, false)
        && timeout > 0 && 0 < limit <= 67108864),
{
    program.len() > 0 && command_field(program, false) && timeout > 0 && limit > 0 && limit <= 67_108_864
}

/// Inspect every argument and explicit binding before inheriting environment.
fn command_allowed(program: &str, timeout: u64, limit: usize, args: &[&str], env: &[(&str, &str)])
    -> (allowed: bool)
    ensures allowed == (program.spec_bytes().len() > 0 && safe_field(program.spec_bytes(), false)
        && timeout > 0 && 0 < limit <= 67108864
        && (forall|i:int| 0 <= i < args.len() ==> safe_field(args@[i].spec_bytes(), false))
        && (forall|i:int| 0 <= i < env.len() ==> safe_field(env@[i].0.spec_bytes(), true)
            && safe_field(env@[i].1.spec_bytes(), false))),
{
    if !command_limits(program.as_bytes(), timeout, limit) { return false; }
    let mut i = 0usize;
    while i < args.len()
        invariant i <= args.len(),
            forall|j:int| 0 <= j < i ==> safe_field(args@[j].spec_bytes(), false),
        decreases args.len() - i,
    {
        if !command_field(args[i].as_bytes(), false) { return false; }
        i += 1;
    }
    let mut j = 0usize;
    while j < env.len()
        invariant j <= env.len(),
            forall|k:int| 0 <= k < j ==> safe_field(env@[k].0.spec_bytes(), true)
                && safe_field(env@[k].1.spec_bytes(), false),
        decreases env.len() - j,
    {
        let (key, value) = env[j];
        if !command_field(key.as_bytes(), true) || !command_field(value.as_bytes(), false) {
            return false;
        }
        j += 1;
    }
    true
}

/// Only open the target returned for this member length. A failed write
/// cannot be turned into a successful receipt by a subsequent sync.
pub fn write_reserved<T, H, E, R, O, W, Y>(bytes: &[u8], reserve: R, open: O, write: W, sync: Y)
    -> (out: Result<(), E>)
    where R: FnOnce(usize) -> Result<T, E>, O: FnOnce(T) -> Result<H, E>,
          W: FnOnce(H, &[u8]) -> Result<H, E>, Y: FnOnce(H) -> Result<(), E>,
    requires reserve.requires((bytes.len(),)), forall|t: T| open.requires((t,)),
        forall|h: H| write.requires((h, bytes)), forall|h: H| sync.requires((h,)),
    ensures exists|reservation: Result<T, E>| #[trigger] reserve.ensures((bytes.len(),), reservation)
        && match reservation {
            Err(error) => out == Err::<(), E>(error),
            Ok(target) => exists|opened: Result<H, E>| #[trigger] open.ensures((target,), opened)
                && match opened {
                    Err(error) => out == Err::<(), E>(error),
                    Ok(file) => exists|written: Result<H, E>| #[trigger] write.ensures((file, bytes), written)
                        && match written {
                            Err(error) => out == Err::<(), E>(error),
                            Ok(handle) => sync.ensures((handle,), out),
                        },
                },
        },
{
    let target = reserve(bytes.len())?;
    let file = open(target)?;
    let written = write(file, bytes)?;
    sync(written)
}

pub enum ProgramPath { Absolute, Relative, Search }

pub fn program_path(absolute: bool, slash: bool) -> (kind: ProgramPath)
    ensures kind == if absolute { ProgramPath::Absolute }
        else if slash { ProgramPath::Relative } else { ProgramPath::Search },
{
    if absolute { ProgramPath::Absolute }
    else if slash { ProgramPath::Relative } else { ProgramPath::Search }
}

/// A matching PATH entry keeps the bare name for the OS. Only a miss
/// consults the launcher's parent, which may itself be unavailable.
fn installed_name<T,F:FnOnce()->Option<T>>(name:T, found:bool, sibling:F) -> (out:T)
    requires sibling.requires(()),
    ensures if found { out == name } else {
        exists|other:Option<T>| #[trigger] sibling.ensures((),other)
            && out == match other { Some(path) => path, None => name }
    },
{
    if found { return name; }
    let other = sibling();
    assert(sibling.ensures((),other));
    match other { Some(path) => path, None => name }
}

#[verifier::prophetic]
spec fn still_regular<T,F:FnOnce(&T)->bool>(chosen:Option<T>, regular:F, result:Option<T>) -> bool {
    match chosen {
        None => result.is_none(),
        Some(p) => regular.ensures((&p,),result.is_some())
            && (result.is_some() ==> result == Some(p)),
    }
}

/// All three choices must still be regular files at the final observation.
/// A vanished search hit is an error, never permission to try the next hit.
fn resolve_program<T,A,R,S,F>(kind:ProgramPath, absolute:A, relative:R, search:S, regular:F)
    -> (result:Option<T>)
    where A:FnOnce()->T, R:FnOnce()->T, S:FnOnce()->Option<T>, F:FnOnce(&T)->bool,
    requires absolute.requires(()), relative.requires(()), search.requires(()),
        forall|p:&T| regular.requires((p,)),
    ensures exists|chosen:Option<T>| (match kind {
        ProgramPath::Absolute => chosen matches Some(p) && absolute.ensures((),p),
        ProgramPath::Relative => chosen matches Some(p) && relative.ensures((),p),
        ProgramPath::Search => search.ensures((),chosen),
    }) && #[trigger] still_regular(chosen,regular,result),
{
    let chosen = match kind {
        ProgramPath::Absolute => Some(absolute()),
        ProgramPath::Relative => Some(relative()),
        ProgramPath::Search => search(),
    };
    let result = match chosen {
        Some(p) => if regular(&p) { Some(p) } else { None },
        None => None,
    };
    assert(still_regular(chosen,regular,result));
    result
}

pub fn retain_session<T,E,F: FnOnce() -> Result<T,E>>(live: Option<T>, launch: F)
    -> (result: Result<T,E>)
    requires live.is_none() ==> launch.requires(()),
    ensures match live { Some(owner) => result == Ok(owner), None => launch.ensures((), result) },
{
    match live { Some(owner) => Ok(owner), None => launch() }
}


/// Make the child available to wait only after relinquishing the input pipe.
fn close_and_wait<I,H,R,C,W>(input:Option<I>, close:C, wait:W) -> (out:R)
    where C:FnOnce(Option<I>)->H, W:FnOnce(H)->R,
    requires close.requires((input,)), forall|child:H| wait.requires((child,)),
    ensures exists|child:H| #[trigger] close.ensures((input,),child)
        && wait.ensures((child,),out),
{
    let child = close(input);
    assert(close.ensures((input,),child));
    wait(child)
}

/// retain_session calls this only on a miss. A failed launch must not
/// install a key. Register the new connection at the same canonical root.
fn start_connection<K,T,E,L,R>(root:K, launch:L, remember:R) -> (out:Result<T,E>)
    where L:FnOnce(&K)->Result<T,E>, R:FnOnce(K,&T),
    requires launch.requires((&root,)), forall|v:&T| remember.requires((root,v)),
    ensures launch.ensures((&root,),out),
        out matches Ok(value) ==> remember.ensures((root,&value),()),
{
    let value = launch(&root)?;
    remember(root,&value);
    Ok(value)
}

fn keep_connection(owners:usize) -> (keep:bool)
    ensures keep == (owners > 0),
{
    owners != 0
}

/// Policy absence and a live service declining adoption are distinct inputs.
/// Only the latter queries the owner. Retain that very session with its reply.
fn adopt<S,P,I,E,Q,B>(scope:Result<Option<S>,E>, request:Q, build:B) -> (out:Result<Option<I>,E>)
    where Q:FnOnce(&S,&'static str,&'static str)->Result<Option<P>,E>, B:FnOnce(S,P)->I,
    requires forall|s:&S| request.requires((s,"cache-plan","cache-probe-attempt")),
        forall|s:S,p:P| build.requires((s,p)),
    ensures match scope {
        Err(e) => out == Err::<Option<I>,E>(e),
        Ok(None) => out == Ok::<Option<I>,E>(None),
        Ok(Some(s)) => exists|reply:Result<Option<P>,E>|
            #[trigger] request.ensures((&s,"cache-plan","cache-probe-attempt"),reply)
            && match reply {
                Err(e) => out == Err::<Option<I>,E>(e),
                Ok(None) => out == Ok::<Option<I>,E>(None),
                Ok(Some(p)) => out matches Ok(Some(i)) && build.ensures((s,p),i),
            },
    },
{
    let Some(s) = scope? else { return Ok(None); };
    let reply = request(&s,"cache-plan","cache-probe-attempt");
    assert(request.ensures((&s,"cache-plan","cache-probe-attempt"),reply));
    match reply? { None => Ok(None), Some(p) => Ok(Some(build(s,p))) }
}

/// Replay addresses exactly the retained attempt. A successful maintenance
/// reply only permits the caller to re-read status, never declares completion.
fn maintain_one<'a,T,E,Q:FnOnce([&'a str;1])->Result<T,E>>(id:&'a str, send:Q)
    -> (out:Result<(),E>)
    requires send.requires(([id],)),
    ensures exists|ids:[&'a str;1],reply:Result<T,E>| #[trigger] send.ensures((ids,),reply)
        && ids[0] == id
        && match reply { Err(e) => out == Err::<(),E>(e), Ok(_) => out.is_ok() },
{
    let ids = [id];
    let reply = send(ids);
    assert(send.ensures((ids,),reply));
    reply?;
    Ok(())
}

/// The only producer serializes a plan as JSON text. Forward its complete
/// payload and the owner's answer, including a refusal.
fn publish_text<'a,S,O,E,F>(scope:Result<Option<S>,E>, path:&'a str, text:&'a str,
    outcome:O, publish:F) -> (out:Result<bool,E>)
    where F:FnOnce(S,&'static str,&'a str,&'a str,O)->Result<bool,E>,
    requires forall|s:S| publish.requires((s,"cache-plan",path,text,outcome)),
    ensures match scope {
        Err(e) => out == Err::<bool,E>(e),
        Ok(None) => out == Ok::<bool,E>(false),
        Ok(Some(s)) => publish.ensures((s,"cache-plan",path,text,outcome),out),
    },
{
    let Some(s) = scope? else { return Ok(false); };
    publish(s,"cache-plan",path,text,outcome)
}

pub fn complete_response(line: &[u8]) -> (ok: bool)
    ensures ok == (line.len() > 0 && line@[line.len()-1] == 10),
{
    line.len() > 0 && line[line.len()-1] == b'\n'
}

pub fn limits_adopted(limits: Option<&bool>) -> (adopted: bool)
    ensures adopted == (limits matches Some(value) && *value),
{
    matches!(limits, Some(value) if *value)
}

/// Only NotFound suppresses startup. Keep the exact native failure for the
/// caller's diagnostic in every other case.
fn policy_result<E, T, F>(observed: Result<(), (u32, E)>, not_found: u32, error: F)
    -> (out: Result<(), Option<T>>)
    where F: FnOnce(E) -> T,
    requires forall|e: E| error.requires((e,)),
    ensures match observed {
        Ok(()) => out == Ok::<(), Option<T>>(()),
        Err((kind, cause)) => if kind == not_found {
            out == Err::<(), Option<T>>(None)
        } else { match out {
            Err(Some(detail)) => error.ensures((cause,), detail),
            _ => false,
        } },
    },
{
    match observed {
        Ok(()) => Ok(()),
        Err((kind, cause)) => if kind == not_found { Err(None) }
            else { Err(Some(error(cause))) },
    }
}

/// Terminate and flush a successfully written request before consuming one
/// response. Even valid JSON without the final newline is an incomplete frame.
fn exchange<W, T, A, F, R, D>(sent: Result<W, String>, terminate: A, flush: F,
    receive: R, decode: D) -> (out: Result<T, String>)
    where A: FnOnce(W, u8) -> Result<W, String>, F: FnOnce(W) -> Result<(), String>,
        R: FnOnce(u8) -> Result<Vec<u8>, String>,
        D: FnOnce(Vec<u8>) -> Result<Result<T, String>, String>,
    requires forall|w: W| terminate.requires((w, 10u8)), forall|w: W| flush.requires((w,)),
        receive.requires((10u8,)), forall|line: Vec<u8>| decode.requires((line,)),
    ensures match sent {
        Err(e) => out == Err::<T, String>(e),
        Ok(input) => exists|ended: Result<W, String>| #[trigger] terminate.ensures((input, 10u8), ended)
            && match ended {
                Err(e) => out == Err::<T, String>(e),
                Ok(w) => exists|flushed: Result<(), String>| #[trigger] flush.ensures((w,), flushed)
                    && match flushed {
                        Err(e) => out == Err::<T, String>(e),
                        Ok(()) => exists|read: Result<Vec<u8>, String>| #[trigger] receive.ensures((10u8,), read)
                            && match read {
                                Err(e) => out == Err::<T, String>(e),
                                Ok(line) => if line.len() == 0 || line@[line.len()-1] != 10 {
                                    out matches Err(e) && e@ == "incomplete retained artifact response"@
                                } else {
                                    exists|data: Result<Result<T, String>, String>|
                                        #[trigger] decode.ensures((line,), data) && match data {
                                            Err(e) => out == Err::<T, String>(e),
                                            Ok(result) => out == result,
                                        }
                                },
                            },
                    },
            },
    },
{
    let input = terminate(sent?, b'\n')?;
    flush(input)?;
    let line = receive(b'\n')?;
    if !complete_response(&line) {
        return Err("incomplete retained artifact response".to_string());
    }
    decode(line)?
}

/// A missing policy suppresses startup. Every other failure retains the caller's error.
pub fn open_if_configured<T, E, F: FnOnce() -> Result<T, E>>(
    policy: Result<(), Option<E>>, open: F,
) -> (result: Result<Option<T>, E>)
    requires policy.is_ok() ==> open.requires(()),
    ensures match policy {
        Ok(()) => match result {
            Ok(Some(service)) => open.ensures((), Ok(service)),
            Err(error) => open.ensures((), Err(error)),
            Ok(None) => false,
        },
        Err(None) => result == Ok::<Option<T>, E>(None),
        Err(Some(error)) => result == Err::<Option<T>, E>(error),
    },
{
    match policy {
        Ok(()) => match open() {
            Ok(service) => Ok(Some(service)),
            Err(error) => Err(error),
        },
        Err(None) => Ok(None),
        Err(Some(error)) => Err(error),
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e7ab40ca61679eca889db3910a69d4387a04555afec590a2cb0fd6feb5dc2c3f Supply the OS metadata result and NotFound code to policy_result for logging and retention.
pub(crate) fn observe_policy<E>(
    path: &Path,
    error: impl FnOnce(std::io::Error) -> E,
) -> Result<(), Option<E>> {
    policy_result(
        std::fs::symlink_metadata(path)
            .map(drop)
            .map_err(|cause| (cause.kind() as u32, cause)),
        std::io::ErrorKind::NotFound as u32,
        error,
    )
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_planner::cli::first_on_path;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    io::{BufRead, BufReader, Write},
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    rc::{Rc, Weak},
};

#[cfg(not(verus_keep_ghost))]
pub struct Session {
    io: Rc<RefCell<Connection>>,
}
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static ACTIVE: RefCell<BTreeMap<PathBuf, Weak<RefCell<Connection>>>> = RefCell::new(BTreeMap::new());
}
#[cfg(not(verus_keep_ghost))]
struct Connection {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Connection {
    // verus-boundary a00bb9dc508e01ec058857a890f389a30f27f58e0f2bf5db4685afe92d7e6c85 Close the child stdin pipe and reap the owned process before dropping the last connection.
    fn drop(&mut self) {
        let child = &mut self.child;
        let _ = close_and_wait(
            self.input.take(),
            |input| {
                drop(input);
                child
            },
            Child::wait,
        );
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed4b7515802777787ef5a11787da6f2d21664f25d4a0c7e4ea9d40f9db92ac7f Resolve the executable from process PATH and the native launcher directory.
pub fn installed(name: &str) -> OsString {
    let found = std::env::var_os("PATH").is_some_and(|paths| {
        let bytes = paths.as_bytes();
        first_on_path(bytes, |start, end| {
            Path::new(OsStr::from_bytes(&bytes[start..end]))
                .join(name)
                .is_file()
                .then_some(())
        })
        .is_some()
    });
    installed_name(name.into(), found, || {
        let program = std::env::args_os().next()?;
        let parent = Path::new(&program)
            .parent()
            .filter(|d| !d.as_os_str().is_empty())?;
        Some(
            std::path::absolute(parent)
                .ok()?
                .join(name)
                .into_os_string(),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
impl Session {
    /// The retention owner records read capabilities for the lifetime of one operation.
    /// Multiple requests on this host must use the same owner process.
    // verus-boundary 3718b83e560adf5e0f0aeda73415939d2afad8a1d733b07710e6c9c91a94ce9a Obtain the host policy path and feed its metadata result into open_if_configured.
    pub fn scope(root: &Path) -> Result<Option<Self>, String> {
        let policy = crate::no_symlink_parents(root, ".chrono-harness/retention.json")?;
        open_if_configured(observe_policy(&policy, |error| error.to_string()), || {
            Self::open(root)
        })
    }
    // verus-boundary f7ba4b7b0c29958324ec0b214eb421c24b11552897ac61a6794ef4606ad9e2b6 Pass the canonical path's weak connection to retain_session and construct a native child and pipes on demand.
    pub fn open(root: &Path) -> Result<Self, String> {
        let root = std::fs::canonicalize(root).map_err(|e| e.to_string())?;
        let live = ACTIVE.with(|active| active.borrow().get(&root).and_then(Weak::upgrade));
        retain_session(live, || {
            start_connection(
                root,
                |root| {
                    let mut child = Command::new(installed("chrono-harness"))
                        .arg("retained-artifacts-v1")
                        .current_dir(root)
                        .stdin(Stdio::piped())
                        .stdout(Stdio::piped())
                        .stderr(Stdio::inherit())
                        .spawn()
                        .map_err(|e| format!("start retained-artifacts-v1: {e}"))?;
                    let input = child.stdin.take();
                    let output = BufReader::new(child.stdout.take().unwrap());
                    Ok(Rc::new(RefCell::new(Connection {
                        child,
                        input,
                        output,
                    })))
                },
                |root, io| {
                    ACTIVE.with(|active| {
                        let mut active = active.borrow_mut();
                        active.retain(|_, entry| keep_connection(entry.strong_count()));
                        active.insert(root, Rc::downgrade(io));
                    });
                },
            )
        })
        .map(|io| Self { io })
    }
    // verus-boundary 1b086f9119526fb75c73fbd0c1cbc6cd5e9174fffbb2b5849667e993d23b1fca Supply the child pipes, JSON request and response decoder to exchange. Propagate native IO errors.
    pub fn query<T: DeserializeOwned>(&self, query: Value) -> Result<T, String> {
        let mut io = self.io.borrow_mut();
        let Connection { input, output, .. } = &mut *io;
        let input = input.as_mut().ok_or("original session closed")?;
        let sent = serde_json::to_writer(&mut *input, &query)
            .map(|()| input)
            .map_err(|e| e.to_string());
        exchange(
            sent,
            |input, end| {
                input.write_all(&[end]).map_err(|e| e.to_string())?;
                Ok(input)
            },
            |input| input.flush().map_err(|e| e.to_string()),
            |end| {
                let mut line = Vec::new();
                output
                    .read_until(end, &mut line)
                    .map_err(|e| e.to_string())?;
                Ok(line)
            },
            |line| crate::decode(&line),
        )
    }
    // verus-boundary 585051550b88c9093113a3e26578a494b9d2cd4f4d01ef05e1e82f097d286b95 Encode a retention inventory request for the live service.
    fn fact<T: DeserializeOwned>(&self, fact: Value) -> Result<T, String> {
        self.query(json!({"operation":"inventory","fact":fact}))
    }
    // verus-boundary f3caaea709dca7a83a5646d9c5c60a7a24b0919ffbf329dd664df7ff4a8867c4 Send the native launch path and identity to the retained-artifact verifier.
    pub fn launch(&self, path: &Path, sha256: &str) -> Result<(), String> {
        self.query(json!({"operation":"validate-launch","original":{"path":path,"sha256":sha256}}))
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct Inventory {
    pub session: Session,
    root: PathBuf,
    policies: BTreeMap<String, bool>,
}
#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 675cf691bcf796f3882ff8fe1601daf50007cd33078cc3894c9d161f53ab5afd Decode the optional host adoption reply into native session and policy handles.
    pub fn adopted(root: &Path) -> Result<Option<Self>, String> {
        adopt(
            Session::scope(root),
            |session, plan, attempt| {
                session.fact(json!({"action":"adoption","producers":[plan,attempt]}))
            },
            |session, policies| Self {
                session,
                root: root.to_owned(),
                policies,
            },
        )
    }
    // verus-boundary b1243e73e9bf4c74e37e716ba4fb1d61007bd403cbfd238a85a94d77185dd1a7 Look up the producer in the deserialized BTreeMap for limits_adopted.
    pub fn has_terminal_limits(&self, id: &str) -> bool {
        limits_adopted(self.policies.get(id))
    }
    // verus-boundary d8ed1577735d1abb4579c7472c0e6aed8b383bd548d84d35528af303a70d85a1 Read the rooted original from the inventory protocol.
    pub fn rooted_original(
        &self,
        producer: &str,
        role: &str,
    ) -> Result<Option<(String, String, String, Value)>, String> {
        self.session
            .fact(json!({"action":"rooted","producer":producer,"role":role}))
    }
    // verus-boundary c0fc23838851e09dfa9115a25b2f189c1061cb0ca5dc26c66843c304e3b6ffc1 Read enrollment for a native inventory path.
    pub fn enrolled(&self, path: &str) -> Result<bool, String> {
        self.session.fact(json!({"action":"enrolled","path":path}))
    }
    // verus-boundary ccb0b3925ba8a456990d795d0cfa68401bc8753b4bfc7b291cbdd4547d899911 Read the producer's recorded state through the inventory protocol.
    pub fn producer_status(&self, producer: &str, path: &str) -> Result<Value, String> {
        self.session
            .fact(json!({"action":"status","producer":producer,"path":path}))
    }
    // verus-boundary 1fb95797543676987dd7132a5331b487e137a5c040a9ae9c742c517f77403ae3 Encode maintain_one's singleton attempt selection for the retention owner.
    pub fn maintain_originals(&self, id: &str) -> Result<(), String> {
        maintain_one(id, |ids| {
            self.session
                .fact::<Value>(json!({"action":"maintain","ids":ids}))
        })
    }
    // verus-boundary e0b155b59b5773951d04a22efd1e1116abe590cf87c9f187715267a590cd9a5a Submit the sealed outcome to the external owner for resumption.
    pub fn resume(&self, producer: &str, path: &str, outcome: Value) -> Result<bool, String> {
        self.session.fact(
            json!({"action":"resume-sealed","producer":producer,"path":path,"outcome":outcome}),
        )
    }
    // verus-boundary f14aea6d8b3b3d837ed8c8347023fb0917dd191c1be0d0f20f9e7680a7dcae4d Request original publication evidence for the expected path, digest and byte length.
    pub fn published_original(
        &self,
        path: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        self.session
            .fact(json!({"action":"published","path":path,"sha256":digest,"length":length}))
    }
    // verus-boundary d8a362ea2c54b86457d090243388be679d8bec4720f83ed4569bb29195cd4814 Request membership evidence for the producer, member, digest and byte length.
    pub fn published_tree_member(
        &self,
        producer: &str,
        path: &str,
        member: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        self.session.fact(json!({"action":"member","producer":producer,"path":path,"member":member,"sha256":digest,"length":length}))
    }
    // verus-boundary 02f757d2c7d368783e9195b94a08fd14f1335c2b96265f43fd2dd80bff2e6ec7 Send consumption of the named retained publication to its owner.
    pub fn consume(&self, id: &str) -> Result<(), String> {
        self.session.fact(json!({"action":"consume","id":id}))
    }
    // verus-boundary 9b9a9ad30c9c48f9d6abf3adcc95914ee059462c798a4d02fd85e7275c0631e1 Send the role release to the retention owner.
    pub fn release(&self, role: &str) -> Result<(), String> {
        self.session
            .fact(json!({"action":"release-role","role":role}))
    }
    // verus-boundary c1a0f460196f4779fda08babc4b00ca67964c837658acc25e037a6ce9712e2e9 Transmit the plan path and ordered original paths to the retention service.
    pub fn dependencies_paths(&self, path: &str, originals: &[&str]) -> Result<(), String> {
        self.session
            .query(json!({"operation":"dependencies","path":path,"originals":originals}))
    }
    // verus-boundary 0fc866b324e6a3df64e7943e086506791627a4faa76f74aad33361beafa3e07b Decode the native owner ticket and construct its filesystem handle.
    pub fn plan_rooted(
        self,
        producer: &str,
        path: &str,
        intent: Value,
        role: &str,
    ) -> Result<Publication, String> {
        #[derive(Deserialize)]
        struct Started {
            id: String,
        }
        let reply:Started=self.session.query(json!({"operation":"begin-directory","path":path,"producer":producer,"reference":role,"intent":intent,"rooted":true}))?;
        Ok(Publication {
            dir: self.root.join(path),
            relative: path.into(),
            session: self.session,
            id: reply.id,
        })
    }
}
#[cfg(not(verus_keep_ghost))]
pub struct Publication {
    dir: PathBuf,
    relative: String,
    pub session: Session,
    id: String,
}
#[cfg(not(verus_keep_ghost))]
impl Publication {
    // verus-boundary dbfc085872b18b5a5a6afc0af08f69f0b2cc4d34f68e426962eab4195d1bfe27 Borrow the identifier assigned by the native retention service.
    pub fn id(&self) -> &str {
        &self.id
    }
    // verus-boundary 0f6732c85e93a3339eb538d4a91e96093102b2247a452992ec75bfd27c95c000 Send the relative directory member to the owning session.
    pub fn create_directory(&self, path: &Path) -> Result<(), String> {
        self.session.query(json!({"operation":"create-directory-member","path":self.relative,"name":path.strip_prefix(&self.dir).map_err(|e|e.to_string())?}))
    }
    // verus-boundary 8d289742775f05621337c864bba699d1bdd6849ee0a55f5e3264cffbec418ce5 Bind write_reserved to the owner target, exclusive file creation, write_all and sync_all.
    pub fn write_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let name = path.strip_prefix(&self.dir).map_err(|e| e.to_string())?;
        write_reserved(
            bytes,
            |length| {
                self.session.query::<PathBuf>(json!({
                    "operation":"reserve-directory-file","path":self.relative,"name":name,"length":length
                }))
            },
            |target| {
                std::fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(target)
                    .map_err(|e| e.to_string())
            },
            |mut file, raw| {
                file.write_all(raw)
                    .map(|()| file)
                    .map_err(|e| e.to_string())
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary dd72187770fafa1c15ac6311e8faf8cf0dd6570a232a23467606906081510c3c Deliver the directory outcome over the native owner protocol.
    pub fn complete_sealed(self, outcome: Value) -> Result<(), String> {
        self.session
            .query(json!({"operation":"seal-directory","path":self.relative,"outcome":outcome}))
    }
    // verus-boundary 510bbdf133e5eba48437fec6efee432f7ec0690ff443158a25ce18d6bd48f39e Send the retained command and its expected identity to the native executor.
    pub fn execute(
        &self,
        member: &str,
        command: &CommandSpec,
        sha256: &str,
    ) -> Result<Value, String> {
        self.session.query(json!({"operation":"execute-retained","path":self.relative,"member":member,"command":command,"expected_sha256":sha256}))
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7902ef8a4fdaefc9b8291a710aac4089ab1cd5aca5fbef425d28a1e6765adb8e Encode the plan text and outcome selected by publish_text into the retention protocol.
pub fn publish_final(root: &Path, path: &str, text: &str, outcome: Value) -> Result<bool, String> {
    publish_text(
        Session::scope(root),
        path,
        text,
        outcome,
        |session, producer, path, text, outcome| {
            session.fact(json!({"action":"final-original","producer":producer,"path":path,"text":text,"outcome":outcome}))
        },
    )
}
#[derive(Deserialize, Serialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct CommandSpec {
    pub program: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
impl CommandSpec {
    // verus-boundary a977dd2c1c7ff7e86c83dbfb55cc4a1f4c00b3aae7d50636bac4e3d294d4ff2a Borrow all argument strings and ordered environment pairs for command_allowed and return the original command diagnostic.
    pub fn validate(&self) -> Result<(), String> {
        let args: Vec<_> = self.args.iter().map(String::as_str).collect();
        let env: Vec<_> = self
            .env
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        if !command_allowed(
            &self.program,
            self.timeout_seconds,
            self.output_limit_bytes,
            &args,
            &env,
        ) {
            return Err("invalid command/bounds".into());
        }
        Ok(())
    }
    // verus-boundary 6d5be2f81174c0fdbf3cf0bc326d75633ce47c0f6a71c936fb9331955f3bc678 Look up regular files on the native search path selected by program_path.
    pub fn program(&self, root: &Path) -> Result<PathBuf, String> {
        let p = Path::new(&self.program);
        resolve_program(
            program_path(p.is_absolute(), self.program.contains('/')),
            || p.to_owned(),
            || root.join(p),
            || {
                let search = self
                    .env
                    .get("PATH")
                    .map(String::as_str)
                    .unwrap_or("")
                    .as_bytes();
                first_on_path(search, |start, end| {
                    let path = root.join(OsStr::from_bytes(&search[start..end])).join(p);
                    path.is_file().then_some(path)
                })
            },
            |path| path.is_file(),
        )
        .ok_or_else(|| format!("executable not found: {}", self.program))
    }
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Original {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53cc0d53e4428832119c6f90b021a25a4d91d7167d95374af1463dfec02be2f7 Read original UTF-8 text over the owner's retained transport.
pub fn read_original(root: &Path, o: &Original) -> Result<Vec<u8>, String> {
    let text: String =
        Session::open(root)?.query(json!({"operation":"read-original","original":o}))?;
    Ok(text.into_bytes())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e25faa1f3d3812aa0edf4910bcb340f2124f0dfd97c40c22b32d81b9dcba8155 Read device and inode numbers with the Unix metadata API.
pub fn identity(path: &Path) -> Result<String, String> {
    use std::os::unix::fs::MetadataExt;
    let meta = std::fs::metadata(path).map_err(|e| e.to_string())?;
    Ok(format!("{}:{}:directory", meta.dev(), meta.ino()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 900ad5e0a72f51d2b22ad3ae5b8afaab2c05fecca4185d6f43b189100dcaf091 Combine native pid, clock and atomic counter into a host scratch path.
pub fn unique_path(store: &Path) -> Result<PathBuf, String> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    Ok(store.join(format!(
        "attempt-{}-{now}-{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    )))
}
