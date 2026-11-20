//! The file build's kernel process. Requests carry self-contained declarations, retaining metadata for readback.
//! The kernel environment survives requests; decoded elaborator terms live only for one request. Inductive
//! readback obtains container signatures from the caller, preserving its environment and binder names.
use super::Kernel;
use crate::build::write::Writer;
use crate::env::{Const, Env, Hints, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Part};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Serialize, Deserialize)]
enum Component { Str(String), Num(u64) }
type WireName = Vec<Component>;

fn name(st: &Store, n: Name) -> WireName {
    st.names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(st.names.sym_str(s).into()),
        Part::Num(n) => Component::Num(n),
    }).collect()
}

fn intern(st: &mut Store, n: WireName) -> Name {
    n.into_iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => st.names.str(p, &s),
        Component::Num(n) => st.names.num(p, n),
    })
}

fn lookup(st: &Store, n: WireName) -> Option<Name> {
    let mut parent = Name::ANON;
    for c in n {
        parent = match c {
            Component::Str(s) => st.names.find_str(parent, &s)?,
            Component::Num(n) => st.names.find(parent, Part::Num(n))?,
        };
    }
    Some(parent)
}

#[derive(Serialize, Deserialize)]
enum Request {
    /// The dependencies' modules, module `i` importing `imports[i]`: once, before any module.
    BaseModules(Vec<Vec<u32>>),
    /// A dependency's constant belongs to that base module: only its importers see it.
    BaseOwner(WireName, u32),
    /// Enter module `module` (the elaborator's index), whose direct imports are `imports`.
    BeginModule { module: u32, imports: Vec<u32> },
    CommitModule,
    RollbackModule,
    Check(Vec<u8>),
    Inductive(Vec<u8>),
    Query(Vec<u8>),
    Validate(Vec<u8>),
    Declared(WireName),
    Containers(Vec<u8>),
    Quit,
}

#[derive(Serialize, Deserialize)]
enum Response {
    /// A refusal's structured exception goes with its message.
    Done { result: Result<Vec<u8>, String>, report: Option<super::report::Report>, instructions: u64 },
    Containers(Vec<WireName>),
}

fn send<T: Serialize>(w: &mut impl Write, value: &T) -> Result<(), String> {
    bincode::serialize_into(&mut *w, value).map_err(|e| format!("kernel worker write: {e}"))?;
    w.flush().map_err(|e| format!("kernel worker flush: {e}"))
}

fn receive<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<T, String> {
    bincode::deserialize_from(r).map_err(|e| format!("kernel worker read: {e}"))
}

pub enum BuildKernel {
    Background(Worker),
    #[cfg(test)]
    Local(Kernel),
}

impl BuildKernel {
    pub fn start(path: &Path) -> Result<Self, String> {
        use std::os::unix::process::CommandExt;
        let parent = unsafe { libc::getpid() };
        let mut command = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        command.arg("kernel-worker").arg(path).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit());
        // The child stays in the caller's cgroup and cannot outlive the thread that owns its pipe.
        unsafe { command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 { return Err(std::io::Error::last_os_error()) }
            if libc::getppid() != parent { libc::_exit(1); }
            Ok(())
        }); }
        let mut child = command.spawn().map_err(|e| format!("start kernel worker: {e}"))?;
        let mut worker = Worker {
            output: BufReader::new(child.stdout.take().expect("piped stdout")),
            input: BufWriter::new(child.stdin.take().expect("piped stdin")), child, pending: None, deferred_failure: None,
            confirmed: FxHashSet::default(), unresolved: Vec::new(), report: None, module: None,
        };
        worker.read_done()??;
        Ok(Self::Background(worker))
    }

    pub fn check(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)?;
                w.finish()
            }
            #[cfg(test)]
            Self::Local(k) => k.check(st, cs),
        }
    }

    /// Check a tentative declaration batch without installing it. The enclosing command may restore
    /// its environment and retry with different declarations of the same names.
    pub fn validate(&mut self, st: &Store, env: &Env, pending: &[&Const], candidates: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.resolve(env);
                let mut batch = unchecked(pending, env, &w.confirmed);
                batch.extend_from_slice(candidates);
                w.request(&Request::Validate(Writer::transport(st, &batch)));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend_from_slice(candidates);
                validate(k, st, &batch)
            }
        }
    }

    /// Queue completed declarations while elaboration continues. `finish` is required before accepting the module.
    pub fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn finish(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.finish(),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<super::report::Report> {
        match self {
            Self::Background(w) => w.report.take(),
            #[cfg(test)]
            Self::Local(k) => k.take_report(),
        }
    }

    /// The dependencies' import graph, before the first module: module `i` imports `imports[i]`.
    pub fn base_modules(&mut self, imports: Vec<Vec<u32>>) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::BaseModules(imports));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// The dependency constant `n` belongs to base module `module`, before a module declares its own `n`.
    pub fn base_owner(&mut self, st: &Store, n: Name, module: u32) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::BaseOwner(name(st, n), module));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn begin_module(&mut self, module: u32, imports: Vec<u32>) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                assert!(w.module.is_none());
                w.request(&Request::BeginModule { module, imports });
                w.done()?;
                w.module = Some(Vec::new());
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn commit_module(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::CommitModule);
                w.done()?;
                w.module.take().expect("active module");
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn rollback_module(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                if w.module.is_none() { return Ok(()) }
                // A failed asynchronous check is discarded together with this speculative suffix.
                let _ = w.finish();
                w.deferred_failure = None;
                w.request(&Request::RollbackModule);
                w.done()?;
                for n in w.module.take().expect("active module") { w.confirmed.remove(&n); }
                w.unresolved.clear();
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn declared(&mut self, st: &Store, env: &Env, n: Name) -> bool {
        match self {
            Self::Background(w) => {
                let response = (|| {
                    w.finish()?;
                    w.request(&Request::Declared(name(st, n)));
                    w.done()
                })().expect("kernel process availability");
                if response == [1] { w.confirm(key(env, n)); true } else { false }
            }
            #[cfg(test)]
            Self::Local(k) => k.declared(st, n),
        }
    }

    pub fn inductive(&mut self, st: &mut Store, block: &[Const], env: &dyn Fn(Name) -> Option<Const>) -> Result<Vec<Const>, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::Inductive(Writer::transport(st, &block.iter().collect::<Vec<_>>())));
                let bytes = loop {
                    match receive(&mut w.output).expect("receive inductive reply from kernel worker") {
                        Response::Done { result, report, instructions } => {
                            crate::instr::set_background(instructions);
                            w.report = report;
                            break result?;
                        }
                        Response::Containers(names) => {
                            let mut cs = FxHashMap::default();
                            for n in names {
                                let Some(c) = lookup(st, n).and_then(env) else { continue };
                                let induct = match &c.kind {
                                    Kind::Induct { .. } => Some(c.name),
                                    Kind::Ctor { induct, .. } => Some(*induct),
                                    _ => None,
                                };
                                if let Some(root) = induct.and_then(env)
                                    && let Kind::Induct { all, .. } = &root.kind
                                {
                                    for t in all.iter().filter_map(|&n| env(n)) {
                                        if let Kind::Induct { ctors, .. } = &t.kind {
                                            for c in ctors.iter().filter_map(|&n| env(n)) { cs.insert(c.name, c); }
                                        }
                                        cs.insert(t.name, t);
                                    }
                                } else { cs.insert(c.name, c); }
                            }
                            let mut cs: Vec<_> = cs.values().collect();
                            cs.sort_unstable_by_key(|c| c.name);
                            w.request(&Request::Containers(Writer::transport(st, &cs)));
                        }
                    }
                };
                let old = std::mem::replace(st, Store::empty());
                let (new, mut out) = crate::ingest::read_module(old, &bytes);
                *st = new;
                // The kernel determines inductive flags and recursors. Original signatures retain all metadata.
                for c in &mut out {
                    if let Some(original) = block.iter().find(|o| o.name == c.name) {
                        let kind = c.kind.clone();
                        *c = original.clone();
                        if matches!(kind, Kind::Induct { .. }) { c.kind = kind; }
                    }
                }
                // Confirmed by position once the caller has added them.
                w.unresolved.extend(out.iter().map(|c| c.name));
                Ok(out)
            }
            #[cfg(test)]
            Self::Local(k) => k.inductive(st, block, env),
        }
    }

    pub(super) fn check_closed(&mut self, st: &mut Store, value: Expr, ty: Expr, params: &[Name], aux: &[Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                let query = Const { name: Name::ANON, lparams: params.to_vec(), ty, kind: Kind::Def { value, hints: Hints::Opaque }, unsafe_: false };
                let mut cs: Vec<_> = aux.iter().collect();
                cs.push(&query);
                w.request(&Request::Query(Writer::transport(st, &cs)));
                let result = w.done();
                result.map(|_| ())
            }
            #[cfg(test)]
            Self::Local(k) => k.check_closed(st, value, ty, params, aux),
        }
    }
}

pub struct Worker {
    child: Child,
    input: BufWriter<ChildStdin>,
    output: BufReader<ChildStdout>,
    pending: Option<Vec<Confirmed>>,
    deferred_failure: Option<String>,
    confirmed: FxHashSet<Confirmed>,
    /// Constants the kernel made (an inductive block) that the elaborator's environment does not have yet.
    unresolved: Vec<Name>,
    /// The structured exception of the last refusal.
    report: Option<super::report::Report>,
    /// What was confirmed since the module started, which a module rollback discards.
    module: Option<Vec<Confirmed>>,
}

/// A constant the kernel has: by its position in the elaborator's environment (modules that do not see each other
/// may each declare a constant of one name), by name while it is not there (a realization's).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Confirmed {
    At(usize),
    Named(Name),
}

fn key(env: &Env, n: Name) -> Confirmed {
    env.index_of(n).map_or(Confirmed::Named(n), Confirmed::At)
}

impl Worker {
    fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        self.finish()?;
        self.resolve(env);
        let cs = unchecked(cs, env, &self.confirmed);
        if cs.is_empty() { return Ok(()) }
        self.request(&Request::Check(Writer::transport(st, &cs)));
        self.pending = Some(cs.iter().map(|c| key(env, c.name)).collect());
        Ok(())
    }
    /// Confirm by position what the kernel made that the environment has now.
    fn resolve(&mut self, env: &Env) {
        let names = std::mem::take(&mut self.unresolved);
        for n in names {
            match env.index_of(n) {
                Some(i) => self.confirm(Confirmed::At(i)),
                None => self.unresolved.push(n),
            }
        }
    }
    // A transport failure loses the kernel environment. Panic in the active module or stand-in
    // so the build supervisor replays the checked prefix with a fresh kernel worker.
    fn request(&mut self, request: &Request) {
        send(&mut self.input, request).expect("send request to kernel worker");
    }

    fn done(&mut self) -> Result<Vec<u8>, String> {
        self.read_done().expect("receive reply from kernel worker")
    }

    /// The outer result covers the protocol. The inner result is the kernel's check.
    fn read_done(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        match receive(&mut self.output)? {
            Response::Done { result, report, instructions } => {
                crate::instr::set_background(instructions);
                self.report = report;
                Ok(result)
            }
            Response::Containers(_) => Err("unexpected kernel container request".into()),
        }
    }
    fn finish(&mut self) -> Result<(), String> {
        if let Some(error) = &self.deferred_failure { return Err(error.clone()); }
        let Some(names) = self.pending.take() else { return Ok(()) };
        if let Err(error) = self.done() {
            // Queries can catch this error, but the module that submitted the batch must still fail.
            if self.module.is_some() { self.deferred_failure = Some(error.clone()); }
            return Err(error);
        }
        for n in names { self.confirm(n); }
        Ok(())
    }
    fn confirm(&mut self, n: Confirmed) {
        if self.confirmed.insert(n) {
            if let Some(module) = &mut self.module { module.push(n); }
        }
    }
}

/// Keep unconfirmed declarations, retaining a whole inductive block when any of its members is needed by the
/// packet's binary encoding. A block already checked at its inductive command needs no second packet.
fn unchecked<'a>(cs: &[&'a Const], env: &Env, confirmed: &FxHashSet<Confirmed>) -> Vec<&'a Const> {
    let pending: Vec<_> = cs.iter().copied().filter(|c| !confirmed.contains(&key(env, c.name))).collect();
    if pending.iter().all(|c| !matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. })) {
        return pending;
    }
    let by_name: FxHashMap<_, _> = cs.iter().map(|&c| (c.name, c)).collect();
    let block = |c: &Const| match &c.kind {
        Kind::Induct { all, .. } | Kind::Rec { all, .. } => all.first().copied(),
        Kind::Ctor { induct, .. } => match by_name.get(induct).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.first().copied(),
            _ => Some(*induct),
        },
        _ => None,
    };
    let needed: FxHashSet<_> = pending.iter().filter_map(|c| block(c)).collect();
    cs.iter().copied().filter(|c| !confirmed.contains(&key(env, c.name)) || block(c).is_some_and(|b| needed.contains(&b))).collect()
}

impl Drop for Worker {
    fn drop(&mut self) {
        let mut shutdown = || -> Result<(), String> {
            if self.pending.is_some() { self.read_done()??; }
            send(&mut self.input, &Request::Quit)?;
            self.read_done()??;
            Ok(())
        };
        if std::thread::panicking() || shutdown().is_err() { let _ = self.child.kill(); }
        let _ = self.child.wait();
    }
}

fn decode(st: &mut Option<Store>, bytes: &[u8]) -> Vec<Const> {
    let (store, cs) = crate::ingest::read_module(st.take().expect("worker store"), bytes);
    *st = Some(store);
    cs
}

fn run(path: &Path, input: &mut impl Read, output: &mut impl Write) -> Result<(), String> {
    let start = crate::instr::count_with_threads();
    let mut kernel = Kernel::load(path, std::num::NonZeroUsize::MIN)?;
    // Retain declarations and handles beside the elaborator, without bootstrap value caches or freed pages.
    kernel.input.flush().map_err(|e| e.to_string())?;
    release_checking_memory(&mut kernel)?;
    send(output, &Response::Done { result: Ok(Vec::new()), report: None, instructions: crate::instr::count_with_threads() - start })?;
    requests(&mut kernel, input, output, start)?;
    drop(kernel);
    send(output, &Response::Done { result: Ok(Vec::new()), report: None, instructions: crate::instr::count_with_threads() - start })
}

fn requests(kernel: &mut Kernel, input: &mut impl Read, output: &mut impl Write, start: u64) -> Result<(), String> {
    let mut initial = Store::empty();
    // The decoder's zero level and empty level list survive request-local arena resets.
    initial.lv.checkpoint();
    let mut store = Some(initial);
    let mut module = ModuleTransaction(None);
    loop {
        let request = receive(input)?;
        if matches!(request, Request::Quit) { return Ok(()) }
        let result = match request {
            Request::BaseModules(imports) => kernel.input.base_modules(&imports).map(|()| Vec::new()).map_err(|e| e.to_string()),
            Request::BaseOwner(n, m) => {
                let st = store.as_mut().unwrap();
                let n = intern(st, n);
                let h = kernel.to.name(st, &mut kernel.input, n);
                kernel.input.base_owner(h, m).map(|()| Vec::new()).map_err(|e| e.to_string())
            }
            // A module the kernel cannot enter (an import clash) leaves no transaction behind.
            Request::BeginModule { module: m, imports } => module.begin(kernel).and_then(|()| {
                match kernel.input.enter_module(m, &imports) {
                    Ok(()) => Ok(Vec::new()),
                    Err(e) => {
                        module.rollback(kernel)?;
                        Err(e.to_string())
                    }
                }
            }),
            Request::CommitModule => module.commit(kernel).map(|()| Vec::new()),
            Request::RollbackModule => module.rollback(kernel).map(|()| Vec::new()),
            Request::Check(bytes) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                kernel.check(store.as_ref().unwrap(), &cs.iter().collect::<Vec<_>>()).map(|()| Vec::new())
            }
            Request::Validate(bytes) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                validate(kernel, store.as_ref().unwrap(), &cs.iter().collect::<Vec<_>>()).map(|()| Vec::new())
            }
            Request::Query(bytes) => {
                let mut cs = decode(&mut store, &bytes);
                drop(bytes);
                let query = cs.pop().ok_or("missing kernel query")?;
                let Kind::Def { value, .. } = query.kind else { return Err("invalid kernel query".into()) };
                kernel.check_closed(store.as_mut().unwrap(), value, query.ty, &query.lparams, &cs).map(|()| Vec::new())
            }
            Request::Declared(n) => {
                let st = store.as_mut().unwrap();
                let n = intern(st, n);
                Ok(vec![u8::from(kernel.declared(st, n))])
            }
            Request::Inductive(bytes) => {
                let block = decode(&mut store, &bytes);
                drop(bytes);
                let checked = kernel.check(store.as_ref().unwrap(), &block.iter().collect::<Vec<_>>());
                let result = checked.and_then(|()| {
                    let mut containers = FxHashMap::<Name, Option<Const>>::default();
                    loop {
                        let missing = std::cell::RefCell::new(FxHashSet::default());
                        let st = store.as_mut().unwrap();
                        let out = kernel.read_inductive(st, &block, &|n| match containers.get(&n) {
                            Some(c) => c.clone(),
                            None => { missing.borrow_mut().insert(n); None }
                        })?;
                        let missing = missing.into_inner();
                        if missing.is_empty() { return Ok(Writer::transport(st, &out.iter().collect::<Vec<_>>())) }
                        send(output, &Response::Containers(missing.iter().map(|&n| name(st, n)).collect()))?;
                        let Request::Containers(bytes) = receive(input)? else { return Err("expected kernel containers".into()) };
                        for n in missing { containers.insert(n, None); }
                        for c in decode(&mut store, &bytes) { containers.insert(c.name, Some(c)); }
                    }
                });
                result
            }
            _ => return Err("unexpected kernel request".into()),
        };
        let report = kernel.take_report().filter(|_| result.is_err());
        reset_request_terms(kernel, store.as_mut().unwrap());
        if kernel.input.take_large_checking_release() {
            collect_pages();
        }
        send(output, &Response::Done { result, report, instructions: crate::instr::count_with_threads() - start })?;
    }
}

struct ModuleCheckpoint {
    input: leap_kernel::parse::Checkpoint,
    memo: super::Checkpoint,
}

impl ModuleCheckpoint {
    fn new(kernel: &mut Kernel) -> Result<Self, String> {
        let input = kernel.input.checkpoint().map_err(|e| e.to_string())?;
        Ok(Self { input, memo: kernel.to.checkpoint() })
    }
}

fn validate(kernel: &mut Kernel, st: &Store, cs: &[&Const]) -> Result<(), String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.to.declare(st, &mut kernel.input, cs)
        .and_then(|()| kernel.input.flush().map_err(|e| e.to_string()));
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

/// The transaction of the module being built: its declarations are accepted together at its end, or discarded
/// before stock's stand-in replaces a failed build. Each request's own transactions (declarations accepted or refused
/// together, a query's temporary declarations) nest inside it.
struct ModuleTransaction(Option<ModuleCheckpoint>);

impl ModuleTransaction {
    fn begin(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        assert!(self.0.is_none(), "a module transaction is active");
        self.0 = Some(ModuleCheckpoint::new(kernel)?);
        Ok(())
    }
    fn commit(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        let checkpoint = self.0.take().expect("active module");
        kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| e.to_string())?;
        release_checking_memory(kernel)
    }
    fn rollback(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        let checkpoint = self.0.take().expect("active module");
        kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
        kernel.to.rollback(checkpoint.memo);
        release_checking_memory(kernel)
    }
}

fn release_checking_memory(kernel: &mut Kernel) -> Result<(), String> {
    kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
    let _ = kernel.input.take_large_checking_release();
    collect_pages();
    Ok(())
}

/// Return freed allocator pages after the checking thread has joined.
fn collect_pages() {
    unsafe extern "C" { fn mi_collect(force: bool); }
    unsafe { mi_collect(true); }
}

fn reset_request_terms(kernel: &mut Kernel, store: &mut Store) {
    kernel.to.reset();
    store.ex.rewind();
    store.ex.release_unused_pages();
    store.lv.rewind();
}

pub fn serve(path: &Path) {
    let result = run(path, &mut BufReader::new(std::io::stdin().lock()), &mut BufWriter::new(std::io::stdout().lock()));
    if let Err(e) = result { eprintln!("{e}"); std::process::exit(1); }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::BI;

    #[test]
    fn module_rollback_discards_checked_commands_before_a_standin() {
        let mut st = Store::empty();
        let prop = st.prop();
        let sort_level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(sort_level);
        let kept = Const { name: st.names.of("kept"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let pending = Const { name: st.names.of("pending"), ..kept.clone() };
        let standin = Const { ty: sort, ..pending.clone() };
        let bad = Const { name: st.names.of("bad"), kind: Kind::Thm { value: prop }, ..kept.clone() };
        let mut input = Vec::new();
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        for request in [Request::Check(packet(&kept)), Request::BeginModule { module: 1, imports: Vec::new() }, Request::Check(packet(&pending)),
            Request::Check(packet(&bad)), Request::RollbackModule,
            Request::Declared(name(&st, kept.name)), Request::Declared(name(&st, pending.name)), Request::Declared(name(&st, bad.name)),
            Request::BeginModule { module: 2, imports: Vec::new() }, Request::Check(packet(&standin)), Request::CommitModule,
            Request::Declared(name(&st, pending.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, false, true] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("module response") };
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![1], vec![0], vec![0]] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("declaration response") };
            assert_eq!(result.unwrap(), expected);
        }
        for _ in 0..3 {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("stand-in response") };
            result.unwrap();
        }
        let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("stand-in declaration") };
        assert_eq!(result.unwrap(), [1]);
        assert!(output.is_empty());
        assert_eq!(kernel.input.count, 2);
    }

    #[test]
    fn queries_discard_their_auxiliaries_and_a_module_rollback_discards_the_rest() {
        let mut st = Store::empty();
        let prop = st.prop();
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let aux = Const { name: st.names.of("aux"), ..prefix.clone() };
        let value = st.cnst(aux.name, &[]);
        let mut input = Vec::new();
        for request in [Request::BeginModule { module: 3, imports: Vec::new() }, Request::Check(Writer::transport(&st, &[&prefix])),
            Request::Query(Writer::transport(&st, &[&aux, &Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque }, ..prefix.clone() }])),
            Request::Query(Writer::transport(&st, &[&aux, &Const { name: Name::ANON, kind: Kind::Def { value: prop, hints: Hints::Opaque }, ..prefix.clone() }])),
            Request::Check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, suffix.name)),
            Request::Declared(name(&st, aux.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, false, true, true] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("query response") };
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![0], vec![0], vec![0]] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("declaration response") };
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count, 0);
    }

    #[test]
    fn a_refused_check_leaves_the_module_transaction_usable() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let bad = Const { name: st.names.of("bad"), kind: Kind::Thm { value: prop }, ..good.clone() };
        let mut input = Vec::new();
        for request in [Request::BeginModule { module: 4, imports: Vec::new() }, Request::Check(Writer::transport(&st, &[&bad])),
            Request::Check(Writer::transport(&st, &[&good])), Request::CommitModule,
            Request::Declared(name(&st, good.name)), Request::Declared(name(&st, bad.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, false, true, true] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("module response") };
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![1], vec![0]] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("declaration response") };
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn a_module_rollback_discards_inductive_blocks_and_the_declarations_around_them() {
        let mut st = Store::empty();
        let prop = st.prop();
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let block = Const { name: root, ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, ..prefix.clone() };
        let constructor = Const { name: ctor, ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [Request::BeginModule { module: 5, imports: Vec::new() }, Request::Check(Writer::transport(&st, &[&prefix])),
            Request::Inductive(Writer::transport(&st, &[&block, &constructor])),
            Request::Check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, root)),
            Request::Declared(name(&st, ctor)), Request::Declared(name(&st, suffix.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..5 {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("module response") };
            result.unwrap();
        }
        for expected in [vec![0], vec![0], vec![0], vec![0]] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("declaration response") };
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn request_universes_are_reclaimed_without_reusing_kernel_memos() {
        let mut source = Store::empty();
        let mut decoded = Store::empty();
        decoded.lv.checkpoint();
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        for i in 1..64 {
            let u = source.names.num(Name::ANON, i);
            let level = source.lv.param(u);
            let level = source.lv.succ(level);
            let ty = source.sort(level);
            let c = Const { name: source.names.num(Name::ANON, i + 64), lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false };
            let (store, cs) = crate::ingest::read_module(decoded, &Writer::transport(&source, &[&c]));
            decoded = store;
            kernel.check(&decoded, &cs.iter().collect::<Vec<_>>()).unwrap();
            reset_request_terms(&mut kernel, &mut decoded);
            assert_eq!(decoded.lv.len(), 1);
            assert_eq!(decoded.lv.list_len(), 1);
            assert!(kernel.declared(&decoded, cs[0].name));
        }
        assert_eq!(kernel.input.count, 63);
    }

    #[test]
    fn completed_inductive_blocks_are_not_resent_with_later_declarations() {
        let mut st = Store::empty();
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let instance = st.names.of("unit");
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let ty = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, ty,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..block.clone() };
        let value = Const { name: instance, ty, kind: Kind::Axiom, ..block.clone() };
        let cs = [&block, &constructor, &value];
        let env = Env::new(cs.iter().map(|c| (*c).clone()).collect());
        let confirmed = [key(&env, root), key(&env, ctor)].into_iter().collect();
        let pending = unchecked(&cs, &env, &confirmed);
        assert_eq!(pending.iter().map(|c| c.name).collect::<Vec<_>>(), [instance]);
        assert!(unchecked(&cs[..2], &env, &confirmed).is_empty());

        // An incomplete confirmation still has to transmit a decodable, whole inductive block.
        let partial = unchecked(&cs, &env, &[key(&env, root)].into_iter().collect());
        let (_, decoded) = crate::ingest::read_module(Store::empty(), &Writer::transport(&st, &partial));
        assert_eq!(decoded.len(), 3);
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        kernel.check(&st, &cs[..2]).unwrap();
        kernel.check(&st, &pending).unwrap();
        assert!(kernel.declared(&st, instance));
    }

    #[test]
    fn request_terms_are_reclaimed_and_declarations_checked_once() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = st.bvar(0);
        let y = st.bvar(1);
        let body = st.pi(Name::ANON, BI::Default, x, y);
        let ty = st.pi(Name::ANON, BI::Default, prop, body);
        let value = st.lam(Name::ANON, BI::Default, x, x);
        let value = st.lam(Name::ANON, BI::Default, prop, value);
        let good = Const { name: st.names.of("identity"), lparams: vec![], ty, kind: Kind::Thm { value }, unsafe_: false };
        let bad = Const { name: st.names.num(good.name, 17), kind: Kind::Thm { value: prop }, ..good.clone() };
        let other = Const { name: st.names.of("other"), ty: prop, kind: Kind::Axiom, ..good.clone() };
        let mut input = Vec::new();
        for c in [&good, &good, &bad, &other] { send(&mut input, &Request::Check(Writer::transport(&st, &[c]))).unwrap(); }
        for value in [value, prop] {
            let query = Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque }, ..good.clone() };
            send(&mut input, &Request::Query(Writer::transport(&st, &[&query]))).unwrap();
        }
        send(&mut input, &Request::Declared(name(&st, good.name))).unwrap();
        send(&mut input, &Request::Declared(name(&st, bad.name))).unwrap();
        send(&mut input, &Request::Quit).unwrap();
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, false, true, true, false] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("check response") };
            assert_eq!(result.is_ok(), success);
        }
        for expected in [vec![1], vec![0]] {
            let Response::Done { result, .. } = receive(&mut output).unwrap() else { panic!("declaration response") };
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count, 2);
    }
}
