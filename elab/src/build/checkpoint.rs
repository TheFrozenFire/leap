//! Immutable module results shared by the workers of a dependency build.
use super::driver::Cx;
use super::layout::Layout;
use crate::modules::Exported;
use crate::parse::state::{Import, Module};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{fs, path::{Path, PathBuf}, time::Duration};

pub(super) struct Stripe {
    dir: PathBuf,
    index: usize,
    count: usize,
    /// Restored modules and the instructions their ingest, kernel check and metadata took.
    restores: std::cell::Cell<[u64; 4]>,
}

#[derive(Serialize, Deserialize)]
struct Output {
    imports: Vec<Import>,
    parser: Value,
    visibility: Value,
    renames: Vec<(Value, Value)>,
    recursion: Value,
}

impl Stripe {
    pub(super) fn from_env() -> Option<Self> {
        let text = std::env::var("LEAP_BUILD_STRIPE").ok()?;
        let (index, count) = text.split_once('/').expect("stripe INDEX/COUNT");
        let index = index.parse().expect("stripe index");
        let count = count.parse().expect("stripe count");
        assert!(index < count, "stripe index must be below count");
        let dir = std::env::var_os("LEAP_BUILD_CHECKPOINTS").expect("shared module checkpoint directory").into();
        Some(Self { dir, index, count, restores: Default::default() })
    }

    /// The lane's plan: every selected module in build order (the imports it plans views and the meta layer for), and
    /// the scheduler that hands out the modules it builds or restores.
    pub(super) fn plan(&self, layout: &Layout, selected: &[bool], project: &Path) -> (Vec<usize>, Lane) {
        let order: Vec<usize> = (layout.deps..layout.names.len()).filter(|&k| selected[k]).collect();
        (order, Lane::new(self, layout, selected, project))
    }

    fn published(&self, k: usize) -> bool { self.dir.join(k.to_string()).join("status.json").is_file() }

    /// Claim module `k` for this lane: false when another lane has.
    fn claim(&self, k: usize) -> bool {
        match fs::OpenOptions::new().write(true).create_new(true).open(self.dir.join(format!("claim-{k}"))) {
            Ok(mut f) => { std::io::Write::write_all(&mut f, self.index.to_string().as_bytes()).expect("write module claim"); true }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(err) => panic!("claim module {k}: {err}"),
        }
    }

    fn claimed_by(&self, k: usize) -> Option<usize> {
        fs::read_to_string(self.dir.join(format!("claim-{k}"))).ok()?.trim().parse().ok()
    }

    pub(super) fn load(&self, k: usize, wait: bool) -> Option<Value> {
        loop {
            match fs::read(self.dir.join(k.to_string()).join("status.json")) {
                Ok(bytes) => return Some(serde_json::from_slice(&bytes).expect("checkpoint status")),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound && wait => {
                    std::thread::sleep(Duration::from_millis(50));
                }
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
                Err(err) => panic!("read module checkpoint: {err}"),
            }
        }
    }

    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str) -> bool {
        let dir = self.dir.join(k.to_string());
        let output: Output = serde_json::from_slice(&read(&dir, "output.json")).expect("module checkpoint");
        if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
            return false;
        }
        let t0 = crate::instr::count_with_workers();
        super::driver::enter_module(cx, module);
        let path = dir.join("module.entries");
        crate::elab::lean_meta::restore_module_entries(&mut cx.e, module, &path).expect("read module entries");
        let meta = &mut cx.e.m;
        let ms = meta.modules.as_ref().expect("the build's modules");
        let index = ms.current.expect("the module entered");
        let imports = ms.import_indices(index);
        let st = std::mem::replace(&mut meta.st, crate::env::Store::empty());
        let (st, consts, wf, structural) = crate::ingest::read_module_rec(st, index, &read(&dir, "module.bin"), FxHashMap::default());
        meta.st = st;
        for (n, mut w) in wf {
            w.ty = meta.st.persist(w.ty).expect("persist well-founded type");
            w.value = meta.st.persist(w.value).expect("persist well-founded value");
            meta.env.wf.insert(n, w);
        }
        for (n, mut s) in structural {
            s.ty = meta.st.persist(s.ty).expect("persist structural type");
            s.value = meta.st.persist(s.value).expect("persist structural value");
            meta.env.structural.insert(n, s);
        }
        let mut forms = FxHashMap::default();
        for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
            for n in output.visibility[key].as_array().into_iter().flatten() {
                forms.insert(crate::info::name(&mut meta.st.names, n), form);
            }
        }
        let first = meta.env.len();
        for c in consts {
            let form = forms.get(&c.name).copied().unwrap_or(Exported::AsIs);
            if !meta.adopt_const(&c, form) {
                meta.add_const(c, form);
            }
        }
        let t1 = crate::instr::count_with_workers();
        // The lane that built the module checked its proofs. The kernel never unfolds a theorem, so this lane's kernel
        // takes each theorem at its type.
        let stated: Vec<crate::env::Const> = meta.env.since(first).map(|c| match c.kind {
            crate::env::Kind::Thm { .. } => crate::env::Const { kind: crate::env::Kind::Axiom, ..c.clone() },
            _ => c.clone(),
        }).collect();
        let (mut checked, unsafe_defs): (Vec<_>, Vec<_>) = stated.iter().partition(|c| !c.unsafe_);
        checked.extend(unsafe_defs);
        let kernel = meta.kernel.as_mut().expect("checkpoint imports use the kernel");
        kernel.begin_module(index, imports).expect("enter checkpoint module in kernel");
        kernel.check(&meta.st, &meta.env, &checked).expect("check checkpoint module");
        let refusals = kernel.take_refusals();
        if !refusals.is_empty() {
            let refused: Vec<String> = refusals.iter().map(|r| {
                let name = r.name(&mut meta.st);
                format!("{}: {}", meta.st.names.display(name), r.message)
            }).collect();
            panic!("{module}: kernel refused {} checkpoint declarations:\n{}", refused.len(), refused.join("\n"));
        }
        kernel.commit_module().expect("commit checkpoint module");
        meta.kernel_pending.clear();
        let t2 = crate::instr::count_with_workers();
        cx.e.restore_recursion(&output.recursion);
        let meta = &mut cx.e.m;
        for line in std::str::from_utf8(&read(&dir, "module.jsonl")).expect("UTF-8 records").lines() {
            let record = crate::record::Record::from_json(&mut meta.st.names, &crate::json::J::parse(line)).expect("checkpoint record");
            meta.add_held_entry(&record);
        }
        crate::elab::lean_meta::drop_records(module);
        meta.entries_changed();
        let entries = output.parser.as_array().expect("parser entries").iter()
            .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
        cx.export.add(module.into(), Module { imports: output.imports, entries });
        cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
            (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
        }).collect());
        eprintln!("lane {}: {k} {module} restored at {:.3}", self.index, now());
        let [n, ingest, kernel, rest] = self.restores.get();
        self.restores.set([n + 1, ingest + (t1 - t0), kernel + (t2 - t1), rest + (crate::instr::count_with_workers() - t2)]);
        true
    }

    pub(super) fn report_restores(&self) {
        let [n, ingest, kernel, rest] = self.restores.get();
        let [ingest, kernel, rest] = [ingest, kernel, rest].map(|x| x as f64 / 1e9);
        eprintln!("checkpoint restores: {n} modules, ingest {ingest:.3} G, kernel {kernel:.3} G, metadata {rest:.3} G instructions");
    }

    pub(super) fn publish(&self, cx: &Cx, k: usize, module: &str, row: &Value, first: usize) {
        let staging = self.dir.join(format!(".{k}"));
        if staging.exists() { fs::remove_dir_all(&staging).expect("discard an incomplete checkpoint"); }
        fs::create_dir(&staging).expect("stage module checkpoint");
        if row["status"] == "built" {
            for (src, dst) in [("checkpoint.bin", "bin"), ("jsonl", "jsonl"), ("entries", "entries")] {
                let file = cx.out.join(format!("{module}.{src}"));
                fs::copy(file, staging.join(format!("module.{dst}"))).expect("copy module output");
            }
            let diff: Value = serde_json::from_slice(&fs::read(cx.out.join(format!("{module}.diff.json"))).unwrap()).unwrap();
            let meta = &cx.e.m;
            let names = &meta.st.names;
            let index = k as u32;
            let name = |n| crate::record::name_json(names, n);
            let renames = cx.renamed.get(&index).into_iter().flatten().map(|&(stock, ours)| (name(stock), name(ours))).collect();
            let exported = &cx.export.modules[module];
            let output = Output {
                imports: exported.imports.clone(),
                parser: super::equiv::parser_entries(names, exported),
                visibility: diff["visibility"].clone(),
                renames,
                recursion: cx.e.recursion_json(first),
            };
            fs::write(staging.join("output.json"), serde_json::to_vec(&output).unwrap()).expect("write module checkpoint");
        }
        fs::write(staging.join("status.json"), format!("{row}\n")).expect("write checkpoint status");
        fs::rename(staging, self.dir.join(k.to_string())).expect("publish module checkpoint");
        eprintln!("lane {}: {k} {module} published at {:.3}", self.index, now());
    }
}

/// One lane's share of a build with others: it claims the ready module with the longest remaining import path, then
/// restores the imports it lacks from their checkpoints and builds it. Lanes share nothing but the checkpoint directory.
pub(super) struct Lane {
    selected: Vec<bool>,
    /// Each module's source size plus its heaviest chain of importers'.
    priority: Vec<u64>,
    /// The modules this lane builds.
    pub(super) owned: Vec<bool>,
    /// The modules this lane holds or has queued, built or restored.
    local: Vec<bool>,
    queue: std::collections::VecDeque<usize>,
    deps: usize,
    imports: Vec<Vec<usize>>,
    /// Modules known published or claimed: both only ever become true.
    published: Vec<bool>,
    claimed: Vec<bool>,
    /// Wakes the lane when another lane claims or publishes a module.
    watch: Watch,
}

/// An inotify watch on the checkpoint directory for created claims and published modules.
struct Watch(std::os::fd::OwnedFd);

impl Watch {
    fn new(dir: &Path) -> Self {
        use std::os::{fd::FromRawFd, unix::ffi::OsStrExt};
        let fd = unsafe { libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC) };
        assert!(fd >= 0, "inotify_init1: {}", std::io::Error::last_os_error());
        let fd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd) };
        let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).expect("checkpoint directory path");
        let wd = unsafe { libc::inotify_add_watch(std::os::fd::AsRawFd::as_raw_fd(&fd), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO) };
        assert!(wd >= 0, "watch {}: {}", dir.display(), std::io::Error::last_os_error());
        Watch(fd)
    }

    /// Discard the events so far: the scan that follows sees their effects.
    fn drain(&self) {
        let mut buf = [0u8; 4096];
        while unsafe { libc::read(std::os::fd::AsRawFd::as_raw_fd(&self.0), buf.as_mut_ptr().cast(), buf.len()) } > 0 {}
    }

    /// Block until an event arrives after the last drain.
    fn wait(&self) {
        let mut pfd = libc::pollfd { fd: std::os::fd::AsRawFd::as_raw_fd(&self.0), events: libc::POLLIN, revents: 0 };
        while unsafe { libc::poll(&mut pfd, 1, -1) } < 0 {
            let err = std::io::Error::last_os_error();
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "poll checkpoint watch: {err}");
        }
    }
}

impl Lane {
    fn new(stripe: &Stripe, layout: &Layout, selected: &[bool], project: &Path) -> Self {
        let n = layout.names.len();
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let mut importers = vec![Vec::new(); n];
        for k in layout.deps..n {
            if selected[k] { for &j in &imports[k] { importers[j].push(k); } }
        }
        let mut priority = vec![0u64; n];
        for k in (layout.deps..n).rev() {
            if !selected[k] { continue; }
            let source = project.join(layout.names[k].replace('.', "/")).with_extension("lean");
            let weight = fs::metadata(&source).map_or(1, |m| m.len().max(1));
            priority[k] = weight + importers[k].iter().map(|&d| priority[d]).max().unwrap_or(0);
        }
        let mut lane = Lane { selected: selected.to_vec(), priority, owned: vec![false; n], local: vec![false; n],
            queue: Default::default(), deps: layout.deps, imports, published: vec![false; n], claimed: vec![false; n],
            watch: Watch::new(&stripe.dir) };
        // A restarted lane takes back the modules it claimed and has not published.
        for k in layout.deps..n {
            if selected[k] && !stripe.published(k) && stripe.claimed_by(k) == Some(stripe.index) { lane.enqueue(k); }
        }
        lane
    }

    /// Queue `k` to build after the imports this lane does not hold yet, in build order.
    fn enqueue(&mut self, k: usize) {
        let mut need = Vec::new();
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if self.local[j] { continue; }
            self.local[j] = true;
            need.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        need.sort_unstable();
        self.queue.extend(need);
        self.owned[k] = true;
        self.local[k] = true;
        self.queue.push_back(k);
    }

    /// The next module to restore or build, waiting for other lanes' checkpoints; none once every module is published.
    pub(super) fn next(&mut self, stripe: &Stripe) -> Option<usize> {
        loop {
            if let Some(k) = self.queue.pop_front() {
                eprintln!("lane {}: {k} begins at {:.3}", stripe.index, now());
                return Some(k);
            }
            self.watch.drain();
            let mut best: Option<usize> = None;
            let mut unfinished = false;
            for k in self.deps..self.selected.len() {
                if !self.selected[k] || self.local[k] || self.is_published(stripe, k) { continue; }
                unfinished = true;
                if self.is_claimed(stripe, k) || !(0..self.imports[k].len()).all(|i| { let j = self.imports[k][i]; self.is_published(stripe, j) }) { continue; }
                if best.is_none_or(|b| self.priority[k] > self.priority[b]) { best = Some(k); }
            }
            match best {
                Some(k) if stripe.claim(k) => self.enqueue(k),
                Some(k) => self.claimed[k] = true,
                None if unfinished => self.watch.wait(),
                None => return None,
            }
        }
    }

    fn is_published(&mut self, stripe: &Stripe, k: usize) -> bool {
        self.published[k] = self.published[k] || stripe.published(k);
        self.published[k]
    }

    fn is_claimed(&mut self, stripe: &Stripe, k: usize) -> bool {
        self.claimed[k] = self.claimed[k] || stripe.claimed_by(k).is_some();
        self.claimed[k]
    }
}

fn read(dir: &Path, file: &str) -> Vec<u8> {
    fs::read(dir.join(file)).unwrap_or_else(|err| panic!("{}/{file}: {err}", dir.display()))
}

fn now() -> f64 { std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("clock").as_secs_f64() }
