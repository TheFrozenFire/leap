//! What a forked process learns about its functions, for the process it was forked from to take before it forks the
//! next: the declarations it added (by the host's resolution) and the functions it prepared code for. A build's zygote
//! forks a process per module; each one's first calls resolve declarations and prepare code that every later process
//! would repeat. The zygote takes what its processes learned ([`Rt::absorb`]) between forks, so that the processes it
//! forks after inherit it: declarations in a file the zygote mapped (an image or an artifact's region, which the
//! host's `inherited` test checks), prepared code for every function the zygote has the declaration of, and the decoded
//! signatures of the functions they called, whose lazy decoding would otherwise write the directory page they share,
//! and the values of the constants they computed, which every process would compute again into its entry table.
//! It also takes the slots of native code they resolved to imported functions ([`Rt::absorb_slots`]), which the
//! processes forked after would resolve again, writing the tables they share. A learning process saves neither its
//! prepared code nor its resolved slots for later runs: the zygote, which holds them all, saves them once.
use crate::interp::{Host, Kind, Rt};
use crate::native::{decode_name_obj, encode_name};
use crate::obj::Ref;
use crate::views::{IrDecl, IrDeclView};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// What a process did since the fork, recorded as it happens: no step of learning visits every function.
#[derive(Default)]
pub(crate) struct Learning {
    /// The functions it prepared code for.
    coded: Vec<u32>,
    /// The constants whose values it computed.
    computed: Vec<u32>,
    /// The declarations it added, with their functions and object addresses.
    decls: Vec<(u32, usize)>,
    /// The slots resolved before the fork: those after are its own ([`Rt::learned_slots`]).
    pub(crate) slots_at_fork: usize,
}

/// Whether this process is learning ([`Rt::begin_learning`]): signatures decoded since are recorded in [`DECODED`].
static LEARNING: AtomicBool = AtomicBool::new(false);
/// The encoded names of declarations whose signatures a learning process decoded, on any thread.
static DECODED: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());

/// A signature decoded from declaration `decl` (`Head`'s first `Deref`): recorded while learning.
pub(crate) fn note_decoded(decl: Ref<'_, IrDecl>) {
    if LEARNING.load(Ordering::Relaxed) {
        let name = match decl.view() {
            IrDeclView::Fdecl(x) => x.f(),
            IrDeclView::Extern(x) => x.f(),
        };
        DECODED.lock().unwrap().push(encode_name(name));
    }
}

/// A function a process learned: its encoded name, the address of the declaration it added (0 for none), and whether
/// it computed the function's value (a constant).
pub type Learned = (Vec<u8>, usize, bool);

impl<H: Host> Rt<H> {
    /// Start recording what this process learns: call right after the fork.
    pub fn begin_learning(&mut self) {
        self.inherit_names();
        self.learning = Some(Box::new(Learning { slots_at_fork: self.resolved_count(), ..Learning::default() }));
        DECODED.lock().unwrap().clear();
        LEARNING.store(true, Ordering::Relaxed);
    }

    /// Whether this process is learning: it hands what it learns to its zygote rather than saving it.
    pub fn is_learning(&self) -> bool {
        self.learning.is_some()
    }

    /// A declaration added: kept while learning.
    pub(crate) fn learn_decl(&mut self, f: u32, addr: usize) {
        if let Some(l) = &mut self.learning { l.decls.push((f, addr)); }
    }

    /// Code prepared for function `f`: kept while learning.
    pub(crate) fn learn_code(&mut self, f: u32) {
        if let Some(l) = &mut self.learning { l.coded.push(f); }
    }

    /// The value of constant `f` computed: kept while learning.
    pub(crate) fn learn_constant(&mut self, f: u32) {
        if let Some(l) = &mut self.learning { l.computed.push(f); }
    }

    /// What this process learned since [`Rt::begin_learning`]: the declarations it added, each with its address, and
    /// the functions it prepared code for that had none at the fork, those whose signatures it decoded and the constants
    /// it computed (address 0).
    pub fn learned(&self) -> Vec<Learned> {
        let Some(l) = &self.learning else { return Vec::new() };
        let computed: rustc_hash::FxHashSet<u32> = l.computed.iter().copied().collect();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut out = Vec::new();
        for &(f, d) in &l.decls {
            let name = encode_name(self.fns[f as usize].name);
            if seen.insert(name.clone()) { out.push((name, d, computed.contains(&f))); }
        }
        for &f in l.coded.iter().filter(|&&f| self.preparable(f)).chain(&l.computed) {
            let name = encode_name(self.fns[f as usize].name);
            if seen.insert(name.clone()) { out.push((name, 0, computed.contains(&f))); }
        }
        let decoded = std::mem::take(&mut *DECODED.lock().unwrap());
        for name in decoded {
            if seen.insert(name.clone()) { out.push((name, 0, false)); }
        }
        out
    }

    /// A function whose code [`Rt::absorb`] prepares: one run from its IR declaration.
    fn preparable(&self, f: u32) -> bool {
        let fun = &self.fns[f as usize];
        matches!(fun.kind, Kind::Ir) && !fun.host && fun.native.is_none() && fun.head.is_some()
    }

    /// Take what forked processes learned: add each declaration at the address a process kept (in an image or build
    /// region it inherited from this one at its fork, so the same object here: this process never unmaps either) whose
    /// name is the one learned, decode each function's
    /// signature, prepare the code of each function with a declaration and no code yet, and compute each constant
    /// without an initializer that a process computed: one that fails is left to the processes, as before. A constant
    /// no process computed stays uncomputed, as Lean's interpreter computes a constant at its first use: a closed term
    /// of a function never called may not terminate. Returns the declarations added and the functions prepared.
    pub fn absorb(&mut self, learned: &[Learned]) -> (usize, usize) {
        self.absorb_with(learned, |_, _| None)
    }

    /// Like [`Rt::absorb`], but for rows with `addr == 0` whose declaration is not yet installed, asks
    /// `resolve_missing` to look up a unique settled build module's IR declaration in the zygote so forked lanes
    /// inherit its decoded signature and prepared bytecode instead of re-mapping and preparing it per lane.
    /// Build-module 0-arg constants are never evaluated eagerly in the zygote (avoiding premature `[init]` runs).
    pub fn absorb_with(
        &mut self,
        learned: &[Learned],
        mut resolve_missing: impl FnMut(&mut Self, Ref<'_, crate::views::Name>) -> Option<(Ref<'static, IrDecl>, u32)>,
    ) -> (usize, usize) {
        let (mut added, mut prepared) = (0, 0);
        for (name, addr, computed) in learned {
            let f = if *addr != 0
                // SAFETY: `save_learned` keeps only addresses in images or build regions inherited from this process at fork.
                && let Ok(decl) = unsafe { Ref::from_word(*addr as u64) }.downcast::<IrDecl>()
                && let decl_name = match decl.view() { IrDeclView::Fdecl(x) => x.f(), IrDeclView::Extern(x) => x.f() }
                && crate::native::encoded_is(name, decl_name)
            {
                let f = self.fun_id_of(decl_name);
                if self.fns[f as usize].head.is_none() {
                    self.add_ir_decl(decl);
                    added += 1;
                }
                f
            } else {
                let name_obj = decode_name_obj(name);
                if let Some(f) = self.find_name(name_obj.borrow()) {
                    let fun = &self.fns[f as usize];
                    if fun.head.is_some() || fun.native.is_some() || fun.host {
                        f
                    } else {
                        let key = name_hash(name);
                        if self.seen_build_ir.insert(key) {
                            continue;
                        }
                        if let Some((decl, owner)) = resolve_missing(self, name_obj.borrow()) {
                            self.seen_build_ir.remove(&key);
                            self.add_ir_decl(decl);
                            self.absorbed_build_fns.insert(f, owner);
                            added += 1;
                            f
                        } else {
                            continue;
                        }
                    }
                } else {
                    let key = name_hash(name);
                    if self.seen_build_ir.insert(key) {
                        continue;
                    }
                    if let Some((decl, owner)) = resolve_missing(self, name_obj.borrow()) {
                        self.seen_build_ir.remove(&key);
                        let decl_name = match decl.view() { IrDeclView::Fdecl(x) => x.f(), IrDeclView::Extern(x) => x.f() };
                        let f = self.fun_id_of(decl_name);
                        if self.fns[f as usize].head.is_none() {
                            self.add_ir_decl(decl);
                            self.absorbed_build_fns.insert(f, owner);
                            added += 1;
                        }
                        f
                    } else {
                        continue;
                    }
                }
            };
            // Decode the signature (`Head`'s `Deref`) here, before the fork, rather than in each process.
            if let Some(h) = &self.fns[f as usize].head { let _: &crate::ir::DeclHead = h; }
            if self.fns[f as usize].code.is_none() && self.preparable(f) {
                self.code_of(f);
                prepared += 1;
            }
            if *computed && !self.absorbed_build_fns.contains_key(&f) && self.computable(f) {
                // A constant's value is persistent, or shared with a reference for each use.
                if let Ok(v) = self.constant(f) { self.release_constant_use(f, v); }
            }
        }
        self.refuse_signature_errors();
        (added, prepared)
    }

    pub fn has_absorbed_build_fns(&self) -> bool {
        !self.absorbed_build_fns.is_empty()
    }

    /// Evict a previously absorbed build-module IR declaration when a second settled module defines the same name.
    pub fn clear_absorbed_ir(&mut self, name: &str) {
        if let Some(f) = self.find_str(name)
            && self.absorbed_build_fns.remove(&f).is_some()
        {
            self.evict_absorbed_fn(f);
        }
    }

    /// In a forked lane, evict any zygote-absorbed build-module IR whose owning module is not transitively imported
    /// by the lane's module, keeping import visibility exact without touching COW pages for imported functions.
    pub fn retain_absorbed_ir_owners(&mut self, mut keep_owner: impl FnMut(u32) -> bool) {
        if self.absorbed_build_fns.is_empty() {
            return;
        }
        let drop_ids: Vec<u32> = self.absorbed_build_fns.iter()
            .filter_map(|(&f, &owner)| (!keep_owner(owner)).then_some(f))
            .collect();
        for f in drop_ids {
            self.absorbed_build_fns.remove(&f);
            self.evict_absorbed_fn(f);
        }
    }
}

fn name_hash(name: &[u8]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    name.hash(&mut h);
    h.finish()
}
