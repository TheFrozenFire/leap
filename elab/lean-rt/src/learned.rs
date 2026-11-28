//! What a forked process learns about its functions, for the process it was forked from to take before it forks the
//! next: the declarations it added (by the host's resolution) and the functions it prepared code for. A build's zygote
//! forks a process per module; each one's first calls resolve declarations and prepare code that every later process
//! would repeat. The zygote takes what its processes learned ([`Rt::absorb`]) between forks, so that the processes it
//! forks after inherit it: declarations in a file the zygote mapped (an image or an artifact's region, which the
//! host's `inherited` test checks), prepared code for every function the zygote has the declaration of, and the decoded
//! signatures of the functions they called, whose lazy decoding would otherwise write the directory page they share,
//! and the values of the constants they computed, which every process would compute again into its entry table.
use crate::interp::{Host, Kind, Rt};
use crate::native::{decode_name_temp, encode_name};
use crate::obj::*;

pub(crate) struct Learning {
    /// Whether each function had prepared code at the fork.
    coded: Vec<bool>,
    /// Whether each function's signature was decoded at the fork.
    decoded: Vec<bool>,
    /// Whether each function's value was computed at the fork.
    computed: Vec<bool>,
    /// The declarations added since the fork, with their functions.
    decls: Vec<(u32, O)>,
}

/// A function a process learned: its encoded name, and the address of the declaration it added (0 for none).
pub type Learned = (Vec<u8>, usize);

impl<H: Host> Rt<H> {
    /// Start recording what this process learns: call right after the fork.
    pub fn begin_learning(&mut self) {
        let coded = self.fns.iter().map(|f| f.code.is_some()).collect();
        let decoded = self.fns.iter().map(|f| f.head.as_ref().is_some_and(|h| h.is_decoded())).collect();
        let computed = (0..self.fns.len() as u32).map(|f| self.is_constant(f)).collect();
        self.learning = Some(Box::new(Learning { coded, decoded, computed, decls: Vec::new() }));
    }

    /// A declaration added: kept while learning.
    pub(crate) fn learn_decl(&mut self, f: u32, d: O) {
        if let Some(l) = &mut self.learning { l.decls.push((f, d)); }
    }

    /// What this process learned since [`Rt::begin_learning`]: the declarations it added, each with its address, and
    /// the functions it prepared code for that had none at the fork, those whose signatures it decoded and the constants
    /// it computed (address 0).
    pub fn learned(&self) -> Vec<Learned> {
        let Some(l) = &self.learning else { return Vec::new() };
        let mut seen = rustc_hash::FxHashSet::default();
        let mut out = Vec::new();
        for &(f, d) in &l.decls {
            if seen.insert(f) {
                out.push((encode_name(self.fns[f as usize].name), d as usize));
            }
        }
        for (f, fun) in self.fns.iter().enumerate() {
            let coded = fun.code.is_some() && !l.coded.get(f).copied().unwrap_or(false) && self.preparable(f as u32);
            let decoded = fun.head.as_ref().is_some_and(|h| h.is_decoded()) && !l.decoded.get(f).copied().unwrap_or(false);
            let computed = self.is_constant(f as u32) && !l.computed.get(f).copied().unwrap_or(false);
            if (coded || decoded || computed) && seen.insert(f as u32) {
                out.push((encode_name(fun.name), 0));
            }
        }
        out
    }

    /// A function whose code [`Rt::absorb`] prepares: one run from its IR declaration.
    fn preparable(&self, f: u32) -> bool {
        let fun = &self.fns[f as usize];
        matches!(fun.kind, Kind::Ir) && !fun.host && fun.native.is_none() && fun.head.is_some()
    }

    /// Take what forked processes learned: add each declaration at an address `inherited` passes (memory this process
    /// mapped before the fork, so the same object there) whose name is the one learned, decode each function's
    /// signature, prepare the code of each function with a declaration and no code yet, and compute each constant
    /// without an initializer (as stock's module initialization computes them all): one that fails is left to the
    /// processes, as before. Returns the declarations added and the functions prepared.
    pub fn absorb(&mut self, learned: &[Learned], inherited: &mut dyn FnMut(O) -> bool) -> (usize, usize) {
        let (mut added, mut prepared) = (0, 0);
        for (name, addr) in learned {
            let d = *addr as O;
            let f = if *addr != 0 && inherited(d) && unsafe { tag(d) <= 1 && crate::native::encoded_is(name.as_ptr(), ctor_get(d, 0)) } {
                let f = self.fun_id(unsafe { ctor_get(d, 0) });
                if self.fns[f as usize].head.is_none() {
                    self.add_decl(d);
                    added += 1;
                }
                f
            } else {
                let n = unsafe { decode_name_temp(name.as_ptr()) };
                let f = self.find(n);
                dec(n);
                let Some(f) = f else { continue };
                f
            };
            // Decode the signature (`Head`'s `Deref`) here, before the fork, rather than in each process.
            if let Some(h) = &self.fns[f as usize].head { let _: &crate::ir::DeclHead = h; }
            if self.fns[f as usize].code.is_none() && self.preparable(f) {
                self.code_of(f);
                prepared += 1;
            }
            if self.computable(f) {
                // A constant's value is persistent, or shared with a reference for each use.
                if let Ok(v) = self.constant(f) { self.release_constant_use(f, v); }
            }
        }
        self.refuse_signature_errors();
        (added, prepared)
    }
}
