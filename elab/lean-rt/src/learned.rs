//! What a forked process learns about its functions, for the process it was forked from to take before it forks the
//! next: the declarations it added (by the host's resolution) and the functions it prepared code for. A build's zygote
//! forks a process per module; each one's first calls resolve declarations and prepare code that every later process
//! would repeat. The zygote takes what its processes learned ([`Rt::absorb`]) between forks, so that the processes it
//! forks after inherit it: declarations in memory the zygote maps too (an image or an artifact's region, which the
//! host's `inherited` test names), and prepared code for every function the zygote has the declaration of.
use crate::interp::{Host, Kind, Rt};
use crate::native::{decode_name_temp, encode_name};
use crate::obj::*;

pub(crate) struct Learning {
    /// Whether each function had prepared code at the fork.
    coded: Vec<bool>,
    /// The declarations added since the fork, with their functions.
    decls: Vec<(u32, O)>,
}

/// A function a process learned: its encoded name, and the address of the declaration it added (0 for none).
pub type Learned = (Vec<u8>, usize);

impl<H: Host> Rt<H> {
    /// Start recording what this process learns: call right after the fork.
    pub fn begin_learning(&mut self) {
        let coded = self.fns.iter().map(|f| f.code.is_some()).collect();
        self.learning = Some(Box::new(Learning { coded, decls: Vec::new() }));
    }

    /// A declaration added: kept while learning.
    pub(crate) fn learn_decl(&mut self, f: u32, d: O) {
        if let Some(l) = &mut self.learning { l.decls.push((f, d)); }
    }

    /// What this process learned since [`Rt::begin_learning`]: the declarations it added, each with its address, and
    /// the functions it prepared code for that had none at the fork (address 0).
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
            if fun.code.is_some() && !l.coded.get(f).copied().unwrap_or(false) && self.preparable(f as u32) && seen.insert(f as u32) {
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
    /// mapped before the fork, so the same object there) whose name is the one learned, and prepare the code of each
    /// function with a declaration and no code yet. Returns the declarations added and the functions prepared.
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
            if self.fns[f as usize].code.is_none() && self.preparable(f) {
                self.code_of(f);
                prepared += 1;
            }
        }
        self.refuse_signature_errors();
        (added, prepared)
    }
}
