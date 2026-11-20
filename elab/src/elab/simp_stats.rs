//! Lean's simp statistics (`Simp.Stats`, `Meta/Tactic/Simp/Types.lean`): the theorems a run used, in the order of
//! their first use, and the diagnostics counters `set_option diagnostics true` reports. Every simp entry point
//! takes the statistics so far and returns them extended, so that one tactic's several runs (`simpa`'s hypothesis
//! and goal) accumulate into one value.
use super::Elab;
use super::simp::SimpCtx;
use crate::core::Core;
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `Simp.Origin`: what a simp theorem came from. It identifies the theorem in the statistics and for
/// erasure. A declaration's phase (`post`) is kept for display (`↓` in `simp?`) and takes no part in its identity.
#[derive(Clone, Debug)]
pub enum Origin {
    /// A global declaration, used right to left when `inv`.
    Decl { name: Name, post: bool, inv: bool },
    /// A hypothesis or let-variable of the local context (the engine's variable).
    Fvar(u32),
    /// A term given to one `simp` call: the identifier `elabSimpArgs` made for it and the argument's syntax.
    Stx { id: Name, stx: Syntax },
    /// Anything else, named so as not to collide with the other kinds.
    Other(Name),
}

/// An origin's identity (Lean's `BEq Origin` and `Hashable Origin`): a declaration by name and direction, the others
/// by their key.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OriginId {
    Decl(Name, bool),
    Fvar(u32),
    Key(Name),
}

impl Origin {
    /// `.decl name` with Lean's defaults (`post := true`, `inv := false`).
    pub fn decl(name: Name) -> Origin {
        Origin::Decl { name, post: true, inv: false }
    }

    pub fn id(&self) -> OriginId {
        match *self {
            Origin::Decl { name, inv, .. } => OriginId::Decl(name, inv),
            Origin::Fvar(x) => OriginId::Fvar(x),
            Origin::Stx { id, .. } | Origin::Other(id) => OriginId::Key(id),
        }
    }

    /// Lean's `Origin.converse`: a declaration in the other direction.
    pub fn converse(&self) -> Option<Origin> {
        match *self {
            Origin::Decl { name, post, inv } => Some(Origin::Decl { name, post, inv: !inv }),
            _ => None,
        }
    }
}

/// Lean's `Simp.UsedSimps`: the origins used, each with the index of its first use. Persistent, so that a saved
/// copy is cheap.
#[derive(Clone, Default)]
pub struct UsedSimps {
    map: im::HashMap<OriginId, (u32, Origin)>,
}

impl UsedSimps {
    pub fn contains(&self, o: &Origin) -> bool {
        self.map.contains_key(&o.id())
    }

    /// `UsedSimps.insert`: a new origin gets the next index, a known one keeps its first.
    pub fn insert(&mut self, o: Origin) {
        let n = self.map.len() as u32;
        self.map.entry(o.id()).or_insert((n, o));
    }

    /// `UsedSimps.toArray`: the origins in the order of their first use.
    pub fn to_array(&self) -> Vec<Origin> {
        let mut v: Vec<&(u32, Origin)> = self.map.values().collect();
        v.sort_by_key(|e| e.0);
        v.into_iter().map(|e| e.1.clone()).collect()
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

/// Lean's `Simp.Diagnostics`, counted only when the `diagnostics` option is on.
#[derive(Clone, Default)]
pub struct SimpDiag {
    /// How often each theorem was used (`usedThmCounter`).
    pub used: im::HashMap<OriginId, (Origin, u32)>,
    /// How often each theorem was tried (`triedThmCounter`).
    pub tried: im::HashMap<OriginId, (Origin, u32)>,
    /// How often each congruence theorem was tried (`congrThmCounter`).
    pub congr: im::HashMap<Name, u32>,
}

fn count(m: &mut im::HashMap<OriginId, (Origin, u32)>, o: &Origin) {
    m.entry(o.id()).or_insert_with(|| (o.clone(), 0)).1 += 1;
}

/// Lean's `Simp.Stats`.
#[derive(Clone, Default)]
pub struct SimpStats {
    pub used: UsedSimps,
    pub diag: SimpDiag,
}

impl SimpCtx {
    /// `eraseTheorem o` on the run's theorems; whether `o` was not erased before.
    pub fn erase_origin(&mut self, o: &Origin) -> bool {
        match *o {
            Origin::Fvar(x) => self.erased_fvars.insert(x),
            Origin::Decl { name: n, .. } | Origin::Stx { id: n, .. } | Origin::Other(n) => self.erased.insert(n),
        }
    }

    /// Undo an `erase_origin` that returned `true`.
    pub fn unerase_origin(&mut self, o: &Origin) {
        match *o {
            Origin::Fvar(x) => self.erased_fvars.remove(&x),
            Origin::Decl { name: n, .. } | Origin::Stx { id: n, .. } | Origin::Other(n) => self.erased.remove(&n),
        };
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `recordSimpTheorem`: `o` counted as used and recorded among the used theorems; an equation theorem
    /// (`f.eq_1`) used left to right is recorded as its definition.
    pub(crate) fn record_simp_theorem(&mut self, ctx: &mut SimpCtx, o: Origin) {
        if self.m.opts().diagnostics {
            count(&mut ctx.stats.diag.used, &o);
        }
        let o = match o {
            Origin::Decl { name, post, inv: false } => match self.eqn_thm_owner.get(&name) {
                Some(&d) => Origin::Decl { name: d, post, inv: false },
                None => o,
            },
            o => o,
        };
        ctx.stats.used.insert(o);
    }

    /// Lean's `recordTriedSimpTheorem`.
    pub(crate) fn record_tried_simp_theorem(&mut self, ctx: &mut SimpCtx, o: &Origin) {
        if self.m.opts().diagnostics {
            count(&mut ctx.stats.diag.tried, o);
        }
    }

    /// Lean's `recordCongrTheorem`.
    pub(crate) fn record_congr_theorem(&mut self, ctx: &mut SimpCtx, n: Name) {
        if self.m.opts().diagnostics {
            *ctx.stats.diag.congr.entry(n).or_insert(0) += 1;
        }
    }

    /// Lean's `registerEqnThms`: `thms` are the equation theorems of `decl` (`eqnsExt`'s `mapInv`).
    pub(crate) fn register_eqn_thms(&mut self, decl: Name, thms: &[Name]) {
        for &t in thms {
            self.eqn_thm_owner.insert(t, decl);
        }
    }

    /// Lean's `isEqnThm?`: the definition whose registered equation theorem `n` is.
    pub(crate) fn is_eqn_thm(&self, n: Name) -> Option<Name> {
        self.eqn_thm_owner.get(&n).copied()
    }
}
