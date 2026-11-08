//! Definitions from elaborated bodies to kernel constants (Lean's `Elab/PreDefinition`): `addPreDefinitions`
//! splits a command's pre-definitions into cliques of mutual recursion and adds each clique as Lean does.
use super::decl::{AuxDecl, DeclKind, Elaborated};
use super::Elab;
use crate::core::Core;
use crate::env::Hints;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

pub mod dev;
mod fixed_params;
mod matcher_app;
mod pprod;
mod structural;
mod util;

pub use matcher_app::MatcherApp;

/// The modifiers of a definition that decide how it is added (Lean's `Modifiers`).
#[derive(Clone, Debug, Default)]
pub struct Modifiers {
    pub noncomputable: bool,
    pub unsafe_: bool,
    pub partial: bool,
    /// The attribute instances, as written.
    pub attrs: Vec<Syntax>,
}

/// A `termination_by` clause (Lean's `TerminationBy`).
#[derive(Clone, Debug)]
pub struct TerminationBy {
    pub ref_: Syntax,
    pub structural: bool,
    /// The variables bound before `=>`.
    pub vars: Vec<Syntax>,
    pub body: Syntax,
}

/// The termination hints of a definition (Lean's `TerminationHints`).
#[derive(Clone, Debug)]
pub struct TerminationHints {
    pub ref_: Syntax,
    /// `termination_by?`.
    pub by_q: Option<Syntax>,
    pub by: Option<TerminationBy>,
    /// `partial_fixpoint`, `inductive_fixpoint` or `coinductive_fixpoint`.
    pub partial_fixpoint: Option<Syntax>,
    pub decreasing_by: Option<Syntax>,
    /// The number of parameters after the `:`.
    pub extra_params: usize,
}

impl TerminationHints {
    pub fn none() -> TerminationHints {
        TerminationHints { ref_: Syntax::missing(), by_q: None, by: None, partial_fixpoint: None, decreasing_by: None, extra_params: 0 }
    }
    pub fn is_none(&self) -> bool {
        self.by_q.is_none() && self.by.is_none() && self.partial_fixpoint.is_none() && self.decreasing_by.is_none()
    }
}

/// A definition whose value may refer to itself and to the other definitions of its command as constants
/// (Lean's `PreDefinition`).
#[derive(Clone, Debug)]
pub struct PreDef {
    pub ref_: Syntax,
    pub kind: DeclKind,
    pub lparams: Vec<Name>,
    pub modifiers: Modifiers,
    pub name: Name,
    pub binders: Syntax,
    pub num_section_vars: usize,
    pub ty: Expr,
    pub value: Expr,
    pub termination: TerminationHints,
}

impl<C: Core> Elab<C> {
    /// Lean's `addPreDefinitions`: add the definitions of a command, clique by clique in dependency order. Every
    /// constant made goes through `add_aux_decl` except the declaration being elaborated (`decl_name`), which is
    /// returned.
    pub fn add_pre_definitions(&mut self, preds: Vec<PreDef>) -> R<Elaborated> {
        let target = self.decl_name;
        let mut preds = preds;
        for p in preds.iter_mut() {
            p.ty = self.m.instantiate_mvars(p.ty);
            p.value = self.m.instantiate_mvars(p.value);
            if self.m.st_ref().ex.has_any_mvar(p.ty) || self.m.st_ref().ex.has_any_mvar(p.value) {
                return err(format!("declaration {} has unassigned metavariables", self.m.st_ref().names.display(p.name)));
            }
        }
        let preds = self.beta_reduce_let_rec_apps(preds);
        let mut out = None;
        for clique in self.partition_pre_defs(&preds) {
            let clique: Vec<PreDef> = clique.into_iter().map(|i| preds[i].clone()).collect();
            if clique.len() == 1 && !self.mentions_any(clique[0].value, &[clique[0].name]) {
                let p = clique.into_iter().next().unwrap();
                if !p.termination.is_none() {
                    return err(format!("unused termination hints, function {} is not recursive", self.m.st_ref().names.display(p.name)));
                }
                if let Some(e) = self.add_non_rec(p, target, &[])? {
                    out = Some(e);
                }
            } else if clique.iter().any(|p| p.modifiers.unsafe_) {
                return err("unsafe recursive definitions are not supported");
            } else if clique.iter().any(|p| p.modifiers.partial) {
                return err("partial definitions are not supported");
            } else if clique.iter().all(|p| p.termination.is_none()) {
                // Lean tries structural recursion, then well-founded recursion.
                let (non_rec, heights) = self.structural_non_rec(&clique)?;
                for p in non_rec {
                    if let Some(e) = self.add_non_rec(p, target, &heights)? {
                        out = Some(e);
                    }
                }
            } else {
                return err("termination hints are not supported");
            }
        }
        match out {
            Some(e) => Ok(e),
            None => err(format!("the command does not define {}", self.m.st_ref().names.display(target))),
        }
    }

    /// Lean's `addNonRec` (no code generation): the target is returned, any other definition becomes an auxiliary
    /// declaration. `heights` overrides the definitional height of constants (`setDefHeightOverride`).
    fn add_non_rec(&mut self, p: PreDef, target: Name, heights: &[(Name, u32)]) -> R<Option<Elaborated>> {
        let thm = match p.kind {
            DeclKind::Theorem => true,
            DeclKind::Instance => self.m.is_prop(p.ty),
            DeclKind::Def | DeclKind::Abbrev => false,
        };
        if p.name == target {
            return Ok(Some(Elaborated { lparams: p.lparams, ty: p.ty, value: p.value, kind: p.kind }));
        }
        let hints = if thm {
            None
        } else if p.kind == DeclKind::Abbrev {
            Some(Hints::Abbrev)
        } else {
            Some(Hints::Regular(self.max_height_with(p.value, heights) + 1))
        };
        self.add_aux_decl(AuxDecl { name: p.name, lparams: p.lparams, ty: p.ty, value: p.value, hints }, None, None);
        Ok(None)
    }

    /// Lean's `betaReduceLetRecApps`: `(fun ..) d` where every argument is an application of a definition of the
    /// command is beta-reduced, so that `let rec` closures disappear before recursion is eliminated.
    fn beta_reduce_let_rec_apps(&mut self, mut preds: Vec<PreDef>) -> Vec<PreDef> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        for p in preds.iter_mut() {
            if !self.mentions_any(p.value, &names) {
                continue;
            }
            p.value = self.m.st().replace(p.value, &mut |st, e, _| {
                let (f, args) = st.app_args(e);
                if args.is_empty() || !matches!(st.get(f), E::Lam(..)) {
                    return None;
                }
                let all = args.iter().all(|&a| st.const_name(st.app_fn(a)).is_some_and(|c| names.contains(&c)));
                if !all {
                    return None;
                }
                // Lean revisits the reduct (`.visit`).
                let r = st.head_beta(e);
                Some(beta_visit(st, r, &names))
            });
        }
        preds
    }

    /// Whether `e` mentions one of the constants `names`.
    fn mentions_any(&self, e: Expr, names: &[Name]) -> bool {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(c, _) if names.contains(&c) => return true,
                E::App(f, a) => stack.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// The constants among `names` that `e` mentions, in the order of Lean's `foldConsts` (first occurrence,
    /// binder domains before bodies, functions before arguments).
    fn used_among(&self, e: Expr, names: &[Name]) -> Vec<Name> {
        let st = self.m.st_ref();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut out: Vec<Name> = Vec::new();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(c, _) => {
                    if names.contains(&c) && !out.contains(&c) {
                        out.push(c);
                    }
                }
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        out
    }

    /// Lean's `partitionPreDefs`: the strongly connected components of the call graph, as `Lean.SCC.scc` orders
    /// them (dependencies first, each component in discovery order), as indices into `preds`.
    fn partition_pre_defs(&self, preds: &[PreDef]) -> Vec<Vec<usize>> {
        let names: Vec<Name> = preds.iter().map(|p| p.name).collect();
        // `foldConsts` with `declName :: successors` lists the successors in reverse first-occurrence order.
        let succs: Vec<Vec<usize>> = preds
            .iter()
            .map(|p| {
                let mut u = self.used_among(p.value, &names);
                u.reverse();
                u.iter().map(|c| names.iter().position(|n| n == c).unwrap()).collect()
            })
            .collect();
        let mut t = Tarjan { index: vec![None; preds.len()], low: vec![0; preds.len()], on_stack: vec![false; preds.len()], stack: Vec::new(), next: 0, sccs: Vec::new() };
        for v in 0..preds.len() {
            if t.index[v].is_none() {
                t.visit(v, &succs);
            }
        }
        t.sccs
    }
}

/// Lean's `Core.transform` with the pre-step of `betaReduceLetRecApps`, from a reduct on.
fn beta_visit(st: &mut crate::env::Store, e: Expr, names: &[Name]) -> Expr {
    st.replace(e, &mut |st, e, _| {
        let (f, args) = st.app_args(e);
        if args.is_empty() || !matches!(st.get(f), E::Lam(..)) {
            return None;
        }
        if !args.iter().all(|&a| st.const_name(st.app_fn(a)).is_some_and(|c| names.contains(&c))) {
            return None;
        }
        let r = st.head_beta(e);
        Some(beta_visit(st, r, names))
    })
}

struct Tarjan {
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    sccs: Vec<Vec<usize>>,
}

impl Tarjan {
    fn visit(&mut self, a: usize, succs: &[Vec<usize>]) {
        self.index[a] = Some(self.next);
        self.low[a] = self.next;
        self.next += 1;
        self.stack.push(a);
        self.on_stack[a] = true;
        for &b in &succs[a] {
            match self.index[b] {
                None => {
                    self.visit(b, succs);
                    self.low[a] = self.low[a].min(self.low[b]);
                }
                Some(ib) if self.on_stack[b] => self.low[a] = self.low[a].min(ib),
                _ => {}
            }
        }
        if Some(self.low[a]) == self.index[a] {
            let mut scc = Vec::new();
            loop {
                let b = self.stack.pop().unwrap();
                self.on_stack[b] = false;
                scc.push(b);
                if b == a {
                    break;
                }
            }
            scc.reverse();
            self.sccs.push(scc);
        }
    }
}
