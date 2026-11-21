//! Native declarations and assignments reachable from expressions in a local context.
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use super::{Ctx, Delayed, MVarDecl};
use rustc_hash::FxHashSet;

pub(crate) fn reachable<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(u32) -> bool,
) -> (FxHashSet<u32>, FxHashSet<u32>) {
    let mut stack = roots;
    let mut out = FxHashSet::default();
    let mut levels = Vec::new();
    // Declared metavariables' types and contexts are already in the Lean state. Only new assignments can
    // introduce further declarations through them.
    for &i in fresh {
        stack.extend(m.assignment(i));
        if let Some(p) = m.delayed(i).map(|d| d.pending) { stack.push(m.st().mvar(p)); }
    }
    let mut seen = FxHashSet::default();
    let mut ctxs = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !m.st_ref().ex.has_any_mvar(e) || !seen.insert(e) {
            continue;
        }
        match m.st_ref().get(e) {
            E::MVar(j) => {
                // An undeclared metavariable is Lean's own, declared in Lean's context.
                if include(j) && m.mdecl(j).lctx != crate::meta::UNDECLARED && out.insert(j) {
                    let (ty, mut c) = (m.mdecl(j).ty, m.mdecl(j).lctx);
                    stack.push(ty);
                    while ctxs.insert(c.0) {
                        let Some((prev, x)) = m.ctx_tail(c) else { break; };
                        let d = m.fdecl(x);
                        stack.push(d.ty);
                        stack.extend(d.val);
                        c = prev;
                    }
                    if let Some(v) = m.assignment(j) {
                        stack.push(v);
                    }
                    if let Some(p) = m.delayed(j).map(|d| d.pending) {
                        let pe = m.st().mvar(p);
                        stack.push(pe);
                    }
                }
            }
            E::Sort(l) => levels.push(l),
            E::Const(_, us) => levels.extend_from_slice(m.st_ref().lv.list_get(us)),
            E::App(f, x) => stack.extend([f, x]),
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => stack.extend([d, b]),
            E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    let mut universe = FxHashSet::default();
    let mut seen_levels = FxHashSet::default();
    while let Some(l) = levels.pop() {
        if !m.st_ref().lv.has_mvar(l) || !seen_levels.insert(l) { continue; }
        match m.st_ref().lv.get(l) {
            LNode::MVar(i) => {
                universe.insert(i);
                levels.extend(m.lassignment(i));
            }
            LNode::Succ(l) => levels.push(l),
            LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
            _ => {}
        }
    }
    (out, universe)
}

pub(crate) struct DiagnosticAuxiliary {
    pub constant: crate::env::Const,
    pub export: crate::modules::Exported,
    pub matcher: Option<crate::info::MatcherInfo>,
}

/// A pure Meta exception leaves the inference telescope before the elaborator can capture
/// its Lean reader. Keep the exception's local context and the bindings it could observe.
pub(crate) struct DiagnosticContext {
    pub local: Ctx,
    pub depth: u32,
    pub config: u64,
    pub exprs: Vec<(u32, MVarDecl, Option<Expr>, Option<Delayed>)>,
    pub levels: Vec<(u32, u32, Option<Level>)>,
    pub auxiliary: Vec<DiagnosticAuxiliary>,
}

impl DiagnosticContext {
    pub(crate) fn capture<C: Core>(m: &mut C, roots: &[Expr]) -> Self {
        let local = m.lctx();
        let mut roots = roots.to_vec();
        for x in m.ctx_fvars(local) {
            let decl = m.fdecl(x);
            roots.push(decl.ty);
            roots.extend(decl.val);
        }
        let (exprs, levels) = reachable(m, roots, &[], |_| true);
        let mut exprs = exprs.into_iter().map(|i| {
            (i, m.mdecl(i).clone(), m.assignment(i), m.delayed(i).cloned())
        }).collect::<Vec<_>>();
        let mut levels = levels.into_iter().map(|i| (i, m.lmvar_depth(i), m.lassignment(i))).collect::<Vec<_>>();
        exprs.sort_unstable_by_key(|d| d.0);
        levels.sort_unstable_by_key(|d| d.0);
        Self { local, depth: m.mctx_depth(), config: m.meta_config_key(), exprs, levels, auxiliary: Self::auxiliary_constants(m) }
    }
    pub(crate) fn auxiliary_constants<C: Core>(m: &C) -> Vec<DiagnosticAuxiliary> {
        use crate::modules::Exported;
        let mut seen = rustc_hash::FxHashSet::default();
        m.aux_constants().rev().filter(|c| seen.insert(c.name)).filter_map(|c| {
            let c = m.find(c.name)?;
            let public = if !m.contains_public(c.name) {
                Exported::Absent
            } else if c.value().is_none() || m.has_exposed_body(c.name) {
                Exported::AsIs
            } else {
                Exported::Axiom
            };
            Some(DiagnosticAuxiliary {
                constant: c.clone(),
                export: public,
                matcher: m.info().matchers.get(&c.name).cloned(),
            })
        }).collect()
    }
}


impl super::Meta {
    /// The message composed of `parts`, captured at the exception for the elaborator to render.
    pub(crate) fn message_from_parts(&mut self, parts: Vec<super::msg_data::MsgData>) -> super::ErrMsg {
        let data = super::msg_data::MsgData::Compose(parts);
        let mut text = String::new();
        data.render(&mut |e| crate::pp::pp(&*self, e, 8), &self.st.names, &mut text);
        let mut roots = Vec::new();
        data.roots(&mut self.st, &mut roots);
        let msg = super::Msg::Data { data: std::rc::Rc::new(data), roots };
        let ctx = DiagnosticContext::capture(self, &msg.roots());
        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
        super::ErrMsg::from(text).with_structure(data)
    }
}
