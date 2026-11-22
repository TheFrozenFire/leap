//! Native declarations and assignments reachable from expressions in a local context.
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use super::{Ctx, Delayed, MVarDecl, Meta, diagnostic_state::{Bindings, Version}};
use rustc_hash::FxHashSet;

pub(crate) fn reachable<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(u32) -> bool,
) -> (FxHashSet<u32>, FxHashSet<u32>) {
    reachable_at(m, roots, fresh, include, None)
}

fn reachable_at<C: Core>(
    m: &mut C, roots: Vec<Expr>, fresh: &[u32], include: impl Fn(u32) -> bool,
    bindings: Option<&Bindings>,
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
                if !include(j) { continue; }
                let decl = bindings.and_then(|b| b.decls.get(&j)).unwrap_or_else(|| m.mdecl(j));
                if decl.lctx != crate::meta::UNDECLARED && out.insert(j) {
                    let (ty, mut c) = (decl.ty, decl.lctx);
                    stack.push(ty);
                    while ctxs.insert(c.0) {
                        let Some((prev, x)) = m.ctx_tail(c) else { break; };
                        let d = m.fdecl(x);
                        stack.push(d.ty);
                        stack.extend(d.val);
                        c = prev;
                    }
                    if let Some(v) = bindings.and_then(|b| b.assignments.get(&j)).copied().unwrap_or_else(|| m.assignment(j)) {
                        stack.push(v);
                    }
                    if let Some(p) = bindings.and_then(|b| b.delayed.get(&j)).map_or_else(|| m.delayed(j), Option::as_ref).map(|d| d.pending) {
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
                levels.extend(bindings.and_then(|b| b.level_assignments.get(&i)).copied().unwrap_or_else(|| m.lassignment(i)));
            }
            LNode::Succ(l) => levels.push(l),
            LNode::Max(a, b) | LNode::IMax(a, b) => levels.extend([a, b]),
            _ => {}
        }
    }
    (out, universe)
}

/// The parts of a native reader that a diagnostic names. The local telescope and term
/// handles are shared within a declaration. The context version holds both sides of any
/// rollback that crosses it.
pub struct DiagnosticReader {
    local: Ctx,
    depth: u32,
    config: u64,
    version: Version,
    auxiliary: super::aux::DiagnosticView,
    matchers: im::HashMap<crate::name::Name, crate::info::MatcherInfo, rustc_hash::FxBuildHasher>,
    exporting: bool,
    module: bool,
}

impl DiagnosticReader {
    pub(crate) fn capture(m: &mut Meta) -> Self {
        Self {
            local: m.lctx,
            depth: m.depth,
            config: Core::meta_config_key(m),
            version: m.diagnostic_versions.capture(m.trail.len()),
            auxiliary: m.aux.diagnostic_view(),
            matchers: m.info.matchers.clone(),
            exporting: m.exported_lookup,
            module: m.is_export_module(),
        }
    }

    pub(crate) fn project(&self, m: &mut Meta, roots: &[Expr]) -> DiagnosticContext {
        let bindings = self.version.bindings(m);
        let mut roots = roots.to_vec();
        for x in m.ctx_fvars(self.local) {
            let decl = m.fdecl(x);
            roots.push(decl.ty);
            roots.extend(decl.val);
        }
        let (exprs, levels) = reachable_at(m, roots, &[], |_| true, Some(&bindings));
        let mut exprs = exprs.into_iter().map(|i| {
            let decl = bindings.decls.get(&i).unwrap_or_else(|| m.mdecl(i)).clone();
            let value = bindings.assignments.get(&i).copied().unwrap_or_else(|| m.assignment(i));
            let delayed = bindings.delayed.get(&i).map_or_else(|| Core::delayed(m, i), Option::as_ref).cloned();
            (i, decl, value, delayed)
        }).collect::<Vec<_>>();
        let mut levels = levels.into_iter().map(|i| {
            let depth = bindings.level_depths.get(&i).copied().unwrap_or_else(|| m.lmvar_depth(i));
            let value = bindings.level_assignments.get(&i).copied().unwrap_or_else(|| m.lassignment(i));
            (i, depth, value)
        }).collect::<Vec<_>>();
        exprs.sort_unstable_by_key(|d| d.0);
        levels.sort_unstable_by_key(|d| d.0);
        let mut seen = FxHashSet::default();
        let auxiliary = self.auxiliary.iter().rev().filter(|entry| seen.insert(entry.constant.name)).filter_map(|entry| {
            let constant = entry.get(self.exporting)?.clone();
            let export = match (self.module, entry.exported, constant.value()) {
                (false, _, _) => crate::modules::Exported::AsIs,
                (true, crate::modules::Exported::Axiom, None) => crate::modules::Exported::AsIs,
                (_, export, _) => export,
            };
            Some(DiagnosticAuxiliary { matcher: self.matchers.get(&constant.name).cloned(), constant, export })
        }).collect();
        DiagnosticContext { local: self.local, depth: self.depth, config: self.config, exprs, levels, auxiliary }
    }
}

pub(crate) struct DiagnosticAuxiliary {
    pub constant: crate::env::Const,
    pub export: crate::modules::Exported,
    pub matcher: Option<crate::info::MatcherInfo>,
}

/// A pure Meta exception leaves the inference telescope before the elaborator can capture
/// its Lean reader. Keep the exception's local context and the bindings it could observe.
pub struct DiagnosticContext {
    pub local: Ctx,
    pub depth: u32,
    pub config: u64,
    pub exprs: Vec<(u32, MVarDecl, Option<Expr>, Option<Delayed>)>,
    pub levels: Vec<(u32, u32, Option<Level>)>,
    pub(crate) auxiliary: Vec<DiagnosticAuxiliary>,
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
        let ctx = DiagnosticReader::capture(self);
        let data = crate::elab::lean_meta::StructuredMessage::native(ctx, msg);
        super::ErrMsg::from(text).with_structure(data)
    }
}
