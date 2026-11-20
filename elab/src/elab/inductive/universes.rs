//! Universe inference and constraint propagation across a mutually inductive family.
use super::{Constructor, IndView, StructureState};
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level, LevelStore};
use crate::meta::{ErrMsg, Ex, LeanThrow, Msg, R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Header universes can become parameters, while field-only metavariables must be
    /// determined by propagation. The result metavariable is assigned after naming the
    /// other parameters so normalization sees the final parameter order.
    pub(super) fn infer_inductive_universes(
        &mut self, headers: &mut [Expr], ctors: &mut [Vec<Constructor>],
        structures: &[(Name, StructureState)], inds: &[Expr], promoted: usize, views: &[IndView],
    ) -> R<()> {
        let mut type_vars = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        for &ty in headers.iter().chain(structures.iter().flat_map(|(_, s)| &s.parent_types)) {
            let ty = self.m.instantiate_mvars(ty);
            self.collect_level_mvars(ty, &mut type_vars, &mut seen);
        }

        let (_, raw) = self.inductive_header_sort(headers[0])?;
        let u = self.m.instantiate_level(raw);
        let (inferred, assignment) = self.infer_resulting_universe(u, inds, ctors, promoted, &type_vars, views)?;
        self.propagate_universes_to_ctors(inferred, ctors, promoted)?;
        let result_var = assignment.map(|(id, _)| id);
        for (h, cs) in headers.iter().zip(ctors.iter()) {
            let mut generalize = Vec::new();
            self.collect_level_mvars(*h, &mut generalize, &mut Default::default());
            if result_var.is_some() {
                let level = self.m.instantiate_level(inferred);
                self.level_mvars_of(level, &mut generalize);
            }
            let mut ctor_vars = Vec::new();
            let mut seen = Default::default();
            for c in cs {
                self.collect_level_mvars(c.ty, &mut ctor_vars, &mut seen);
            }
            for id in generalize.into_iter().chain(ctor_vars.into_iter().filter(|id| type_vars.contains(id))) {
                if Some(id) != result_var && self.m.is_lassignable(id) && self.m.lassignment(id).is_none() {
                    let param = self.fresh_level_param();
                    self.m.lassign_set(id, param);
                }
            }
        }
        if let Some((id, lower_bound)) = assignment {
            let l = self.m.instantiate_level(lower_bound);
            let l = self.m.normalize_level(l);
            self.m.lassign_set(id, l);
        }
        for (_, state) in structures { self.check_structure_defaults(state)?; }
        let mut pending = Vec::new();
        let mut seen = Default::default();
        for ty in headers.iter_mut().chain(ctors.iter_mut().flatten().map(|c| &mut c.ty)) {
            *ty = self.m.instantiate_mvars(*ty);
            self.collect_level_mvars(*ty, &mut pending, &mut seen);
        }
        if !pending.is_empty() && (self.log_unassigned_levels(&pending)? || self.has_errors()?) {
            return Err(Ex::Abort);
        }
        for ((view, h), cs) in views.iter().zip(headers).zip(ctors.iter_mut()) {
            self.check_inductive_level_mvars(*h, LeanThrow::InductiveTypeLevel(view.name), None)?;
            for c in cs {
                if self.m.st_ref().ex.has_lmvar(c.ty) {
                    let ctx = self.m.lctx();
                    let (fields, result) = self.m.forall_telescope(c.ty);
                    let check = fields.into_iter().try_for_each(|field| {
                        let ty = self.m.fdecl(self.m.fvar_id(field)).ty;
                        self.check_inductive_level_mvars(ty, LeanThrow::InductiveFieldLevel(c.name), Some(field))
                    }).and_then(|()| self.check_inductive_level_mvars(result, LeanThrow::InductiveCtorLevel(c.name), None));
                    self.m.set_lctx(ctx);
                    check?;
                }
            }
            *h = self.closed_type(*h, view.name)?;
        }
        let u = self.m.instantiate_level(u);
        let u = self.m.normalize_level(u);
        if u != LevelStore::ZERO && !self.m.st_ref().lv.is_never_zero(u)
            && (!structures.is_empty() || self.m.opts().inductive_check_resulting_universe) {
            return err(format!("Invalid universe polymorphic resulting type: The resulting universe is not `Prop`, but it may be `Prop` for some parameter values:\n  {}\n\nHint: A possible solution is to use levels of the form `max 1 _` or `_ + 1` to ensure the universe is of the form `Type _`", self.inductive_sort_text(u)));
        }
        for (view, cs) in views.iter().zip(ctors) {
            if u != LevelStore::ZERO && let Some((_, state)) = structures.iter().find(|(name, _)| *name == view.name) {
                let ctx = self.m.lctx();
                self.m.set_lctx(state.field_context);
                let check = state.fields.iter().try_for_each(|&(n, ty)| {
                    self.check_inductive_field_universe(None, n, ty, u)
                });
                self.m.set_lctx(ctx);
                check?;
            }
            for c in cs {
                if u != LevelStore::ZERO {
                    self.with_ctor_fields(c.ty, promoted, |me, fields| {
                        for &f in fields {
                            let decl = me.m.fdecl(me.m.fvar_id(f));
                            let (name, ty) = (decl.name, decl.ty);
                            me.check_inductive_field_universe(Some(c.name), name, ty, u)?;
                        }
                        Ok(())
                    })?;
                }
                c.ty = self.closed_type(c.ty, c.name)?;
            }
        }
        Ok(())
    }

    /// Lean's `forEachExprWithExposedLevelMVars` stops at the first offending expression
    /// here. Expression flags select that path without traversing the successful subtrees.
    fn check_inductive_level_mvars(&mut self, ty: Expr, diagnostic: LeanThrow, field: Option<Expr>) -> R<()> {
        if !self.m.st_ref().ex.has_lmvar(ty) { return Ok(()); }
        let outer = self.m.lctx();
        let mut e = ty;
        let mut parent = ty;
        let mut head = false;
        let offending = loop {
            let st = self.m.st_ref();
            match st.get(e) {
                E::Sort(_) => break parent,
                E::Const(..) => break if head { parent } else { e },
                E::App(..) => {
                    let (f, args) = st.app_args(e);
                    parent = e;
                    head = st.ex.has_lmvar(f);
                    e = if head { f } else { args.into_iter().find(|&x| st.ex.has_lmvar(x)).expect("universe in application") };
                }
                E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                    parent = e;
                    head = false;
                    if st.ex.has_lmvar(t) {
                        e = t;
                    } else {
                        let x = self.m.push_local(n, t, None, bi, false);
                        e = self.m.st().instantiate1(b, x);
                    }
                }
                E::Let(n, t, v, b, nd) => {
                    parent = e;
                    head = false;
                    if st.ex.has_lmvar(t) { e = t; }
                    else if st.ex.has_lmvar(v) { e = v; }
                    else {
                        let x = self.m.push_local(n, t, Some(v), BI::Default, nd);
                        e = self.m.st().instantiate1(b, x);
                    }
                }
                E::MData(_, b) | E::Proj(_, _, b) => { parent = e; e = b; head = false; }
                _ => unreachable!("an expression with a universe metavariable"),
            }
        };
        let name = self.m.st_ref().names.display(diagnostic.owner().expect("inductive declaration"));
        let subject = match field {
            Some(x) => format!("Constructor field `{}` of `{name}`", self.show(x)),
            None if matches!(diagnostic, LeanThrow::InductiveTypeLevel(_)) => format!("Inductive type declaration `{name}`"),
            None => format!("Constructor `{name}`"),
        };
        let location = if field.is_some() { "in its type" } else { "in the type" };
        let text = format!("{subject} contains universe level metavariables at the expression\n  {}\n{location}\n  {}", self.show(offending), self.show(ty));
        let args = field.into_iter().chain([offending, ty]).collect();
        let msg = ErrMsg::structured(text, Msg::Throw { lean: diagnostic, args }, self.m.lctx());
        self.m.set_lctx(outer);
        Err(Ex::Error(msg))
    }

    fn with_ctor_fields<T>(&mut self, ty: Expr, promoted: usize, f: impl FnOnce(&mut Self, &[Expr]) -> R<T>) -> R<T> {
        let ctx = self.m.lctx();
        let (args, _) = self.m.forall_telescope_reducing(ty);
        let result = f(self, &args[promoted..]);
        self.m.set_lctx(ctx);
        result
    }

    fn inductive_level_text(&self, l: Level) -> String {
        let st = self.m.st_ref();
        st.lv.display(&st.names, l)
    }

    fn inductive_sort_text(&self, l: Level) -> String {
        match self.m.st_ref().lv.get(l) {
            LNode::Zero => "Prop".into(),
            LNode::Succ(LevelStore::ZERO) => "Type".into(),
            LNode::Succ(u) => format!("Type {}", self.inductive_level_text(u)),
            _ => format!("Sort {}", self.inductive_level_text(l)),
        }
    }

    fn check_inductive_field_universe(&mut self, ctor: Option<Name>, field: Name, ty: Expr, u: Level) -> R<()> {
        let ty = self.m.instantiate_mvars(ty);
        let v = self.m.get_level(ty)?;
        let v = self.m.instantiate_level(v);
        let v = self.m.normalize_level(v);
        let st = self.m.st();
        if !st.lv.geq(&st.names, u, v) {
            let (who, container) = match ctor {
                Some(n) => {
                    let param = if st.names.has_macro_scopes(field) { String::new() } else { format!(" `{}`", st.names.display(field)) };
                    (format!("Invalid universe level in constructor `{}`: Parameter{param}", st.names.display(n)), "inductive type")
                }
                None => (format!("Invalid universe level for field `{}`: Field", st.names.display(field)), "structure"),
            };
            let ty = match st.get(ty) {
                crate::expr::E::Sort(l) => self.inductive_sort_text(l),
                _ => self.show(ty),
            };
            return err(format!("{who} has type\n  {ty}\nat universe level\n  {}\nwhich is not less than or equal to the {container}'s resulting universe level\n  {}",
                self.inductive_level_text(v), self.inductive_level_text(u)));
        }
        Ok(())
    }

    fn infer_resulting_universe(&mut self, u: Level, inds: &[Expr], ctors: &[Vec<Constructor>],
        promoted: usize, type_vars: &[u32], views: &[IndView]) -> R<(Level, Option<(u32, Level)>)> {
        let un = self.m.normalize_level(u);
        if let LNode::MVar(m) = self.m.st_ref().lv.get(un) && self.is_prop_candidate(inds, ctors, promoted)? {
            self.m.lassign_set(m, LevelStore::ZERO);
            return Ok((LevelStore::ZERO, None));
        }
        if !self.m.st_ref().lv.has_mvar(u) { return Ok((un, None)); }
        let mut vars = Vec::new();
        self.level_mvars_of(u, &mut vars);
        let invalid = |me: &Self, msg: &str| format!("Cannot infer resulting universe level of inductive datatype: {msg}\n  {}\n\nHint: Provide the uninferred universe explicitly", me.inductive_sort_text(u));
        if vars.len() != 1 { return err(invalid(self, "The resulting universe contains more than one metavariable")); }
        let simplified = self.simplify_resulting_universe(un, true);
        let (base, k) = self.m.st_ref().lv.offset(simplified);
        let LNode::MVar(m) = self.m.st_ref().lv.get(base) else {
            return err(invalid(self, "The resulting universe contains a level metavariable but is not in a form suitable for inference"));
        };
        let k = k as i64;
        let mut acc = Vec::new();
        for c in ctors.iter().flatten() {
            self.with_ctor_fields(c.ty, promoted, |me, fields| {
                for &field in fields {
                    let d = me.m.fdecl(me.m.fvar_id(field)).ty;
                    let l = me.m.get_level(d)?;
                    let l = me.m.instantiate_level(l);
                    let l = me.m.normalize_level(l);
                    me.acc_level(l, m, k, type_vars, &mut acc, field)?;
                }
                Ok(())
            })?;
        }
        if k == 0 { push_min(&mut acc, LevelStore::ZERO, -1); }
        acc.retain(|&(l, off)| {
            let st = self.m.st();
            let ideal = st.lv.add_offset(l, (k - off).max(0) as u64);
            !st.lv.geq(&st.names, u, ideal)
        });
        let mut inferred = LevelStore::ZERO;
        for &(l, off) in &acc {
            let lifted = self.m.st().lv.add_offset(l, (-off).max(0) as u64);
            inferred = self.m.st().lv.max(inferred, lifted);
        }
        let inferred = self.m.normalize_level(inferred);
        let result = self.m.st().lv.replace_mvars(u, inferred);
        let result = self.m.normalize_level(result);
        if acc.iter().any(|&(_, off)| off > 0) {
            let mut ideal = self.m.st().lv.replace_mvars(u, LevelStore::ZERO);
            for &(l, off) in &acc {
                let lifted = self.m.st().lv.add_offset(l, (k - off).max(0) as u64);
                ideal = self.m.st().lv.max(ideal, lifted);
            }
            let ideal = self.m.normalize_level(ideal);
            let st = self.m.st();
            if !st.lv.geq(&st.names, ideal, result) {
                let mut levels = vec![u, base, result, ideal];
                for &(l, off) in &acc {
                    if off > 0 {
                        levels.push(l);
                        levels.push(self.m.st().lv.add_offset(base, off as u64));
                    }
                }
                let reference = views.iter().find_map(|v| {
                    let ty = v.d.arg(2).arg(1);
                    if ty.kind() == self.k.type_spec { Some(ty.arg(1)) }
                    else if ty.nargs() > 0 { Some(ty.arg(0).arg(1)) }
                    else { None }
                }).unwrap_or_else(|| views[0].d.clone());
                self.log_inductive_universe_warning(&levels, &reference)?;
            }
        }
        Ok((result, Some((m, inferred))))
    }

    fn is_prop_candidate(&mut self, inds: &[Expr], ctors: &[Vec<Constructor>], promoted: usize) -> R<bool> {
        if ctors.iter().map(Vec::len).max() != Some(1) { return Ok(false); }
        let mut has_field = false;
        for c in ctors.iter().flatten() {
            let suitable = self.with_ctor_fields(c.ty, promoted, |me, fields| {
                has_field |= !fields.is_empty();
                for &field in fields {
                    let ty = me.m.fdecl(me.m.fvar_id(field)).ty;
                    let ty = me.m.instantiate_mvars(ty);
                    if !me.m.is_prop(ty) || me.fvars_of(ty).iter().any(|id| inds.iter().any(|&i| me.m.fvar_id(i) == *id)) {
                        return Ok(false);
                    }
                }
                Ok(true)
            })?;
            if !suitable { return Ok(false); }
        }
        Ok(has_field)
    }

    /// Lean's `propagateUniversesToConstructors`: with the resulting universe simplified to `r + k`
    /// (`simplifyResultingUniverse`), each level metavariable `?v` of a field with the sole constraint `?v ≤ r + k'`
    /// is `r + k'` when that is the unique solution: `k' = 0`, or `k' = 1` for a field that must not be a proof.
    fn propagate_universes_to_ctors(&mut self, u: Level, ctors: &[Vec<Constructor>], promoted: usize) -> R<()> {
        if u == LevelStore::ZERO {
            return Ok(());
        }
        let u = self.simplify_resulting_universe(u, false);
        let (mut r, mut k) = (u, 0i64);
        while let LNode::Succ(l) = self.m.st_ref().lv.get(r) {
            r = l;
            k += 1;
        }
        if !matches!(self.m.st_ref().lv.get(r), LNode::Param(_) | LNode::MVar(_) | LNode::Zero) {
            return Ok(());
        }
        let mut levels: Vec<(u32, i64)> = Vec::new();
        let mut lo: Vec<u32> = Vec::new();
        for ctor in ctors.iter().flatten() {
            self.with_ctor_fields(ctor.ty, promoted, |me, fields| {
                for &field in fields {
                    let d = me.m.fdecl(me.m.fvar_id(field)).ty;
                    let v = me.m.get_level(d)?;
                    let v = me.m.instantiate_level(v);
                    let v = me.m.normalize_level(v);
                    me.extract_level_constraints(v, r, k, 1, &mut levels, &mut lo);
                }
                Ok(())
            })?;
        }
        for (v, k2) in levels {
            if k2 == if lo.contains(&v) { 1 } else { 0 } {
                let l = self.m.st().lv.add_offset(r, k2 as u64);
                self.m.lassign_set(v, l);
            }
        }
        Ok(())
    }

    /// `extractConstraints`: the constraints `v ≤ r + k` gives on the level metavariables of `v`.
    fn extract_level_constraints(&mut self, v: Level, r: Level, k: i64, lo: u32, levels: &mut Vec<(u32, i64)>, los: &mut Vec<u32>) {
        if !self.m.st_ref().lv.has_mvar(v) {
            return;
        }
        match self.m.st_ref().lv.get(v) {
            LNode::Zero | LNode::Param(_) => {}
            LNode::Succ(_) => {
                let (mut b, mut off) = (v, 0i64);
                while let LNode::Succ(l) = self.m.st_ref().lv.get(b) {
                    b = l;
                    off += 1;
                }
                self.extract_level_constraints(b, r, k - off, 0, levels, los);
            }
            LNode::Max(a, b) => {
                self.extract_level_constraints(a, r, k, lo, levels, los);
                self.extract_level_constraints(b, r, k, lo, levels, los);
            }
            LNode::IMax(a, b) => {
                if lo > 0 {
                    self.extract_level_constraints(a, r, k, lo, levels, los);
                }
                self.extract_level_constraints(b, r, k, lo, levels, los);
            }
            LNode::MVar(m) => {
                if v != r {
                    match levels.iter_mut().find(|(x, _)| *x == m) {
                        Some(e) => e.1 = e.1.min(k),
                        None => levels.push((m, k)),
                    }
                    if lo > 0 && !los.contains(&m) {
                        los.push(m);
                    }
                }
            }
        }
    }

    /// Lean's `simplifyResultingUniverse`: a level equal to `u` at infinity, the `max` of its varying parts
    /// (metavariables and parameters) with their largest offsets, or of its constants when none varies.
    fn simplify_resulting_universe(&mut self, u: Level, param_const: bool) -> Level {
        let mut acc: Vec<(Level, u64)> = Vec::new();
        self.simplify_universe_acc(u, 0, &mut acc, param_const);
        self.germ_max(acc, param_const)
    }

    fn simplify_universe_acc(&mut self, u: Level, offset: u64, acc: &mut Vec<(Level, u64)>, param_const: bool) {
        let insert = |acc: &mut Vec<(Level, u64)>, l: Level, o: u64| match acc.iter_mut().find(|(x, _)| *x == l) {
            Some(e) => e.1 = e.1.max(o),
            None => acc.push((l, o)),
        };
        match self.m.st_ref().lv.get(u) {
            LNode::Zero | LNode::MVar(_) | LNode::Param(_) => insert(acc, u, offset),
            LNode::Succ(_) => {
                let (mut b, mut off) = (u, 0u64);
                while let LNode::Succ(l) = self.m.st_ref().lv.get(b) {
                    b = l;
                    off += 1;
                }
                self.simplify_universe_acc(b, offset + off, acc, param_const);
            }
            LNode::Max(a, b) => {
                self.simplify_universe_acc(a, offset, acc, param_const);
                self.simplify_universe_acc(b, offset, acc, param_const);
            }
            LNode::IMax(a, b) => {
                if self.m.st_ref().lv.is_always_zero(b) {
                    insert(acc, LevelStore::ZERO, offset);
                } else if self.m.st_ref().lv.is_always_zero(a) || self.m.st_ref().lv.is_never_zero(b) {
                    self.simplify_universe_acc(a, offset, acc, param_const);
                    self.simplify_universe_acc(b, offset, acc, param_const);
                } else {
                    let (mut acca, mut accb) = (Vec::new(), Vec::new());
                    self.simplify_universe_acc(a, 0, &mut acca, param_const);
                    self.simplify_universe_acc(b, 0, &mut accb, param_const);
                    let mut accab = accb.clone();
                    for &(l, o) in &acca {
                        insert(&mut accab, l, o);
                    }
                    let accab = self.simp_acc(accab, param_const);
                    if accab.iter().all(|(l, n)| accb.iter().any(|(m, k)| m == l && n <= k)) {
                        for (l, n) in accb {
                            insert(acc, l, n + offset);
                        }
                    } else {
                        let (ga, gb) = (self.germ_max(acca, param_const), self.germ_max(accb, param_const));
                        let im = self.m.st().lv.mk(LNode::IMax(ga, gb));
                        insert(acc, im, offset);
                    }
                }
            }
        }
    }

    /// `simpAcc`: the varying levels alone when there are any.
    fn simp_acc(&self, acc: Vec<(Level, u64)>, param_const: bool) -> Vec<(Level, u64)> {
        let lv = &self.m.st_ref().lv;
        let varies = |l: Level| lv.has_mvar(l) || (!param_const && lv.has_param(l));
        if acc.iter().any(|&(l, _)| varies(l)) { acc.into_iter().filter(|&(l, _)| varies(l)).collect() } else { acc }
    }

    /// `germMax`: the `max` of the accumulated levels with their offsets.
    fn germ_max(&mut self, acc: Vec<(Level, u64)>, param_const: bool) -> Level {
        let acc = self.simp_acc(acc, param_const);
        let mut r = LevelStore::ZERO;
        for (l, o) in acc {
            let l = self.m.st().lv.add_offset(l, o);
            r = if r == LevelStore::ZERO { l } else { self.m.st().lv.max(r, l) };
        }
        r
    }

    /// Lean's `accLevel`: the constraints `u ≤ ?r + off` gives, `max` and `imax` taken apart.
    fn acc_level(&mut self, u: Level, r: u32, off: i64, type_lmvars: &[u32], acc: &mut Vec<(Level, i64)>, field: Expr) -> R<()> {
        match self.m.st_ref().lv.get(u) {
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.acc_level(a, r, off, type_lmvars, acc, field)?;
                self.acc_level(b, r, off, type_lmvars, acc, field)
            }
            LNode::Param(_) => {
                push_min(acc, u, off);
                Ok(())
            }
            LNode::Succ(a) => self.acc_level(a, r, off - 1, type_lmvars, acc, field),
            LNode::Zero => {
                if off < 0 {
                    push_min(acc, LevelStore::ZERO, off);
                }
                Ok(())
            }
            LNode::MVar(i) => {
                if i == r {
                    if off < 0 {
                        let upper = self.m.st().lv.add_offset(u, off.unsigned_abs());
                        return err(format!("Failed to infer universe level for resulting type due to the constructor argument `{}`: Level inequality `{} ≤ {}` is inconsistent.",
                            self.show(field), self.inductive_level_text(upper), self.inductive_level_text(u)));
                    }
                } else if type_lmvars.contains(&i) {
                    push_min(acc, u, off);
                } else if off < 0 {
                    push_min(acc, LevelStore::ZERO, off);
                }
                Ok(())
            }
        }
    }

}

/// A constraint recorded at its lowest offset (Lean's `AccLevelState.push`).
fn push_min(acc: &mut Vec<(Level, i64)>, l: Level, off: i64) {
    match acc.iter_mut().find(|(m, _)| *m == l) {
        Some(e) => e.1 = e.1.min(off),
        None => acc.push((l, off)),
    }
}
