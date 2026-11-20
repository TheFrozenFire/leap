//! Lean's `CollectPatternVars` (`Elab/PatternVar`): the variables a `match` pattern binds, in order, and the pattern
//! rewritten for elaboration. Constructor applications (and `[match_pattern]` functions) become `@f` applied to all
//! their arguments, the inaccessible ones (parameters, implicit arguments of `[match_pattern]` functions) unprocessed;
//! holes become inaccessible holes `.(_)`, which elaborate as metavariables that become pattern variables or
//! inaccessible terms.
use super::Elab;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// An argument of a constructor application in a pattern.
struct CtorArgs {
    named: Vec<(Name, Syntax)>,
    args: std::collections::VecDeque<Syntax>,
    ellipsis: bool,
}

impl<C: Core> Elab<C> {
    /// Lean's `collectPatternVars` over the patterns of an alternative: the rewritten patterns and the pattern
    /// variables, identifiers in the order found.
    pub(super) fn collect_pattern_vars(&mut self, pats: &[Syntax]) -> R<(Vec<Syntax>, Vec<Syntax>)> {
        let mut vars = Vec::new();
        let mut out = Vec::new();
        for p in pats {
            out.push(self.collect_pattern(p, &mut vars)?);
        }
        Ok((out, vars))
    }

    pub(super) fn collect_pattern(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let k = stx.kind();
        let kk = &self.k;
        if stx.is_ident() {
            return self.pattern_process_id(stx, vars);
        }
        if k == kk.app {
            return self.pattern_ctor_app(stx, vars);
        }
        if k == kk.anonymous_ctor {
            let mut elems = Vec::new();
            for a in stx.arg(1).args() {
                elems.push(if a.atom_val() == Some(",") { a.clone() } else { self.collect_pattern(a, vars)? });
            }
            return Ok(Syntax::node(k, vec![stx.arg(0), Syntax::node(self.k.null, elems), stx.arg(2)]));
        }
        if k == kk.dot_ident || k == kk.inaccessible || k == kk.str || k == kk.num || k == kk.char_lit || k == kk.scientific
            || k == kk.quoted_name || k == kk.double_quoted_name
        {
            return Ok(stx.clone());
        }
        if k == kk.hole || k == kk.synthetic_hole {
            return Ok(self.mk_inaccessible_stx(stx.clone()));
        }
        if k == kk.paren {
            return self.collect_pattern(&stx.arg(1), vars);
        }
        if k == kk.type_ascription {
            let t = self.collect_pattern(&stx.arg(1), vars)?;
            let mut args = stx.args().to_vec();
            args[1] = t;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.explicit_univ {
            return self.pattern_ctor_core(&stx.arg(0), stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars);
        }
        if k == kk.explicit {
            return self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars);
        }
        if k == kk.named_pattern {
            // `x@h:p`: `namedPattern x p h`.
            let id = stx.arg(0);
            self.pattern_process_var(&id, vars)?;
            // Without a name, the quotation `(h)`: a hygienic `h`.
            let h = if stx.arg(2).nargs() == 0 { Syntax::ident(self.macro_scoped("h")) } else { stx.arg(2).arg(0) };
            let p = self.collect_pattern(&stx.arg(3), vars)?;
            self.pattern_process_var(&h, vars)?;
            let f = Syntax::ident(self.m.n("namedPattern"));
            return Ok(Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, vec![id, p, h])]));
        }
        if k == kk.binop {
            let f = stx.arg(1);
            let Some(fname) = self.pattern_resolve_const(&f)? else { return err("Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`") };
            if !self.has_match_pattern_attr(fname) {
                return err("Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`");
            }
            let lhs = self.collect_pattern(&stx.arg(2), vars)?;
            let rhs = self.collect_pattern(&stx.arg(3), vars)?;
            let mut args = stx.args().to_vec();
            args[2] = lhs;
            args[3] = rhs;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.unop {
            let a = self.collect_pattern(&stx.arg(2), vars)?;
            let mut args = stx.args().to_vec();
            args[2] = a;
            return Ok(Syntax::node(k, args));
        }
        if k == kk.choice {
            let alts: Vec<Syntax> = stx.args().to_vec();
            let alts: Vec<Syntax> = if alts.iter().any(|a| a.kind() == self.k.struct_inst) { alts.into_iter().filter(|a| a.kind() == self.k.struct_inst).collect() } else { alts };
            let saved = vars.clone();
            let first = self.collect_pattern(&alts[0], vars)?;
            let after = vars.clone();
            let mut out = vec![first];
            for a in &alts[1..] {
                *vars = saved.clone();
                out.push(self.collect_pattern(a, vars)?);
                if vars.len() != after.len() || vars.iter().zip(&after).any(|(x, y)| x.ident_name() != y.ident_name()) {
                    return err("Invalid pattern: Overloaded notation is only allowed when all alternatives have the same set of pattern variables");
                }
            }
            *vars = after;
            return Ok(Syntax::node(k, out));
        }
        if k == kk.struct_inst {
            return self.pattern_struct_inst(stx, vars);
        }
        // Lean collects the patterns after `expandMacros`: a tuple's pairs, another macro's expansion.
        if k == kk.tuple {
            let t = self.expand_tuple(stx)?;
            return self.collect_pattern(&t, vars);
        }
        if let Some(r) = self.lean_meta_expand_macro(stx) {
            return self.collect_pattern(&r.map_err(crate::meta::Ex::error)?, vars);
        }
        err("Invalid pattern")
    }

    /// `.(e)`.
    pub(super) fn mk_inaccessible_stx(&mut self, e: Syntax) -> Syntax {
        Syntax::node(self.k.inaccessible, vec![Syntax::atom(".("), e, Syntax::atom(")")])
    }

    /// Lean's `resolveId? stx "pattern"`: the unique global constant (no projections) an identifier names.
    fn pattern_resolve_const(&mut self, id: &Syntax) -> R<Option<Name>> {
        let Some(n) = id.ident_name() else { return Ok(None) };
        let cands = match self.resolve_name(n, id.pre(), &[]) {
            Ok(c) => c,
            Err(_) => return Ok(None),
        };
        let fs: Vec<_> = cands.into_iter().filter(|(_, projs)| projs.is_empty()).map(|(f, _)| f).collect();
        match fs.as_slice() {
            [] => Ok(None),
            [f] => Ok(self.m.st_ref().const_name(*f).or_else(|| match self.m.st_ref().get(*f) {
                E::Const(c, _) => Some(c),
                _ => None,
            })),
            _ => err(format!("ambiguous pattern, possible interpretations: {}", self.m.st_ref().names.display(n))),
        }
    }

    /// Whether the resolution of `id` is a local (not a global constant).
    fn pattern_resolves_local(&mut self, id: &Syntax) -> bool {
        let Some(n) = id.ident_name() else { return false };
        match self.resolve_name(n, id.pre(), &[]) {
            Ok(c) => {
                let fs: Vec<_> = c.into_iter().filter(|(_, projs)| projs.is_empty()).collect();
                fs.len() == 1 && !matches!(self.m.st_ref().get(fs[0].0), E::Const(..))
            }
            Err(_) => false,
        }
    }

    fn has_match_pattern_attr(&self, c: Name) -> bool {
        self.m.info().match_patterns.contains(&c)
    }

    /// `processId`: a constructor or `[match_pattern]` constant is a pattern, anything else a variable.
    fn pattern_process_id(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        if self.pattern_resolves_local(stx) {
            return self.pattern_process_var(stx, vars);
        }
        match self.pattern_resolve_const(stx)? {
            None => self.pattern_process_var(stx, vars),
            Some(c) => match self.m.const_kind(c) {
                Some(Kind::Ctor { .. }) => self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars),
                Some(_) if self.has_match_pattern_attr(c) => {
                    self.pattern_ctor_core(stx, stx, CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false }, vars)
                }
                Some(_) => self.pattern_process_var(stx, vars),
                None => err("Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`"),
            },
        }
    }

    /// `processVar`: an atomic identifier, not used before in the patterns.
    fn pattern_process_var(&mut self, id: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let Some(n) = id.ident_name() else { return err("Invalid pattern variable: Identifier expected") };
        let base = self.m.st().names.erase_macro_scopes(n);
        if self.m.st_ref().names.num_parts(base) != 1 {
            return err(format!("Invalid pattern variable: Variable name must be atomic, but `{}` has multiple components", self.m.st_ref().names.display(n)));
        }
        if vars.iter().any(|v| v.ident_name() == Some(n)) {
            return err(format!("Invalid pattern variable: Variable name `{}` was already used", self.m.st_ref().names.display(n)));
        }
        vars.push(id.clone());
        Ok(id.clone())
    }

    /// `processCtorApp`: `f args` in a pattern.
    fn pattern_ctor_app(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let f = stx.arg(0);
        let mut ca = CtorArgs { named: Vec::new(), args: Default::default(), ellipsis: false };
        for a in stx.arg(1).args() {
            if a.kind() == self.k.named_argument {
                let n = a.arg(1).ident_name().unwrap_or(Name::ANON);
                ca.named.push((n, a.arg(3)));
            } else if a.kind() == self.k.ellipsis {
                ca.ellipsis = true;
            } else {
                ca.args.push_back(a.clone());
            }
        }
        if f.kind() == self.k.dot_ident {
            let mut out = Vec::new();
            for (n, v) in std::mem::take(&mut ca.named) {
                let v = self.collect_pattern(&v, vars)?;
                out.push(Syntax::node(self.k.named_argument, vec![Syntax::atom("("), Syntax::ident(n), Syntax::atom(":="), v, Syntax::atom(")")]));
            }
            for a in std::mem::take(&mut ca.args) {
                out.push(self.collect_pattern(&a, vars)?);
            }
            if ca.ellipsis {
                out.push(Syntax::node(self.k.ellipsis, vec![Syntax::atom("..")]));
            }
            return Ok(Syntax::node(self.k.app, vec![f, Syntax::node(self.k.null, out)]));
        }
        self.pattern_ctor_core(&f, stx, ca, vars)
    }

    /// `processCtorAppCore`: `@f` applied to every parameter of `f`, an argument given or a hole, the accessible ones
    /// collected.
    fn pattern_ctor_core(&mut self, f: &Syntax, _stx: &Syntax, mut ca: CtorArgs, vars: &mut Vec<Syntax>) -> R<Syntax> {
        let (fid, explicit) = if f.is_ident() {
            (f.clone(), false)
        } else if f.kind() == self.k.explicit {
            (f.arg(1), true)
        } else {
            return err("Invalid pattern: Expected an identifier in function position");
        };
        let Some(fname) = self.pattern_resolve_const(&fid)? else { return err("Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`") };
        let Some(c) = self.m.find(fname) else { return err("Invalid pattern: unknown constant") };
        let fty = c.ty;
        let ctor_params = match self.m.const_kind(fname) {
            Some(Kind::Ctor { nparams, .. }) => Some(*nparams as usize),
            _ if self.has_match_pattern_attr(fname) => None,
            _ => return err("Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`"),
        };
        let saved = self.m.lctx();
        let mut params: Vec<(Name, BI)> = Vec::new();
        let mut t = fty;
        loop {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                let w = self.m.whnf(t);
                if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                    break;
                }
                t = w;
            }
            let E::Pi(n, bi, d, b) = self.m.st_ref().get(t) else { unreachable!() };
            params.push((n, bi));
            let x = self.m.push_local(n, d, None, bi, false);
            t = self.m.st().instantiate1(b, x);
        }
        self.m.set_lctx(saved);
        let mut new_args = Vec::new();
        for (i, &(pn, bi)) in params.iter().enumerate() {
            let accessible = match ctor_params {
                Some(np) => i >= np,
                None => bi == BI::Default,
            };
            let arg = if let Some(k) = ca.named.iter().position(|(n, _)| *n == pn) {
                Some(ca.named.remove(k).1)
            } else if bi != BI::Default && !explicit {
                Some(Syntax::node(self.k.hole, vec![Syntax::atom("_")]))
            } else {
                match ca.args.pop_front() {
                    Some(a) => Some(a),
                    None if ca.ellipsis => Some(Syntax::node(self.k.hole, vec![Syntax::atom("_")])),
                    None => {
                        let n = if explicit { params.len() } else { params.iter().filter(|p| p.1 == BI::Default).count() };
                        return err(format!("Invalid pattern: Not enough arguments to `{}`; expected {n} arguments", self.m.st_ref().names.display(fname)));
                    }
                }
            };
            let arg = arg.unwrap();
            new_args.push(if accessible { self.collect_pattern(&arg, vars)? } else { arg });
        }
        if !ca.args.is_empty() {
            return err(format!("Invalid pattern: Too many arguments to `{}`", self.m.st_ref().names.display(fname)));
        }
        if !ca.named.is_empty() {
            return err(format!("Invalid argument names for function `{}`", self.m.st_ref().names.display(fname)));
        }
        let fexp = Syntax::node(self.k.explicit, vec![Syntax::atom("@"), fid]);
        if new_args.is_empty() {
            return Ok(fexp);
        }
        Ok(Syntax::node(self.k.app, vec![fexp, Syntax::node(self.k.null, new_args)]))
    }

    /// `{ x := p, .. }` in a pattern: the field values collected.
    fn pattern_struct_inst(&mut self, stx: &Syntax, vars: &mut Vec<Syntax>) -> R<Syntax> {
        if stx.arg(1).nargs() > 0 {
            return err("Invalid struct instance pattern: `with` is not allowed in patterns");
        }
        // `structInstFields`: the fields and separators.
        let fields = stx.arg(2);
        let list = fields.arg(0);
        let mut out = Vec::new();
        for f in list.args() {
            if f.atom_val() == Some(",") || f.kind() != self.k.struct_inst_field {
                out.push(f.clone());
                continue;
            }
            // `structInstField`: the field, then binders, type and `structInstFieldDef` (`:=`, the value), or nothing
            // for an abbreviation `{ x }`, whose field name is the pattern.
            let rest = f.arg(1);
            if rest.nargs() == 0 {
                self.collect_pattern(&f.arg(0).arg(0), vars)?;
                out.push(f.clone());
                continue;
            }
            let decl = rest.arg(2);
            if decl.kind() != self.k.struct_inst_field_def {
                return err("Invalid struct instance pattern: a field must be `x := p`");
            }
            let v2 = self.collect_pattern(&decl.arg(2), vars)?;
            let mut dargs = decl.args().to_vec();
            dargs[2] = v2;
            let mut rargs = rest.args().to_vec();
            rargs[2] = Syntax::node(decl.kind(), dargs);
            let mut fargs = f.args().to_vec();
            fargs[1] = Syntax::node(rest.kind(), rargs);
            out.push(Syntax::node(f.kind(), fargs));
        }
        let mut fargs = fields.args().to_vec();
        fargs[0] = Syntax::node(list.kind(), out);
        let mut args = stx.args().to_vec();
        args[2] = Syntax::node(fields.kind(), fargs);
        Ok(Syntax::node(stx.kind(), args))
    }
}
