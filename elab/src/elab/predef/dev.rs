//! Development corpus for the definition machinery, independent of the front end: a structurally recursive
//! constant's `_sunfold` holds its pre-definition value (recursive calls as constants, nested proofs abstracted), so
//! `add_pre_definitions` can run on stock's pre-definition and the gate compares the constants it makes with
//! stock's. The constants under the target that value mentions (matchers, abstracted proofs) are copied from stock
//! as auxiliary declarations, standing in for the front end's.
use super::super::Elab;
use super::{Modifiers, PreDef, TerminationHints};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::meta::{Meta, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// The constants mentioned by `es` that are strictly under `target`, and those they mention in turn, dependencies
/// first.
fn deps_under(m: &Meta, target: Name, es: &[Expr]) -> Vec<Name> {
    fn visit(m: &Meta, target: Name, e: Expr, out: &mut Vec<Name>, seen: &mut rustc_hash::FxHashSet<Expr>) {
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match m.st.get(e) {
                E::Const(c, _) => {
                    if c != target && m.st.names.is_prefix_of(target, c) && !out.contains(&c) {
                        let Some(k) = m.env.get(c) else { continue };
                        let (ty, v) = (k.ty, k.value());
                        visit(m, target, ty, out, seen);
                        if let Some(v) = v {
                            visit(m, target, v, out, seen);
                        }
                        if !out.contains(&c) {
                            out.push(c);
                        }
                    }
                }
                E::App(f, a) => stack.extend([a, f]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for &e in es {
        visit(m, target, e, &mut out, &mut seen);
    }
    out
}

/// `predef-lines ENV OUT`: a corpus line for each structurally recursive constant of the environment that is not
/// mutually recursive, with `"predefDev": true`.
pub fn lines(m: &mut Meta, out: &str) {
    use std::io::Write;
    let mut names: Vec<Name> = m.info.structural_rec.keys().copied().collect();
    names.sort_by_key(|&n| m.st.names.display(n));
    let mut w = std::io::BufWriter::new(std::fs::File::create(out).expect("out"));
    let mut count = 0;
    for n in names {
        let su = m.st.names.str(n, "_sunfold");
        let f = m.st.names.str(n, "_f");
        let Some(v) = m.env.get(su).and_then(|c| c.value()) else { continue };
        // Mutual recursion: the value mentions another structurally recursive constant.
        let mut others = false;
        let mut stack = vec![v];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match m.st.get(e) {
                E::Const(c, _) => others |= c != n && m.info.structural_rec.contains_key(&c) && m.env.get(m.st.names.str(c, "_sunfold")).is_some(),
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, x, b, _) => stack.extend([t, x, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        if others {
            continue;
        }
        let mut aux = deps_under(m, n, &[v]);
        if m.env.get(f).is_some() {
            aux.push(f);
        }
        let aux: Vec<serde_json::Value> = aux.iter().map(|&a| crate::run::name_json(&m.st.names, a)).collect();
        let line = serde_json::json!({
            "module": "dev",
            "name": crate::run::name_json(&m.st.names, n),
            "kind": "definition",
            "preamble": [],
            "decl": null,
            "aux": aux,
            "predefDev": true,
        });
        writeln!(w, "{line}").unwrap();
        count += 1;
    }
    eprintln!("{count} declarations");
}

impl<C: Core> Elab<C> {
    /// The development driver: stock's pre-definition of `decl_name`, read from its `_sunfold` with `hidden`
    /// lifted, through `add_pre_definitions`.
    pub fn predef_dev(&mut self, hidden: &[Name]) -> R<super::super::decl::Elaborated> {
        let target = self.decl_name;
        self.m.set_hidden(&[]);
        let su = self.m.st().names.str(target, "_sunfold");
        let read = (|| {
            let Some(f) = self.m.find(target).cloned() else { return err("no target") };
            let Some(s) = self.m.find(su).cloned() else { return err("no _sunfold") };
            let Kind::Def { value, .. } = s.kind else { return err("_sunfold is not a definition") };
            let mut deps = Vec::new();
            let mut stack = vec![value];
            let mut seen = rustc_hash::FxHashSet::default();
            while let Some(e) = stack.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match self.m.st_ref().get(e) {
                    E::Const(c, _) => {
                        if c != target && self.m.st_ref().names.is_prefix_of(target, c) && !deps.contains(&c) {
                            let k = self.m.find(c).cloned().expect("dependency");
                            stack.push(k.ty);
                            if let Some(v) = k.value() {
                                stack.push(v);
                            }
                            deps.push(c);
                        }
                    }
                    E::App(f, a) => stack.extend([a, f]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
                    E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
                    E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                    _ => {}
                }
            }
            let consts: Vec<crate::env::Const> = deps.iter().map(|&c| self.m.find(c).cloned().unwrap()).collect();
            Ok((f, value, consts))
        })();
        self.m.set_hidden(hidden);
        let (f, value, mut consts) = read?;
        // Dependencies first: a constant after every constant under the target it mentions.
        let mut ordered: Vec<crate::env::Const> = Vec::new();
        while !consts.is_empty() {
            let names: Vec<Name> = consts.iter().map(|c| c.name).collect();
            let i = (0..consts.len())
                .find(|&i| {
                    let mut es = vec![consts[i].ty];
                    es.extend(consts[i].value());
                    !es.iter().any(|&e| self.mentions_any(e, &names.iter().copied().filter(|&n| n != consts[i].name).collect::<Vec<_>>()))
                })
                .expect("acyclic dependencies");
            ordered.push(consts.remove(i));
        }
        for c in ordered {
            let (value, hints) = match c.kind {
                Kind::Def { value, hints } => (value, Some(hints)),
                Kind::Thm { value } => (value, None),
                _ => return err("unexpected dependency kind"),
            };
            let mi = self.m.info().matchers.get(&c.name).cloned();
            let red = self.m.info().red.get(&c.name).copied();
            self.add_aux_decl(super::super::decl::AuxDecl { name: c.name, lparams: c.lparams, ty: c.ty, value, hints }, mi, red);
        }
        let p = PreDef {
            ref_: Syntax::missing(),
            kind: super::super::decl::DeclKind::Def,
            lparams: f.lparams,
            modifiers: Modifiers::default(),
            name: target,
            binders: Syntax::missing(),
            num_section_vars: 0,
            ty: f.ty,
            value,
            termination: TerminationHints::none(),
        };
        let aux0 = self.aux_decls.len();
        let d = self.add_pre_definitions(vec![p])?;
        // Report where the constants made differ from stock's beyond binder names.
        let mut made: Vec<(Name, Option<Expr>)> = vec![(target, Some(d.value))];
        made.extend(self.aux_decls[aux0..].iter().map(|a| (a.name, a.hints.map(|_| a.value))));
        for (n, v) in made {
            let stock = self.m.env().get(n).and_then(|c| c.value());
            let same = match (v, stock) {
                (Some(a), Some(b)) => alpha_eq(self.m.st_ref(), a, b, &mut rustc_hash::FxHashSet::default()),
                _ => true,
            };
            if !same {
                eprintln!("predef-dev: {} differs from stock beyond binder names", self.m.st_ref().names.display(n));
                if std::env::var_os("LEAP_PREDEF_SHOW").is_some() {
                    let (a, b) = first_diff(self.m.st_ref(), v.unwrap(), stock.unwrap());
                    eprintln!("  ours:  {}\n  stock: {}", self.show(a), self.show(b));
                }
            }
        }
        Ok(d)
    }
}

/// Whether `a` and `b` are equal up to binder names and binder infos.
fn alpha_eq(st: &crate::env::Store, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => alpha_eq(st, f, g, seen) && alpha_eq(st, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq(st, t, u, seen) && alpha_eq(st, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq(st, t, u, seen) && alpha_eq(st, v, w, seen) && alpha_eq(st, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && i == j && alpha_eq(st, x, y, seen),
        (E::MData(_, x), _) => alpha_eq(st, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq(st, a, y, seen),
        _ => false,
    }
}

/// The outermost subterms where `a` and `b` differ beyond binder names (loose bound variables kept).
fn first_diff(st: &crate::env::Store, a: Expr, b: Expr) -> (Expr, Expr) {
    let mut seen = rustc_hash::FxHashSet::default();
    let pairs: Vec<(Expr, Expr)> = match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => vec![(f, g), (x, y)],
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => vec![(t, u), (x, y)],
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => vec![(t, u), (v, w), (x, y)],
        (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => vec![(x, y)],
        _ => vec![],
    };
    for (x, y) in pairs {
        if !alpha_eq(st, x, y, &mut seen) {
            return first_diff(st, x, y);
        }
    }
    (a, b)
}
