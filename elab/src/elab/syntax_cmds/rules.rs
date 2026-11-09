//! `macro_rules` (Lean's `elabMacroRules`) and the `aux_def` declarations it and `notation` make
//! (`elabAuxDef`): the definition's name as stock's declaration name generator makes it, and its value, the
//! alternatives' syntax match elaborated by the term elaborator.
use super::cmd::{attr_kind, private_name};
use super::quot::{Pat, Q};
use super::{Host, Out, R, arg, ident, is_none};
use crate::env::{Const, Hints, Kind as CKind};
use crate::expr::E;
use crate::name::{Name, Part};
use crate::parse::module::Kind;
use crate::parse::stx::Stx;
use crate::syntax::Syntax;

/// `elabAuxDef`'s name: `_aux_<module>___<suggestions>_<i>` in the current namespace, the first index
/// without a conflict; private when `private`.
pub fn aux_def_name<H: Host>(h: &mut H, suggestions: &[Name], private: bool) -> Name {
    let names = &h.st_ref().names;
    let mut comps: Vec<String> = vec!["_aux".into()];
    let module = h.module();
    let part = |p: Part| match p {
        Part::Str(s) => names.sym_str(s).to_string(),
        Part::Num(k) => k.to_string(),
    };
    comps.extend(names.parts(module).into_iter().map(part));
    comps.push("_".into());
    for s in suggestions {
        let s = names.erase_macro_scopes(*s);
        comps.extend(names.parts(s).into_iter().map(part));
    }
    let infix = comps.join("_");
    let ns = h.namespace();
    let mut i = 1;
    loop {
        let base = format!("{infix}_{i}");
        let n = {
            let names = &mut h.st().names;
            names.str(ns, &base)
        };
        let p = private_name(h, n);
        if h.find(n).is_none() && h.find(p).is_none() {
            return if private { p } else { n };
        }
        i += 1;
    }
}

/// `checkRuleKind`.
fn check_rule_kind<H: Host>(h: &mut H, actual: Name, expected: Name) -> bool {
    let anti = h.st().names.str(expected, "antiquot");
    actual == expected || actual == anti
}

/// `resolveSyntaxKind`: `k` in the innermost enclosing namespace where it is a node kind.
fn resolve_syntax_kind<H: Host>(h: &mut H, k: Name) -> R<Name> {
    let mut ns = h.namespace();
    loop {
        let n = h.st().names.append(ns, k);
        if h.is_node_kind(n) {
            return Ok(n);
        }
        if ns.is_anon() {
            return Err(format!("invalid syntax node kind `{}`", h.st_ref().names.display(k)));
        }
        ns = h.st_ref().names.prefix(ns);
    }
}

/// The kind of an alternative's first pattern's quotation (`inferMacroRulesAltKind`).
fn alt_kind<H: Host>(h: &mut H, alt: &Stx) -> R<Name> {
    let pat = super::quot::alt_pats(alt)?.into_iter().next().ok_or("unsupported syntax")?;
    let q = Q { h: &mut *h };
    if !q.is_quot(&pat) {
        return Err(format!("macro_rules alternative whose pattern is no quotation ({})", q.kind_pub(&pat)));
    }
    let content = q.quot_content_pub(&pat);
    Ok(match &content {
        Stx::Ident(..) => h.st().names.of("ident"),
        Stx::Atom(_, v) => {
            let v = v.to_string();
            h.st().names.str(Name::ANON, &v)
        }
        Stx::Missing => h.st().names.of("missing"),
        Stx::Node(_, k, _) => *k,
    })
}

/// A `macro_rules` command.
pub fn macro_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, &arg(stx, 2));
    let alts: Vec<Stx> = arg(&arg(stx, 5), 0).args().to_vec();
    let opt_kind = arg(stx, 4);
    let k = if is_none(h, &opt_kind) {
        // `expandNoKindMacroRulesAux`: the first alternative's kind, the others of that kind with it.
        let mut k = alt_kind(h, &alts[0])?;
        if h.st_ref().names.last_str(k) == Some("antiquot") {
            k = h.st_ref().names.prefix(k);
        }
        if h.st_ref().names.display(k) == "choice" {
            return Err("invalid macro_rules alternative, multiple interpretations for pattern".into());
        }
        for a in &alts {
            let ak = alt_kind(h, a)?;
            if !check_rule_kind(h, ak, k) {
                return Err("macro_rules with alternatives of several kinds".into());
            }
        }
        k
    } else {
        let id = ident(&arg(&opt_kind, 3)).ok_or("unsupported syntax")?;
        if alts.len() == 1 && matches!(super::quot::alt_pats(&alts[0])?.as_slice(), [Stx::Ident(..)]) {
            return Err("macro_rules (kind := k) | x => rhs".into());
        }
        let k = resolve_syntax_kind(h, id)?;
        for a in &alts {
            let ak = alt_kind(h, a)?;
            if !check_rule_kind(h, ak, k) {
                return Err(format!("macro_rules alternative of kind `{}`", h.st_ref().names.display(ak)));
            }
        }
        k
    };
    let mut q = Q { h: &mut *h };
    let mut compiled = Vec::new();
    for alt in &alts {
        let pats = super::quot::alt_pats(alt)?.iter().map(|p| q.pat_pub(p)).collect::<R<Vec<_>>>()?;
        let rhs = q.conv(&arg(alt, 3))?;
        compiled.push((pats, rhs));
    }
    let name = rules(h, kind, k, compiled, out)?;
    out.decorate(h, name, &arg(stx, 0), &arg(stx, 1));
    Ok(())
}

/// `elabMacroRulesAux`: the macro of kind `k` whose alternatives are `alts`,
/// `fun $alts:matchAlt* | _ => no_error_if_unused% throw Lean.Macro.Exception.unsupportedSyntax`.
pub fn rules<H: Host>(h: &mut H, kind: Kind, k: Name, mut alts: Vec<(Vec<Pat>, Syntax)>, out: &mut Out) -> R<Name> {
    let private = matches!(kind, Kind::Local);
    let mr = h.st().names.of("macroRules");
    let name = aux_def_name(h, &[mr, k], private);
    let mut q = Q { h: &mut *h };
    let x = q.fresh_pub("x");
    let throw = q.throw_unsupported("Lean.Macro.Exception.unsupportedSyntax");
    alts.push((vec![Pat::Hole], throw));
    let body = q.compile(vec![Syntax::ident(x)], alts)?;
    let value = q.fun_pub(x, body);
    let c = elab_def(h, name, "Lean.Macro", &value)?;
    out.consts.push(c);
    out.macros.push((k, name, kind));
    Ok(name)
}

/// A definition of type `ty` whose value is `value` elaborated, as `meta def` adds it.
pub fn elab_def<H: Host>(h: &mut H, name: Name, ty: &str, value: &Syntax) -> R<Const> {
    let ty_n = h.st().names.of(ty);
    let ty_e = h.st().cnst(ty_n, &[]);
    let v = h.elab_value(value, ty_e)?;
    let mut stack = vec![v];
    let mut seen = rustc_hash::FxHashSet::default();
    let mut height = 0;
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match h.st_ref().get(e) {
            E::Const(c, _) => {
                if let Some(CKind::Def { hints: Hints::Regular(k), .. }) = h.find(c).map(|c| &c.kind) {
                    height = height.max(*k);
                }
            }
            E::App(f, a) => stack.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
            E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    Ok(Const { name, lparams: Vec::new(), ty: ty_e, kind: CKind::Def { value: v, hints: Hints::Regular(height + 1) }, unsafe_: false })
}
