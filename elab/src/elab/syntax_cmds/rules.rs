//! `macro_rules` (Lean's `elabMacroRules`) and the `aux_def` declarations it and `notation` make
//! (`elabAuxDef`): the definition's name as stock's declaration name generator makes it, and its value, the
//! alternatives' syntax match elaborated by the term elaborator.
use super::cmd::{attr_kind, private_name};
use super::quot::{Pat, Q};
use super::{Host, Out, R, arg, ident, is_none};
use crate::env::Const;
use crate::name::{Name, Part};
use crate::modules::Exported;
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
    let q = Q::new(&mut *h);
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

/// A `macro_rules` command. Without `(kind := k)`, `expandNoKindMacroRulesAux`: the alternatives of the first
/// one's kind make a `macro_rules (kind := k)` command, the others again a `macro_rules` command, each with the
/// command's doc comment and attributes.
pub fn macro_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, &arg(stx, 2));
    let alts: Vec<Stx> = arg(&arg(stx, 5), 0).args().to_vec();
    let opt_kind = arg(stx, 4);
    let mut groups: Vec<(Name, Vec<Stx>)> = Vec::new();
    if is_none(h, &opt_kind) {
        let mut rest = alts;
        while !rest.is_empty() {
            let mut k = alt_kind(h, &rest[0])?;
            if h.st_ref().names.last_str(k) == Some("antiquot") {
                k = h.st_ref().names.prefix(k);
            }
            if h.st_ref().names.display(k) == "choice" {
                return Err("invalid macro_rules alternative, multiple interpretations for pattern".into());
            }
            let (mut of_k, mut others) = (Vec::new(), Vec::new());
            for a in rest {
                let ak = alt_kind(h, &a)?;
                if check_rule_kind(h, ak, k) { of_k.push(a) } else { others.push(a) }
            }
            // `macro_rules (kind := k)` resolves `k` again.
            groups.push((resolve_syntax_kind(h, k)?, of_k));
            rest = others;
        }
    } else {
        let id = ident(&arg(&opt_kind, 3)).ok_or("unsupported syntax")?;
        if alts.len() == 1 && matches!(super::quot::alt_pats(&alts[0])?.as_slice(), [Stx::Ident(..)]) {
            return Err("macro_rules (kind := k) | x => rhs".into());
        }
        groups.push((resolve_syntax_kind(h, id)?, alts));
    }
    // Several kinds make a command each, whose error is logged.
    let several = groups.len() > 1;
    for (k, alts) in groups {
        let r = (|| {
            // `elabMacroRulesAux`.
            for a in &alts {
                let ak = alt_kind(h, a)?;
                if !check_rule_kind(h, ak, k) {
                    return Err(format!("macro_rules alternative of kind `{}`", h.st_ref().names.display(ak)));
                }
            }
            let mut q = Q::new(&mut *h);
            let mut compiled = Vec::new();
            // The alternatives with one pattern and a syntax quotation on the right, for native expansion.
            let mut pure = Some(Vec::new());
            for alt in &alts {
                let pats = super::quot::alt_pats(alt)?.iter().map(|p| q.pat_pub(p)).collect::<R<Vec<_>>>()?;
                let rhs_stx = arg(alt, 3);
                pure = match (pure, pats.as_slice()) {
                    (Some(mut v), [p]) if q.is_quot(&rhs_stx) => {
                        v.push((p.clone(), q.quot_content_pub(&rhs_stx)));
                        Some(v)
                    }
                    _ => None,
                };
                let rhs = q.conv(&rhs_stx)?;
                compiled.push((pats, rhs));
            }
            let name = rules(h, kind, k, compiled, &arg(stx, 1), out)?;
            if let Some(alts) = pure {
                native(h, kind, k, &alts, out);
            }
            out.decorate(h, name, &arg(stx, 0), &arg(stx, 1));
            Ok(())
        })();
        if several { out.log(r) } else { r? }
    }
    Ok(())
}

/// `elabMacroRulesAux`: the macro of kind `k` whose alternatives are `alts`,
/// `fun $alts:matchAlt* | _ => no_error_if_unused% throw Lean.Macro.Exception.unsupportedSyntax`.
pub fn rules<H: Host>(h: &mut H, kind: Kind, k: Name, mut alts: Vec<(Vec<Pat>, Syntax)>, attrs: &Stx, out: &mut Out) -> R<Name> {
    let private = matches!(kind, Kind::Local);
    let mr = h.st().names.of("macroRules");
    let name = aux_def_name(h, &[mr, k], private);
    let mut q = Q::new(&mut *h);
    let x = q.fresh_pub("x");
    let throw = q.throw_unsupported("Lean.Macro.Exception.unsupportedSyntax");
    alts.push((vec![Pat::Hole], throw));
    let body = q.compile(vec![Syntax::ident(x)], alts)?;
    let value = q.fun_pub(x, body);
    for (c, exported) in elab_def(h, name, "Lean.Macro", &value, attrs)? {
        if c.name == name { out.add_meta_def(h, c, exported) } else { out.add_const(h, c, exported) }
    }
    out.macros.push((k, name, kind));
    Ok(name)
}

/// The definition `name : ty := value` as `meta def` adds it, after the auxiliary declarations it makes.
pub fn elab_def<H: Host>(h: &mut H, name: Name, ty: &str, value: &Syntax, attrs: &Stx) -> R<Vec<(Const, Exported)>> {
    let ty = h.st().names.of(ty);
    h.elab_value(value, ty, name, attrs)
}

/// The macro of kind `k` whose alternatives are `alts` (a pattern and its quotation's content), for native expansion
/// (`native_macro`) when each alternative is covered and its quotation's variables are its pattern's.
pub fn native<H: Host>(h: &mut H, kind: Kind, k: Name, alts: &[(Pat, Stx)], out: &mut Out) {
    let built = (|| {
        let mut q = Q::new(&mut *h);
        let mut native = Vec::new();
        for (p, t) in alts {
            let p = q.native_pattern(p)?;
            let t = q.native_template(t)?;
            if !super::native_macro::closed(&p, &t) {
                return Err("native macro: a quotation variable the pattern does not bind".to_string());
            }
            native.push((p, t));
        }
        Ok(native)
    })();
    if let Ok(alts) = built {
        out.native_macros.push((kind, super::native_macro::NativeMacro { kind: k, alts }));
    }
}
