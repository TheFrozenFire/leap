//! `macro_rules` (Lean's `elabMacroRules`) and the `aux_def` declarations it and `notation` make
//! (`elabAuxDef`): the definition's name as stock's declaration name generator makes it, and its value, the
//! alternatives' syntax match elaborated by the term elaborator.
use super::cmd::{attr_kind, private_name};
use super::quot::{Alternative, Pat, Q};
use super::{Host, Out, R, arg, ident, is_none};
use crate::env::Const;
use crate::name::{Name, Part};
use crate::modules::Exported;
use crate::parse::module::Kind;
use crate::parse::stx::Stx;
use crate::syntax::Syntax;

/// The kinds of a `macro_rules` or `elab_rules` command `cmd`'s alternatives `alts`, each with its alternatives:
/// `(kind := k)` resolved, else `expandNoKindMacroRulesAux`'s grouping, the first alternative's kind first.
fn kind_groups<H: Host>(h: &mut H, opt_kind: &Stx, alts: Vec<Stx>, cmd: &str) -> R<Vec<(Name, Vec<Stx>)>> {
    if !is_none(h, opt_kind) {
        let id = ident(&arg(opt_kind, 3)).ok_or("unsupported syntax")?;
        return Ok(vec![(resolve_syntax_kind(h, id)?, alts)]);
    }
    let mut groups = Vec::new();
    let mut rest = alts;
    while !rest.is_empty() {
        let mut k = alt_kind(h, &rest[0])?;
        if h.st_ref().names.last_str(k) == Some("antiquot") {
            k = h.st_ref().names.prefix(k);
        }
        if h.st_ref().names.display(k) == "choice" {
            return Err(format!("invalid {cmd} alternative, multiple interpretations for pattern"));
        }
        let (mut of_k, mut others) = (Vec::new(), Vec::new());
        for a in rest {
            let ak = alt_kind(h, &a)?;
            if check_rule_kind(h, ak, k) { of_k.push(a) } else { others.push(a) }
        }
        // `(kind := k)` resolves `k` again.
        groups.push((resolve_syntax_kind(h, k)?, of_k));
        rest = others;
    }
    Ok(groups)
}

/// Each syntax kind expands to a separate command. Its handlers must be compiled
/// and registered before later groups elaborate quotations of that kind.
fn elab_rule_groups<H: Host>(
    h: &mut H, groups: Vec<(Name, Vec<Stx>)>, out: &mut Out,
    mut elaborate: impl FnMut(&mut H, Name, Vec<Stx>, &mut Out) -> R<()>,
) -> R<()> {
    let several = groups.len() > 1;
    let mut errors = Vec::new();
    for (kind, alts) in groups {
        let r = elaborate(h, kind, alts, out);
        if several {
            if let Err(e) = r.and_then(|()| h.finish_syntax(out)) {
                errors.push(e);
            }
        } else {
            r?;
        }
    }
    out.errors.extend(errors);
    Ok(())
}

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
    if !is_none(h, &opt_kind) && alts.len() == 1 && matches!(super::quot::alt_pats(&alts[0])?.as_slice(), [Stx::Ident(..)]) {
        return Err("macro_rules (kind := k) | x => rhs".into());
    }
    let keyword = arg(stx, 3).to_syntax();
    let null = h.st().names.of("null");
    let explicit_kind = !is_none(h, &opt_kind);
    let selection = if explicit_kind {
        keyword.clone()
    } else {
        let command = Syntax::node(null, vec![keyword.clone(), arg(stx, 5).to_syntax()]);
        Syntax::with_info(crate::syntax::Node::Atom("".into()), command.synth_info())
    };
    let groups = kind_groups(h, &opt_kind, alts, "macro_rules")?;
    elab_rule_groups(h, groups, out, |h, k, alts, out| {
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
            compiled.push(Alternative { patterns: pats, rhs, reference: Some(arg(alt, 0).to_syntax()) });
        }
        let name = rules(h, kind, k, compiled, &arg(stx, 1), out)?;
        let mut span = if explicit_kind {
            vec![arg(stx, 0).to_syntax(), arg(stx, 1).to_syntax(), keyword.clone()]
        } else {
            vec![keyword.clone()]
        };
        span.extend(alts.iter().map(Stx::to_syntax));
        out.ranges.push((name, Syntax::node(null, span), selection.clone()));
        if let Some(alts) = pure {
            native(h, kind, k, name, &alts, out);
        }
        out.decorate(h, name, &arg(stx, 0), &arg(stx, 1));
        Ok(())
    })
}

/// `elabMacroRulesAux`: the macro of kind `k` whose alternatives are `alts`,
/// `fun $alts:matchAlt* | _ => no_error_if_unused% throw Lean.Macro.Exception.unsupportedSyntax`.
pub fn rules<H: Host>(h: &mut H, kind: Kind, k: Name, mut alts: Vec<Alternative>, attrs: &Stx, out: &mut Out) -> R<Name> {
    let private = matches!(kind, Kind::Local);
    let mr = h.st().names.of("macroRules");
    let name = aux_def_name(h, &[mr, k], private);
    let mut q = Q::new(&mut *h);
    let x = q.fresh_pub("x");
    let throw = q.throw_unsupported("Lean.Macro.Exception.unsupportedSyntax");
    alts.push(Alternative::generated(vec![Pat::Hole], throw));
    let body = q.compile_alternatives(vec![Syntax::ident(x)], alts)?;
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
pub fn native<H: Host>(h: &mut H, kind: Kind, k: Name, decl: Name, alts: &[(Pat, Stx)], out: &mut Out) {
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
        out.native_macros.push((kind, super::native_macro::NativeMacro { kind: k, decl, alts }));
    }
}

/// An `elab_rules` command (Lean's `elabElabRules`): the alternatives grouped by kind as `macro_rules`' are, each
/// group `elabElabRulesAux`'s.
pub fn elab_rules<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let kind = attr_kind(h, &arg(stx, 2));
    let alts: Vec<Stx> = arg(&arg(stx, 7), 0).args().to_vec();
    let opt_ident = |h: &mut H, s: Stx| if is_none(h, &s) { None } else { ident(&arg(&s, 1)) };
    let cat = opt_ident(h, arg(stx, 5));
    let expty = opt_ident(h, arg(stx, 6));
    let groups = kind_groups(h, &arg(stx, 4), alts, "elab_rules")?;
    elab_rule_groups(h, groups, out, |h, k, alts, out| {
        for a in &alts {
            let ak = alt_kind(h, a)?;
            if !check_rule_kind(h, ak, k) {
                return Err(format!("invalid elab_rules alternative, unexpected syntax node kind `{}`", h.st_ref().names.display(ak)));
            }
        }
        let mut q = Q::new(&mut *h);
        let mut compiled = Vec::new();
        for alt in &alts {
            let pats = super::quot::alt_pats(alt)?.iter().map(|p| q.pat_pub(p)).collect::<R<Vec<_>>>()?;
            let rhs = q.conv(&arg(alt, 3))?;
            compiled.push(Alternative { patterns: pats, rhs, reference: Some(arg(alt, 0).to_syntax()) });
        }
        elab_aux(h, kind, &arg(stx, 2), k, cat, expty, compiled, &arg(stx, 0), &arg(stx, 1), out)
    })
}

/// `elabElabRulesAux` on the compiled alternatives `alts` of kind `k`: `aux_def elabRules k : ty := value` with the
/// elaborator type and attribute of category `cat` (`term` when only `expty` is given), after the attributes
/// `attrs` given, of the attribute kind `attr_kind`.
#[allow(clippy::too_many_arguments)]
pub fn elab_aux<H: Host>(h: &mut H, kind: Kind, attr_kind: &Stx, k: Name, cat: Option<Name>, expty: Option<Name>,
    mut alts: Vec<Alternative>, doc: &Stx, attrs: &Stx, out: &mut Out) -> R<()> {
    let cat = match (cat, expty) {
        (Some(c), _) => h.st_ref().names.display(h.st_ref().names.erase_macro_scopes(c)),
        (None, Some(_)) => "term".to_string(),
        (None, None) => return Err("invalid elab_rules command, specify category using `elab_rules : <cat> ...`".into()),
    };
    let (attr, ty) = match cat.as_str() {
        "term" => ("term_elab", "Lean.Elab.Term.TermElab"),
        "command" => ("command_elab", "Lean.Elab.Command.CommandElab"),
        "tactic" | "conv" => ("tactic", "Lean.Elab.Tactic.Tactic"),
        "doElem" => return Err("elab_rules : doElem: not ported yet".into()),
        c => return Err(format!("unsupported syntax category `{c}`")),
    };
    if expty.is_some() && cat != "term" {
        return Err(format!("syntax category `{cat}` does not support expected type specification"));
    }
    let mut q = Q::new(&mut *h);
    let stx = q.fresh_pub("stx");
    let throw = q.capp("Lean.Elab.throwUnsupportedSyntax", vec![]);
    alts.push(Alternative::generated(vec![Pat::Hole], throw));
    let body = q.compile_alternatives(vec![Syntax::ident(stx)], alts)?;
    let value = if cat == "term" {
        // `fun stx expectedType? => Lean.Elab.Term.withExpectedType expectedType? fun e => match stx with …`, or
        // `fun stx _ => match stx with …`.
        let e = q.fresh_pub("expectedType?");
        let body = match expty {
            Some(id) => {
                let f = q.fun_pub(id, body);
                q.capp("Lean.Elab.Term.withExpectedType", vec![Syntax::ident(e), f])
            }
            None => body,
        };
        let f = q.fun_pub(e, body);
        q.fun_pub(stx, f)
    } else {
        q.fun_pub(stx, body)
    };
    let er = h.st().names.of("elabRules");
    let name = aux_def_name(h, &[er, k], matches!(kind, Kind::Local));
    for (c, exported) in elab_def(h, name, ty, &value, attrs)? {
        if c.name == name { out.add_meta_def(h, c, exported) } else { out.add_const(h, c, exported) }
    }
    let attrs = with_attribute(h, attrs, attr_kind, attr, k);
    out.decorate(h, name, doc, &attrs);
    Ok(())
}

/// The optional attributes `attrs` with the instance `attr_kind attr k` last.
fn with_attribute<H: Host>(h: &mut H, attrs: &Stx, attr_kind: &Stx, attr: &str, k: Name) -> Stx {
    let node = |h: &mut H, kind: &str, args: Vec<Stx>| {
        let n = h.st().names.of(kind);
        Stx::node(n, args)
    };
    let id = |n: Name| Stx::Ident(crate::parse::stx::Info::None, (0, 0), n, Vec::new());
    let a = h.st().names.of(attr);
    let k_arg = node(h, "null", vec![id(k)]);
    let simple = node(h, "Lean.Parser.Attr.simple", vec![id(a), k_arg]);
    let inst = node(h, "Lean.Parser.Term.attrInstance", vec![attr_kind.clone(), simple]);
    let atom = |s: &str| Stx::Atom(crate::parse::stx::Info::None, s.into());
    let (open, mut insts, close) = if is_none(h, attrs) {
        (atom("@["), Vec::new(), atom("]"))
    } else {
        let a = arg(attrs, 0);
        (arg(&a, 0), arg(&a, 1).args().to_vec(), arg(&a, 2))
    };
    if !insts.is_empty() {
        insts.push(atom(","));
    }
    insts.push(inst);
    let insts = node(h, "null", insts);
    let a = node(h, "Lean.Parser.Term.attributes", vec![open, insts, close]);
    node(h, "null", vec![a])
}
