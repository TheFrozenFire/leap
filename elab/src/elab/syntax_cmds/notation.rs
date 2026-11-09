//! `notation` (Lean's `elabNotation`), the mixfix commands (`expandMixfix`) and `macro` (`elabMacro`): the
//! `syntax` command each makes, elaborated by [`cmd::elab_syntax`], and the `macro_rules` and unexpander it
//! makes, which need syntax quotations.
use super::cmd::{SyntaxCmd, attr_kind, elab_syntax};
use super::descr::eval_num;
use super::{Host, Out, R, arg, ident, is_none, kind_is, str_lit};
use crate::parse::stx::{Info, Stx};

fn node<H: Host>(h: &mut H, kind: &str, args: Vec<Stx>) -> Stx {
    let k = h.st().names.of(kind);
    Stx::node(k, args)
}
fn atom(s: &str) -> Stx {
    Stx::Atom(Info::None, s.into())
}
fn mk_ident<H: Host>(h: &mut H, s: &str) -> Stx {
    let n = h.st().names.of(s);
    Stx::Ident(Info::None, (0, 0), n)
}
fn num<H: Host>(h: &mut H, k: u32) -> Stx {
    node(h, "num", vec![atom(&k.to_string())])
}
fn null<H: Host>(h: &mut H, args: Vec<Stx>) -> Stx {
    node(h, "null", args)
}
/// `$[: $prec]?` with `prec` given.
fn opt_prec_of<H: Host>(h: &mut H, prec: Stx) -> Stx {
    let p = node(h, "Lean.Parser.precedence", vec![atom(":"), prec]);
    null(h, vec![p])
}

/// The parts of a `notation` command.
struct NotationCmd {
    doc: Stx,
    attrs: Stx,
    kind_stx: Stx,
    prec: Stx,
    name: Stx,
    prio: Stx,
    items: Vec<Stx>,
}

/// `expandNotationItemIntoSyntaxItem`.
fn syntax_item<H: Host>(h: &mut H, item: &Stx) -> R<Stx> {
    if kind_is(h, item, "Lean.Parser.Command.identPrec") {
        let term = mk_ident(h, "term");
        return Ok(node(h, "Lean.Parser.Syntax.cat", vec![term, arg(item, 1)]));
    }
    if str_lit(h, item).is_some() {
        return Ok(node(h, "Lean.Parser.Syntax.atom", vec![item.clone()]));
    }
    if kind_is(h, item, "Lean.Parser.Syntax.unicodeAtom") {
        return Ok(item.clone());
    }
    Err("unsupported notation item".into())
}

/// `elabNotation`: the syntax command; its `macro_rules` and unexpander are not produced yet.
fn elab_notation<H: Host>(h: &mut H, c: &NotationCmd, out: &mut Out) -> R<()> {
    let prio = if is_none(h, &c.prio) { 1000 } else { eval_num(h, &arg(&arg(&c.prio, 0), 3), "priority")? };
    let parts = c.items.iter().map(|i| syntax_item(h, i)).collect::<R<Vec<_>>>()?;
    let ps = null(h, parts);
    let term = h.st().names.of("term");
    let kind = attr_kind(h, &c.kind_stx);
    let cmd = SyntaxCmd { doc: c.doc.clone(), attrs: c.attrs.clone(), kind, prec: c.prec.clone(), name: c.name.clone(), prio, ps, cat: term };
    elab_syntax(h, &cmd, out)?;
    out.missing.push("the notation's macro_rules and unexpander (syntax quotations)".into());
    Ok(())
}

/// A `notation` command.
pub fn notation<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let c = NotationCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind_stx: arg(stx, 2), prec: arg(stx, 4), name: arg(stx, 5), prio: arg(stx, 6), items: arg(stx, 7).args().to_vec() };
    elab_notation(h, &c, out)
}

/// A mixfix command (`expandMixfix`): the `notation` it stands for.
pub fn mixfix<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let which = arg(stx, 3).node_kind().map(|k| h.st_ref().names.display(k)).unwrap_or_default();
    let prec_node = arg(stx, 4);
    let prec = arg(&prec_node, 1);
    let op = arg(stx, 7);
    let prec1 = |h: &mut H| -> R<Stx> {
        let p = eval_num(h, &prec, "precedence")?;
        Ok(num(h, p + 1))
    };
    let var = |h: &mut H, name: &str, p: Stx| -> Stx {
        let id = mk_ident(h, name);
        let op = opt_prec_of(h, p);
        node(h, "Lean.Parser.Command.identPrec", vec![id, op])
    };
    let items = match which.as_str() {
        "Lean.Parser.Command.infixl" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", prec.clone()), op, var(h, "rhs", p1)]
        }
        "Lean.Parser.Command.infix" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", p1.clone()), op, var(h, "rhs", p1)]
        }
        "Lean.Parser.Command.infixr" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", p1), op, var(h, "rhs", prec.clone())]
        }
        "Lean.Parser.Command.prefix" => vec![op, var(h, "arg", prec.clone())],
        "Lean.Parser.Command.postfix" => vec![var(h, "arg", prec.clone()), op],
        _ => return Err("unsupported syntax".into()),
    };
    let opt = null(h, vec![prec_node]);
    let c = NotationCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind_stx: arg(stx, 2), prec: opt, name: arg(stx, 5), prio: arg(stx, 6), items };
    elab_notation(h, &c, out)
}

/// Lean's `expandMacros`: every macro of the tree expanded, the result's again until none applies.
fn expand_macros<H: Host>(h: &mut H, stx: &Stx) -> R<Stx> {
    let mut stx = stx.clone();
    for _ in 0..512 {
        match h.expand_macro(&stx) {
            Some(r) => stx = r?,
            None => break,
        }
    }
    match &stx {
        Stx::Node(i, k, a) => {
            let a = a.iter().map(|x| expand_macros(h, x)).collect::<R<Vec<_>>>()?;
            Ok(Stx::Node(*i, *k, a.into()))
        }
        _ => Ok(stx),
    }
}

/// The parser `syntax` of a `macro` argument (`expandMacroArg`'s `mkSyntaxAndPat`): unchanged for named and
/// token arguments, splices and `withPosition`, `group(...)` around other unnamed ones.
fn macro_arg_syntax<H: Host>(h: &mut H, named: bool, stx: &Stx) -> R<Stx> {
    let alias = |h: &H, s: &Stx| -> Option<String> {
        if kind_is(h, s, "Lean.Parser.Syntax.unary") { ident(&arg(s, 0)).map(|n| h.st_ref().names.display(h.st_ref().names.erase_macro_scopes(n))) } else { None }
    };
    let atom_like = kind_is(h, stx, "Lean.Parser.Syntax.atom") || (kind_is(h, stx, "Lean.Parser.Syntax.nonReserved") && str_lit(h, &arg(stx, 1)).is_some());
    let splice = kind_is(h, stx, "Lean.Parser.Syntax.sepBy") || kind_is(h, stx, "Lean.Parser.Syntax.sepBy1") || matches!(alias(h, stx).as_deref(), Some("optional" | "many" | "many1" | "interpolatedStr"));
    if atom_like || splice {
        return Ok(stx.clone());
    }
    if alias(h, stx).as_deref() == Some("withPosition") {
        let inner = arg(&arg(stx, 2), 0);
        let inner = macro_arg_syntax(h, named, &inner)?;
        let wp = arg(stx, 0);
        let body = null(h, vec![inner]);
        return Ok(node(h, "Lean.Parser.Syntax.unary", vec![wp, atom("("), body, atom(")")]));
    }
    if named {
        return Ok(stx.clone());
    }
    let group = mk_ident(h, "group");
    let body = null(h, vec![stx.clone()]);
    Ok(node(h, "Lean.Parser.Syntax.unary", vec![group, atom("("), body, atom(")")]))
}

/// `elabMacro`: the syntax command; its `macro_rules` is not produced yet.
pub fn macro_cmd<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let prio_stx = arg(stx, 6);
    let prio = if is_none(h, &prio_stx) { 1000 } else { eval_num(h, &arg(&arg(&prio_stx, 0), 3), "priority")? };
    let mut parts = Vec::new();
    for a in arg(stx, 7).args() {
        let a = expand_macros(h, a)?;
        let named = !is_none(h, &arg(&a, 0));
        parts.push(macro_arg_syntax(h, named, &arg(&a, 1))?);
    }
    let ps = null(h, parts);
    let tail = arg(stx, 8);
    let cat = ident(&arg(&tail, 1)).ok_or("unsupported syntax")?;
    let cmd = SyntaxCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind: attr_kind(h, &arg(stx, 2)), prec: arg(stx, 4), name: arg(stx, 5), prio, ps, cat };
    elab_syntax(h, &cmd, out)?;
    out.missing.push("the macro's macro_rules (syntax quotations)".into());
    Ok(())
}
