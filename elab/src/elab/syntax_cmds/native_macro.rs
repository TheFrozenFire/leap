//! A module's own macros whose every alternative's right side is a syntax quotation (`notation`, the mixfix
//! commands, `macro`, `macro_rules`). Lean runs the macro the command declares; the module's code is not compiled,
//! so the expansion is the one that macro computes, done natively: the alternatives' patterns tested as Lean's
//! `match_syntax` tests them (`getHeadInfo`), and the quotation built with its antiquotations substituted, each
//! identifier with the expansion's macro scope in the quotation context (`addMacroScope`) and the names the
//! quotation preresolved it to where the macro was declared.
use crate::name::{Name, Names};
use crate::syntax::{Node, Pre, Syntax};
use std::rc::Rc;

/// A pattern of a macro alternative, as Lean's compiled match tests it.
#[derive(Clone, Debug)]
pub enum Pat {
    /// An atom, `_`, or an antiquotation of a syntax category: no test; binds the variable if any.
    Any(Option<Name>),
    /// An antiquotation of node kinds: one of them; binds the variable if any.
    Kinds(Vec<Name>, Option<Name>),
    /// A node of a kind (`isOfKind`), its arguments' patterns tested on `getArg`.
    Node(Name, Vec<Pat>),
    /// A `null` node of exactly as many arguments (`matchesNull`).
    Null(Vec<Pat>),
    /// An identifier, up to macro scopes (`matchesIdent`).
    Ident(Name),
    /// A literal of a kind with its text (`matchesLit`).
    Lit(Name, Rc<str>),
}

/// A quotation's syntax, its antiquotations variables.
#[derive(Clone, Debug)]
pub enum Tmpl {
    Atom(Rc<str>),
    /// An identifier and the names the quotation preresolved it to.
    Ident(Name, Vec<Pre>),
    Node(Name, Vec<Tmpl>),
    Var(Name),
}

/// A macro the module declared, of syntax kind `kind`: its alternatives, tried in order.
#[derive(Clone, Debug)]
pub struct NativeMacro {
    pub decl: Name,
    pub kind: Name,
    pub alts: Vec<(Pat, Tmpl)>,
}

/// `Syntax.getKind`: an identifier's is `ident`, an atom's its text.
fn kind_of(names: &mut Names, s: &Syntax) -> Name {
    match &*s.0 {
        Node::Node(k, _) => *k,
        Node::Ident(..) => names.of("ident"),
        Node::Atom(v) => names.of(v),
        Node::Missing => names.of("missing"),
    }
}

/// Whether `s` matches `p`, the variables it binds pushed to `binds`.
pub fn matches(names: &mut Names, p: &Pat, s: &Syntax, binds: &mut Vec<(Name, Syntax)>) -> bool {
    match p {
        Pat::Any(x) => {
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Kinds(ks, x) => {
            let k = kind_of(names, s);
            if !ks.contains(&k) {
                return false;
            }
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Node(k, ps) => *k == s.kind() && ps.iter().enumerate().all(|(i, p)| matches(names, p, &s.arg(i), binds)),
        Pat::Null(ps) => {
            let null = names.of("null");
            s.kind() == null && s.nargs() == ps.len() && ps.iter().zip(s.args()).all(|(p, a)| matches(names, p, a, binds))
        }
        Pat::Ident(id) => s.ident_name().is_some_and(|n| names.erase_macro_scopes(n) == names.erase_macro_scopes(*id)),
        Pat::Lit(k, v) => {
            *k == s.kind() && s.nargs() == 1 && matches!(&*s.arg(0).0, Node::Atom(a) if a == v)
        }
    }
}

/// The syntax `t` builds with the variables `binds`, each identifier's name given its macro scope by `scoped`.
pub fn instantiate(t: &Tmpl, binds: &[(Name, Syntax)], scoped: &mut dyn FnMut(Name) -> Name) -> Syntax {
    match t {
        Tmpl::Atom(v) => Syntax::of_node(Node::Atom(v.clone())),
        Tmpl::Ident(n, pre) => Syntax::of_node(Node::Ident(scoped(*n), pre.clone())),
        Tmpl::Node(k, args) => Syntax::node(*k, args.iter().map(|a| instantiate(a, binds, scoped)).collect()),
        Tmpl::Var(x) => binds.iter().rev().find(|(y, _)| y == x).map(|(_, s)| s.clone()).expect("a pattern variable"),
    }
}

/// Whether every variable of `t` is one `p` binds.
pub fn closed(p: &Pat, t: &Tmpl) -> bool {
    fn bound(p: &Pat, out: &mut Vec<Name>) {
        match p {
            Pat::Any(x) | Pat::Kinds(_, x) => out.extend(x.iter().copied()),
            Pat::Node(_, ps) | Pat::Null(ps) => ps.iter().for_each(|p| bound(p, out)),
            Pat::Ident(_) | Pat::Lit(..) => {}
        }
    }
    fn uses(t: &Tmpl, vs: &[Name]) -> bool {
        match t {
            Tmpl::Var(x) => vs.contains(x),
            Tmpl::Node(_, ts) => ts.iter().all(|t| uses(t, vs)),
            Tmpl::Atom(_) | Tmpl::Ident(..) => true,
        }
    }
    let mut vs = Vec::new();
    bound(p, &mut vs);
    uses(t, &vs)
}
