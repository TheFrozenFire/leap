//! Auto-param arguments (Lean's `autoParam T tac`): the tactic constant's `Syntax` value, which
//! `evalSyntaxConstant` evaluates, read natively from the terms `quoteAutoTactic` builds it of.
use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};
use std::rc::Rc;

/// The constants of `quoteAutoTactic`'s terms and of the `ToExpr` instances it uses.
struct Quote {
    node: Name,
    atom: Name,
    mk_atom: Name,
    ident: Name,
    missing: Name,
    anonymous: Name,
    str: Name,
    num: Name,
    mk_str: Name,
    mk_num: Name,
    mk_str_n: Vec<Name>,
    array_empty: Name,
    array_push: Name,
    nil: Name,
    cons: Name,
    namespace: Name,
    decl: Name,
    of_nat: Name,
}

impl<C: Core> Elab<C> {
    /// Lean's `evalSyntaxConstant`: the `Syntax` the closed constant `c` evaluates to.
    pub(super) fn eval_syntax_constant(&mut self, c: Name) -> R<Syntax> {
        let Some(v) = self.m.find(c).and_then(|k| k.value()) else {
            return err(format!("auto-param tactic `{}` is not a definition", self.m.st_ref().names.display(c)));
        };
        let names = &mut self.m.st().names;
        let q = Quote {
            node: names.of("Lean.Syntax.node"),
            atom: names.of("Lean.Syntax.atom"),
            mk_atom: names.of("Lean.mkAtom"),
            ident: names.of("Lean.Syntax.ident"),
            missing: names.of("Lean.Syntax.missing"),
            anonymous: names.of("Lean.Name.anonymous"),
            str: names.of("Lean.Name.str"),
            num: names.of("Lean.Name.num"),
            mk_str: names.of("Lean.Name.mkStr"),
            mk_num: names.of("Lean.Name.mkNum"),
            mk_str_n: (1..=8).map(|i| names.of(&format!("Lean.Name.mkStr{i}"))).collect(),
            array_empty: names.of("Array.empty"),
            array_push: names.of("Array.push"),
            nil: names.of("List.nil"),
            cons: names.of("List.cons"),
            namespace: names.of("Lean.Syntax.Preresolved.namespace"),
            decl: names.of("Lean.Syntax.Preresolved.decl"),
            of_nat: names.of("OfNat.ofNat"),
        };
        self.quoted_syntax(&q, v)
    }

    /// The head constant of `e` and its arguments.
    fn quoted_app(&self, e: Expr) -> R<(Name, Vec<Expr>)> {
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().const_name(f) {
            Some(c) => Ok((c, args.to_vec())),
            None => err("auto-param tactic value is not a quoted Syntax term"),
        }
    }

    fn unexpected<T>(&self, what: &str, c: Name) -> R<T> {
        err(format!("auto-param tactic value has `{}` where {what} is expected", self.m.st_ref().names.display(c)))
    }

    fn quoted_syntax(&mut self, q: &Quote, e: Expr) -> R<Syntax> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.node && a.len() == 3 {
            let kind = self.quoted_name(q, a[1])?;
            let mut args = Vec::new();
            for x in self.quoted_array(q, a[2])? {
                args.push(self.quoted_syntax(q, x)?);
            }
            Ok(Syntax::node(kind, args))
        } else if c == q.mk_atom && a.len() == 1 || c == q.atom && a.len() == 2 {
            let s = self.quoted_string(a[a.len() - 1])?;
            Ok(Syntax::atom(&s))
        } else if c == q.ident && a.len() == 4 {
            let n = self.quoted_name(q, a[2])?;
            let mut pre = Vec::new();
            for p in self.quoted_list(q, a[3])? {
                pre.push(self.quoted_preresolved(q, p)?);
            }
            Ok(Syntax(Rc::new(Node::Ident(n, pre))))
        } else if c == q.missing {
            Ok(Syntax::missing())
        } else {
            self.unexpected("a Syntax", c)
        }
    }

    fn quoted_preresolved(&mut self, q: &Quote, e: Expr) -> R<Pre> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.namespace && a.len() == 1 {
            Ok(Pre::Namespace(self.quoted_name(q, a[0])?))
        } else if c == q.decl && a.len() == 2 {
            let d = self.quoted_name(q, a[0])?;
            let mut fs = Vec::new();
            for f in self.quoted_list(q, a[1])? {
                fs.push(self.quoted_string(f)?.into());
            }
            Ok(Pre::Decl(d, fs))
        } else {
            self.unexpected("a preresolved name", c)
        }
    }

    /// `ToExpr Name`: `Name.mkStr1` … `Name.mkStr8` of strings, else a `Name.mkStr`/`Name.mkNum` chain.
    fn quoted_name(&mut self, q: &Quote, e: Expr) -> R<Name> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.anonymous {
            Ok(Name::ANON)
        } else if (c == q.str || c == q.mk_str) && a.len() == 2 {
            let p = self.quoted_name(q, a[0])?;
            let s = self.quoted_string(a[1])?;
            Ok(self.m.st().names.str(p, &s))
        } else if (c == q.num || c == q.mk_num) && a.len() == 2 {
            let p = self.quoted_name(q, a[0])?;
            let i = self.quoted_nat(q, a[1])?;
            Ok(self.m.st().names.num(p, i))
        } else if let Some(i) = q.mk_str_n.iter().position(|&m| m == c)
            && a.len() == i + 1
        {
            let mut n = Name::ANON;
            for &s in &a {
                let s = self.quoted_string(s)?;
                n = self.m.st().names.str(n, &s);
            }
            Ok(n)
        } else {
            self.unexpected("a name", c)
        }
    }

    /// `ToExpr Nat`: a literal, or `OfNat.ofNat Nat n _` of one.
    fn quoted_nat(&self, q: &Quote, e: Expr) -> R<u64> {
        let st = self.m.st_ref();
        let (f, a) = st.app_args(e);
        let lit = if st.const_name(f) == Some(q.of_nat) && a.len() == 3 { a[1] } else { e };
        match st.get(lit) {
            E::Nat(i) => Ok(i),
            _ => err("auto-param tactic value has a natural number that is not a literal"),
        }
    }

    fn quoted_string(&self, e: Expr) -> R<String> {
        match self.m.st_ref().get(e) {
            E::Str(i) => Ok(self.m.st_ref().ex.strs[i as usize].to_string()),
            _ => err("auto-param tactic value has a string that is not a literal"),
        }
    }

    /// `Array.push (… (Array.push (Array.empty T) x₁) …) xₙ`.
    fn quoted_array(&self, q: &Quote, e: Expr) -> R<Vec<Expr>> {
        let (c, a) = self.quoted_app(e)?;
        if c == q.array_empty && a.len() == 1 {
            Ok(Vec::new())
        } else if c == q.array_push && a.len() == 3 {
            let mut xs = self.quoted_array(q, a[1])?;
            xs.push(a[2]);
            Ok(xs)
        } else {
            self.unexpected("an array", c)
        }
    }

    fn quoted_list(&self, q: &Quote, mut e: Expr) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        loop {
            let (c, a) = self.quoted_app(e)?;
            if c == q.nil {
                return Ok(out);
            }
            if c != q.cons || a.len() != 3 {
                return self.unexpected("a list", c);
            }
            out.push(a[1]);
            e = a[2];
        }
    }
}
