//! Auto-param arguments (Lean's `autoParam T tac`): the tactic constant's `Syntax` value, which
//! `evalSyntaxConstant` evaluates, read natively as the constructor terms its weak head normal forms are.
use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Pre, Syntax};
use std::rc::Rc;

/// The constructors a `Syntax` value is built from.
struct Ctors {
    node: Name,
    atom: Name,
    ident: Name,
    missing: Name,
    anonymous: Name,
    str: Name,
    num: Name,
    array_mk: Name,
    nil: Name,
    cons: Name,
    namespace: Name,
    decl: Name,
}

impl<C: Core> Elab<C> {
    /// Lean's `evalSyntaxConstant`: the `Syntax` the closed constant `c` evaluates to.
    pub(super) fn eval_syntax_constant(&mut self, c: Name) -> R<Syntax> {
        let Some(v) = self.m.find(c).and_then(|k| k.value()) else {
            return err(format!("auto-param tactic `{}` is not a definition", self.m.st_ref().names.display(c)));
        };
        let names = &mut self.m.st().names;
        let k = Ctors {
            node: names.of("Lean.Syntax.node"),
            atom: names.of("Lean.Syntax.atom"),
            ident: names.of("Lean.Syntax.ident"),
            missing: names.of("Lean.Syntax.missing"),
            anonymous: names.of("Lean.Name.anonymous"),
            str: names.of("Lean.Name.str"),
            num: names.of("Lean.Name.num"),
            array_mk: names.of("Array.mk"),
            nil: names.of("List.nil"),
            cons: names.of("List.cons"),
            namespace: names.of("Lean.Syntax.Preresolved.namespace"),
            decl: names.of("Lean.Syntax.Preresolved.decl"),
        };
        self.quoted_syntax(&k, v)
    }

    /// The weak head normal form of `e` as a constructor and its fields.
    fn quoted_ctor(&mut self, e: Expr) -> R<(Name, Vec<Expr>)> {
        let w = self.m.whnf(e);
        let (f, args) = self.m.st_ref().app_args(w);
        match self.m.st_ref().const_name(f) {
            Some(c) => Ok((c, args.to_vec())),
            None => err("auto-param tactic value is not a closed constructor term"),
        }
    }

    fn quoted_syntax(&mut self, k: &Ctors, e: Expr) -> R<Syntax> {
        let (c, a) = self.quoted_ctor(e)?;
        if c == k.node && a.len() == 3 {
            let kind = self.quoted_name(k, a[1])?;
            let mut args = Vec::new();
            for x in self.quoted_array(k, a[2])? {
                args.push(self.quoted_syntax(k, x)?);
            }
            Ok(Syntax::node(kind, args))
        } else if c == k.atom && a.len() == 2 {
            let s = self.quoted_string(a[1])?;
            Ok(Syntax::atom(&s))
        } else if c == k.ident && a.len() == 4 {
            let n = self.quoted_name(k, a[2])?;
            let mut pre = Vec::new();
            for p in self.quoted_list(k, a[3])? {
                pre.push(self.quoted_preresolved(k, p)?);
            }
            Ok(Syntax(Rc::new(Node::Ident(n, pre))))
        } else if c == k.missing {
            Ok(Syntax::missing())
        } else {
            err(format!("auto-param tactic value has `{}` where a Syntax is expected", self.m.st_ref().names.display(c)))
        }
    }

    fn quoted_preresolved(&mut self, k: &Ctors, e: Expr) -> R<Pre> {
        let (c, a) = self.quoted_ctor(e)?;
        if c == k.namespace && a.len() == 1 {
            Ok(Pre::Namespace(self.quoted_name(k, a[0])?))
        } else if c == k.decl && a.len() == 2 {
            let d = self.quoted_name(k, a[0])?;
            let mut fs = Vec::new();
            for f in self.quoted_list(k, a[1])? {
                fs.push(self.quoted_string(f)?.into());
            }
            Ok(Pre::Decl(d, fs))
        } else {
            err("auto-param tactic value has an unexpected preresolved name")
        }
    }

    fn quoted_name(&mut self, k: &Ctors, e: Expr) -> R<Name> {
        let (c, a) = self.quoted_ctor(e)?;
        if c == k.anonymous {
            Ok(Name::ANON)
        } else if c == k.str && a.len() == 2 {
            let p = self.quoted_name(k, a[0])?;
            let s = self.quoted_string(a[1])?;
            Ok(self.m.st().names.str(p, &s))
        } else if c == k.num && a.len() == 2 {
            let p = self.quoted_name(k, a[0])?;
            let w = self.m.whnf(a[1]);
            match self.m.st_ref().get(w) {
                E::Nat(i) => Ok(self.m.st().names.num(p, i)),
                _ => err("auto-param tactic value has a name component that is not a literal"),
            }
        } else {
            err("auto-param tactic value has an unexpected name")
        }
    }

    fn quoted_string(&mut self, e: Expr) -> R<String> {
        let w = self.m.whnf(e);
        match self.m.st_ref().get(w) {
            E::Str(i) => Ok(self.m.st_ref().ex.strs[i as usize].to_string()),
            _ => err("auto-param tactic value has a string that is not a literal"),
        }
    }

    fn quoted_array(&mut self, k: &Ctors, e: Expr) -> R<Vec<Expr>> {
        let (c, a) = self.quoted_ctor(e)?;
        if c != k.array_mk || a.len() != 2 {
            return err("auto-param tactic value has an unexpected array");
        }
        self.quoted_list(k, a[1])
    }

    fn quoted_list(&mut self, k: &Ctors, mut e: Expr) -> R<Vec<Expr>> {
        let mut out = Vec::new();
        loop {
            let (c, a) = self.quoted_ctor(e)?;
            if c == k.nil {
                return Ok(out);
            }
            if c != k.cons || a.len() != 3 {
                return err("auto-param tactic value has an unexpected list");
            }
            out.push(a[1]);
            e = a[2];
        }
    }
}
