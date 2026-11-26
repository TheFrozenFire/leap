//! Lean's expression debug printer (library/print.cpp). Free variables and metavariables print
//! with the names in the input term. Printing needs neither declarations nor assignments.
use super::*;
use super::raw::*;
use lean_rt::name::NameKey;
use lean_rt::prims::num::big;
use std::fmt::Write;

pub(in crate::elab::lean_meta) fn to_string<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_>) -> R<Obj> {
    let mut p = Printer { rt, out: String::new(), bound: Vec::new() };
    p.expr(e)?;
    Ok(Obj::string(&p.out))
}

struct Printer<'a, C: Core> {
    rt: &'a mut Rt<H<C>>,
    out: String,
    /// Named replacements for bound variables, outermost first. An arrow discards its unused binder.
    bound: Vec<Option<Obj>>,
}

/// Names print as their unescaped components. Expression metavariables with numerical roots
/// get the root M (fix_name). Universe metavariables and ordinary names keep their roots.
fn name(out: &mut String, mut n: Ref, fix_numerical_root: bool) {
    let mut parts = Vec::new();
    while !n.is_scalar() {
        parts.push((n.tag(), n.field(1)));
        n = n.field(0);
    }
    if parts.is_empty() { out.push_str("[anonymous]"); }
    for (i, (kind, v)) in parts.into_iter().rev().enumerate() {
        if i != 0 { out.push('.'); }
        if kind == 1 { let s = v.str(); out.push_str(if s.is_empty() { "«»" } else { s }); }
        else if i == 0 && fix_numerical_root { out.push('M'); }
        else { write!(out, "{}", big(v.raw())).unwrap(); }
    }
}

fn root(mut n: Ref) -> Ref {
    while !n.is_scalar() && !n.field(0).is_scalar() { n = n.field(0); }
    n
}

fn escaped(out: &mut String, s: &str) {
    for c in s.chars().take_while(|&c| c != '\0') {
        if c == '"' { out.push('\\'); }
        out.push(c);
    }
}

impl<C: Core> Printer<'_, C> {
    fn tag(&mut self, e: Ref) -> R<usize> { tag_of(self.rt, e) }
    fn get<'e>(&mut self, e: Ref<'e>, i: usize) -> R<Ref<'e>> { field(self.rt, e, i) }

    fn level(&mut self, mut l: Ref, child: bool) -> R<()> {
        let kind = self.tag(l)?;
        let mut base = l;
        let mut offsets = 0;
        while self.tag(base)? == 1 {
            offsets += 1;
            base = self.get(base, 0)?;
        }
        if self.tag(base)? == 0 { write!(self.out, "{offsets}").unwrap(); return Ok(()); }
        let parens = child && matches!(kind, 1..=3);
        if parens { self.out.push('('); }
        match kind {
            1 => { self.out.push_str("succ "); let x = self.get(l, 0)?; self.level(x, true)?; }
            2 | 3 => {
                self.out.push_str(if kind == 2 { "max" } else { "imax" });
                while self.tag(l)? == kind {
                    self.out.push(' ');
                    let a = self.get(l, 0)?;
                    self.level(a, true)?;
                    l = self.get(l, 1)?;
                }
                self.out.push(' ');
                self.level(l, true)?;
            }
            4 | 5 => {
                if kind == 5 { self.out.push('?'); }
                let n = self.get(l, 0)?;
                name(&mut self.out, n, false);
            }
            _ => unreachable!("level constructor"),
        }
        if parens { self.out.push(')'); }
        Ok(())
    }

    fn child(&mut self, e: Ref) -> R<()> {
        let mut inner = e;
        while self.tag(inner)? == PROJ { inner = self.get(inner, 2)?; }
        let parens = matches!(self.tag(inner)?, APP | LAM | FORALL | LET | MDATA);
        if parens { self.out.push('('); }
        self.expr(e)?;
        if parens { self.out.push(')'); }
        Ok(())
    }

    fn arrow(&mut self, e: Ref) -> R<bool> {
        if self.tag(e)? != FORALL || binder_byte(self.rt, e, 3)? != 0 { return Ok(false); }
        let body = self.get(e, 2)?;
        Ok(!has_loose_bvar(self.rt, term(body), 0)?)
    }

    fn bound_name(&self, idx: usize) -> Option<Ref<'_>> {
        self.bound.iter().rev().nth(idx).and_then(|n| n.as_ref()).map(Obj::borrow)
    }

    /// pick_unused_name on the body as it would look after opening the surrounding binders.
    fn fresh(&mut self, base: Ref, body: Ref) -> R<Obj> {
        let mut used = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = vec![(body, 1usize)];
        while let Some((e, depth)) = todo.pop() {
            if !seen.insert((e.addr(), depth)) { continue; }
            match self.tag(e)? {
                CONST => { used.insert(NameKey(root(self.get(e, 0)?).raw())); }
                FVAR => { used.insert(NameKey(self.get(e, 0)?.raw())); }
                BVAR => {
                    let i = self.get(e, 0)?;
                    if i.is_scalar() && i.unbox() >= depth {
                        used.extend(self.bound_name(i.unbox() - depth).map(|n| NameKey(n.raw())));
                    }
                }
                APP => todo.extend([(self.get(e, 0)?, depth), (self.get(e, 1)?, depth)]),
                LAM | FORALL => todo.extend([(self.get(e, 1)?, depth), (self.get(e, 2)?, depth + 1)]),
                LET => todo.extend([(self.get(e, 1)?, depth), (self.get(e, 2)?, depth), (self.get(e, 3)?, depth + 1)]),
                MDATA => todo.push((self.get(e, 1)?, depth)),
                PROJ => todo.push((self.get(e, 2)?, depth)),
                _ => {}
            }
        }
        let root = root(base);
        let base = if !root.is_scalar() && root.tag() == 2 { unsafe { Obj::from_raw(lean_rt::name::mk_name_str(bx(0), "x")) } } else { base.to_owned() };
        let mut chosen = base.clone();
        for i in 1.. {
            if !used.contains(&NameKey(chosen.borrow().raw())) { break; }
            let append = super::super::fun(self.rt, "Lean.Name.appendIndexAfter");
            chosen = owned(self.rt.call_borrowing(append, &[base.borrow().raw() as u64, bx(i) as u64]))?;
        }
        Ok(chosen)
    }

    fn binding(&mut self, mut e: Ref, kind: usize) -> R<()> {
        let outer = self.bound.len();
        self.out.push_str(if kind == LAM { "fun" } else { "forall" });
        while self.tag(e)? == kind && !self.arrow(e)? {
            let bi = binder_byte(self.rt, e, 3)?;
            let (open, close) = match bi { 0 => (" (", ")"), 1 => (" {", "}"), 2 => (" {{", "}}"), _ => (" [", "]") };
            let b = self.get(e, 2)?;
            let binder = self.get(e, 0)?;
            let n = self.fresh(binder, b)?;
            self.out.push_str(open);
            name(&mut self.out, n.borrow(), false);
            self.out.push_str(" : ");
            let t = self.get(e, 1)?;
            self.expr(t)?;
            self.out.push_str(close);
            self.bound.push(Some(n));
            e = b;
        }
        self.out.push_str(if kind == LAM { " => " } else { ", " });
        self.expr(e)?;
        self.bound.truncate(outer);
        Ok(())
    }

    fn expr(&mut self, e: Ref) -> R<()> {
        let kind = self.tag(e)?;
        match kind {
            BVAR => {
                let i = self.get(e, 0)?;
                let bound = if i.is_scalar() { self.bound.iter().rev().nth(i.unbox()).and_then(|n| n.as_ref()) } else { None };
                if let Some(n) = bound { name(&mut self.out, n.borrow(), false); }
                else { write!(self.out, "#{}", big(i.raw()) - self.bound.len()).unwrap(); }
            }
            FVAR | MVAR => {
                let n = self.get(e, 0)?;
                if kind == MVAR { self.out.push('?'); }
                name(&mut self.out, n, kind == MVAR);
            }
            SORT => {
                let l = self.get(e, 0)?;
                match self.tag(l)? {
                    0 => self.out.push_str("Prop"),
                    1 => {
                        let t = self.get(l, 0)?;
                        if self.tag(t)? == 0 { self.out.push_str("Type"); }
                        else { self.out.push_str("Type.{"); self.level(t, false)?; self.out.push('}'); }
                    }
                    _ => { self.out.push_str("Sort.{"); self.level(l, false)?; self.out.push('}'); }
                }
            }
            CONST => {
                let n = self.get(e, 0)?;
                name(&mut self.out, n, false);
                let mut us = self.get(e, 1)?;
                if !us.is_scalar() {
                    self.out.push_str(".{");
                    loop {
                        self.level(us.field(0), false)?;
                        us = us.field(1);
                        if us.is_scalar() { break; }
                        self.out.push_str(", ");
                    }
                    self.out.push('}');
                }
            }
            APP => {
                let mut xs = Vec::new();
                let mut f = e;
                while self.tag(f)? == APP { xs.push(self.get(f, 1)?); f = self.get(f, 0)?; }
                self.child(f)?;
                for x in xs.into_iter().rev() { self.out.push(' '); self.child(x)?; }
            }
            FORALL if self.arrow(e)? => {
                let t = self.get(e, 1)?;
                self.child(t)?;
                self.out.push_str(" -> ");
                self.bound.push(None);
                let b = self.get(e, 2)?;
                if self.arrow(b)? { self.expr(b)?; } else { self.child(b)?; }
                self.bound.pop();
            }
            FORALL | LAM => self.binding(e, kind)?,
            LET => {
                let b = self.get(e, 3)?;
                let binder = self.get(e, 0)?;
                let n = self.fresh(binder, b)?;
                self.out.push_str(if binder_byte(self.rt, e, 4)? != 0 { "have " } else { "let " });
                name(&mut self.out, n.borrow(), false);
                self.out.push_str(" : ");
                let t = self.get(e, 1)?;
                self.expr(t)?;
                self.out.push_str(" := ");
                let v = self.get(e, 2)?;
                self.expr(v)?;
                self.out.push_str("; ");
                self.bound.push(Some(n));
                self.expr(b)?;
                self.bound.pop();
            }
            PROJ => {
                let x = self.get(e, 2)?;
                self.child(x)?;
                let i = self.get(e, 1)?;
                write!(self.out, ".{}", big(i.raw()) + 1u8).unwrap();
            }
            MDATA => {
                self.out.push_str("[mdata ");
                let mut kv = self.get(e, 0)?;
                while !kv.is_scalar() {
                    let p = kv.field(0);
                    name(&mut self.out, p.field(0), false);
                    self.out.push(':');
                    let v = p.field(1);
                    match v.tag() {
                        0 => escaped(&mut self.out, v.field(0).str()),
                        1 => self.out.push(if v.scalar_field::<u8>(0, 0) == 0 { '0' } else { '1' }),
                        2 => name(&mut self.out, v.field(0), false),
                        3 => write!(self.out, "{}", big(v.field(0).raw())).unwrap(),
                        _ => {}
                    }
                    self.out.push(' ');
                    kv = kv.field(1);
                }
                let x = self.get(e, 1)?;
                self.expr(x)?;
                self.out.push(']');
            }
            super::super::handles::tags::LIT => {
                let lit = self.get(e, 0)?;
                let v = lit.field(0);
                if lit.tag() == 0 { write!(self.out, "{}", big(v.raw())).unwrap(); }
                else { self.out.push('"'); escaped(&mut self.out, v.str()); self.out.push('"'); }
            }
            _ => return Err(lean_rt::interp::Trap(format!("unexpected Expr constructor {kind}"))),
        }
        Ok(())
    }
}
