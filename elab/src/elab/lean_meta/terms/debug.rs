//! Lean's expression debug printer (library/print.cpp). Free variables and metavariables print
//! with the names in the input term. Printing needs neither declarations nor assignments.
use super::*;
use crate::elab::lean_meta::env::State;
use lean_rt::name::NameKey;
use lean_rt::prims::num::big;
use std::fmt::Write;

pub(in crate::elab::lean_meta) fn to_string<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_>) -> R<Obj> {
    let mut p = Printer { rt, out: String::new(), bound: Vec::new() };
    p.expr(e.raw())?;
    Ok(unsafe { Obj::from_raw(mk_string(&p.out)) })
}

struct Printer<'a, C: Core> {
    rt: &'a mut Rt<H<C>>,
    out: String,
    /// Named replacements for bound variables, outermost first. An arrow discards its unused binder.
    bound: Vec<Option<State>>,
}

/// Names print as their unescaped components. Expression metavariables with numerical roots
/// get the root M (fix_name). Universe metavariables and ordinary names keep their roots.
fn name(out: &mut String, mut n: O, fix_numerical_root: bool) {
    let mut parts = Vec::new();
    unsafe {
        while !is_scalar(n) {
            parts.push((tag(n), ctor_get(n, 1)));
            n = ctor_get(n, 0);
        }
        if parts.is_empty() { out.push_str("[anonymous]"); }
        for (i, (kind, v)) in parts.into_iter().rev().enumerate() {
            if i != 0 { out.push('.'); }
            if kind == 1 { let s = str_ref(v); out.push_str(if s.is_empty() { "«»" } else { s }); }
            else if i == 0 && fix_numerical_root { out.push('M'); }
            else { write!(out, "{}", big(v)).unwrap(); }
        }
    }
}

fn root(mut n: O) -> O {
    unsafe {
        while !is_scalar(n) && !is_scalar(ctor_get(n, 0)) { n = ctor_get(n, 0); }
    }
    n
}

fn escaped(out: &mut String, s: &str) {
    for c in s.chars().take_while(|&c| c != '\0') {
        if c == '"' { out.push('\\'); }
        out.push(c);
    }
}

impl<C: Core> Printer<'_, C> {
    fn tag(&mut self, e: O) -> R<usize> { tag_of(self.rt, e) }
    fn get(&mut self, e: O, i: usize) -> R<O> { field(self.rt, e, i) }

    fn level(&mut self, mut l: O, child: bool) -> R<()> {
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

    fn child(&mut self, e: O) -> R<()> {
        let mut inner = e;
        while self.tag(inner)? == PROJ { inner = self.get(inner, 2)?; }
        let parens = matches!(self.tag(inner)?, APP | LAM | FORALL | LET | MDATA);
        if parens { self.out.push('('); }
        self.expr(e)?;
        if parens { self.out.push(')'); }
        Ok(())
    }

    fn arrow(&mut self, e: O) -> R<bool> {
        if self.tag(e)? != FORALL || binder_byte(self.rt, e, 3)? != 0 { return Ok(false); }
        let body = self.get(e, 2)?;
        Ok(!has_loose_bvar(self.rt, body, 0)?)
    }

    fn bound_name(&self, idx: usize) -> Option<O> {
        self.bound.iter().rev().nth(idx).and_then(|n| n.as_ref()).map(|n| n.0)
    }

    /// pick_unused_name on the body as it would look after opening the surrounding binders.
    fn fresh(&mut self, base: O, body: O) -> R<State> {
        let mut used = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = vec![(body, 1usize)];
        while let Some((e, depth)) = todo.pop() {
            if !seen.insert((e, depth)) { continue; }
            match self.tag(e)? {
                CONST => { used.insert(NameKey(root(self.get(e, 0)?))); }
                FVAR => { used.insert(NameKey(self.get(e, 0)?)); }
                BVAR => {
                    let i = self.get(e, 0)?;
                    if is_scalar(i) && unbx(i) >= depth {
                        used.extend(self.bound_name(unbx(i) - depth).map(NameKey));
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
        let base = if !is_scalar(root) && unsafe { tag(root) } == 2 { State(lean_rt::name::mk_name_str(bx(0), "x")) } else { State::retain(base) };
        let mut chosen = base.clone();
        for i in 1.. {
            if !used.contains(&NameKey(chosen.0)) { break; }
            let append = super::super::fun(self.rt, "Lean.Name.appendIndexAfter");
            chosen = State(self.rt.call_borrowing(append, &[base.0 as u64, bx(i) as u64])? as O);
        }
        Ok(chosen)
    }

    fn binding(&mut self, mut e: O, kind: usize) -> R<()> {
        let outer = self.bound.len();
        self.out.push_str(if kind == LAM { "fun" } else { "forall" });
        while self.tag(e)? == kind && !self.arrow(e)? {
            let bi = binder_byte(self.rt, e, 3)?;
            let (open, close) = match bi { 0 => (" (", ")"), 1 => (" {", "}"), 2 => (" {{", "}}"), _ => (" [", "]") };
            let b = self.get(e, 2)?;
            let binder = self.get(e, 0)?;
            let n = self.fresh(binder, b)?;
            self.out.push_str(open);
            name(&mut self.out, n.0, false);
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

    fn expr(&mut self, e: O) -> R<()> {
        let kind = self.tag(e)?;
        match kind {
            BVAR => {
                let i = self.get(e, 0)?;
                if is_scalar(i) && let Some(n) = self.bound_name(unbx(i)) { name(&mut self.out, n, false); }
                else { write!(self.out, "#{}", big(i) - self.bound.len()).unwrap(); }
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
                if !is_scalar(us) {
                    self.out.push_str(".{");
                    unsafe {
                        loop {
                            self.level(ctor_get(us, 0), false)?;
                            us = ctor_get(us, 1);
                            if is_scalar(us) { break; }
                            self.out.push_str(", ");
                        }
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
                name(&mut self.out, n.0, false);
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
                write!(self.out, ".{}", big(i) + 1u8).unwrap();
            }
            MDATA => {
                self.out.push_str("[mdata ");
                let mut kv = self.get(e, 0)?;
                unsafe {
                    while !is_scalar(kv) {
                        let p = ctor_get(kv, 0);
                        name(&mut self.out, ctor_get(p, 0), false);
                        self.out.push(':');
                        let v = ctor_get(p, 1);
                        match tag(v) {
                            0 => escaped(&mut self.out, str_ref(ctor_get(v, 0))),
                            1 => self.out.push(if *ctor_scalar(v, 0, 0) == 0 { '0' } else { '1' }),
                            2 => name(&mut self.out, ctor_get(v, 0), false),
                            3 => write!(self.out, "{}", big(ctor_get(v, 0))).unwrap(),
                            _ => {}
                        }
                        self.out.push(' ');
                        kv = ctor_get(kv, 1);
                    }
                }
                let x = self.get(e, 1)?;
                self.expr(x)?;
                self.out.push(']');
            }
            super::super::handles::tags::LIT => {
                let lit = self.get(e, 0)?;
                unsafe {
                    let v = ctor_get(lit, 0);
                    if tag(lit) == 0 { write!(self.out, "{}", big(v)).unwrap(); }
                    else { self.out.push('"'); escaped(&mut self.out, str_ref(v)); self.out.push('"'); }
                }
            }
            _ => return Err(lean_rt::interp::Trap(format!("unexpected Expr constructor {kind}"))),
        }
        Ok(())
    }
}
