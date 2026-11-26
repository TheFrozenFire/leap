//! The ownership discipline of Lean's IR (`Lean.IR.ExplicitRC`, `ExpandResetReuse`), checked on a decoded function:
//! every reference a variable of an object type owns is consumed exactly once on every path (by `dec`, `del`, a `ret`,
//! an owned argument of a call, a field of a constructor or closure, a `set`, a `reset`), a borrowed one never; a
//! value read through `proj` is borrowed from its parent, usable while the parent holds a reference, owned only by an
//! `inc`. A global constant (a call without arguments) is persistent: borrowed for good, consumed without a reference.
//! Where `isShared y` is false, y is exclusive and its projections own the references its fields held (expanded
//! reset/reuse). In an alternative for a constructor without fields, the scrutinee is a scalar and holds none. Every
//! executor of the IR (the interpreter, native code) trusts these counts, so a violation is a use after
//! free, a double free or a leak.
use crate::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A path's references: what each variable of an object type owns, and what a borrowed variable borrows from.
#[derive(Clone, Default)]
struct State {
    owned: FxHashMap<u32, u32>,
    /// A projection's parent; `u32::MAX` for a borrowed parameter, which outlives the function.
    from: FxHashMap<u32, u32>,
    /// The constructor (or value) a `case` on the path chose, by variable, carried into join points: the
    /// alternatives the path cannot take are not checked.
    known: FxHashMap<u32, u32>,
    /// Scalars by the alternative the path took (a constructor without fields): consumed for free.
    free: FxHashSet<u32>,
    /// An exclusive cell's fields whose references moved to their projections (expanded reset/reuse), by cell: the
    /// field and its projection. A `set` fills one; consuming the cell fills the rest from their projections (the
    /// writes Lean drops as setting a field to itself).
    holes: FxHashMap<u32, Vec<(u32, u32)>>,
    /// The cells the path knows exclusive: a projection of one takes its field's reference.
    exclusive: FxHashSet<u32>,
}

struct Check<'a> {
    code: &'a Code,
    objects: FxHashSet<u32>,
    /// The global constants' variables.
    persistent: FxHashSet<u32>,
    /// `isShared` results: the variable each tests.
    shared: FxHashMap<u32, u32>,
    /// The field each projection reads.
    field: FxHashMap<u32, u32>,
    /// A callee's name, for the calls whose result is borrowed from an argument.
    name: &'a dyn Fn(u32) -> String,
    /// The parameters of a callee (by function id), when it has a declaration.
    params: &'a dyn Fn(u32) -> Option<Vec<Param>>,
    depth: u32,
}

/// Check `code`, of parameters `params`; `callee` gives a called function's parameters.
pub fn check(code: &Code, params: &[Param], callee: &dyn Fn(u32) -> Option<Vec<Param>>, name: &dyn Fn(u32) -> String) -> Result<(), String> {
    let mut objects = FxHashSet::default();
    let mut st = State::default();
    for p in params {
        if !counted(&p.ty) { continue; }
        objects.insert(p.x);
        if p.borrow { st.from.insert(p.x, u32::MAX); } else { st.owned.insert(p.x, 1); }
    }
    collect_objects(&code.body, &mut objects);
    for jp in &code.jps {
        for p in &jp.params { if counted(&p.ty) { objects.insert(p.x); } }
        collect_objects(&jp.body, &mut objects);
    }
    Check { code, objects, persistent: FxHashSet::default(), shared: FxHashMap::default(), field: FxHashMap::default(), name, params: callee, depth: 0 }
        .block(&code.body, st)
}

/// Whether a value of type `ty` may be a reference (`isPossibleRef`): `tagged` is always a scalar.
fn counted(ty: &Ty) -> bool {
    ty.is_obj() && !matches!(ty, Ty::Tagged)
}

fn collect_objects(b: &Block, objects: &mut FxHashSet<u32>) {
    for i in &b.instrs {
        if let Instr::VDecl(x, ty, _) = i && counted(ty) { objects.insert(*x); }
    }
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, a) in alts { collect_objects(a, objects); }
    }
}

impl Check<'_> {
    fn valid(&self, st: &State, x: u32) -> bool {
        let mut x = x;
        for _ in 0..1024 {
            if st.owned.get(&x).is_some_and(|&n| n > 0) { return true; }
            match st.from.get(&x) {
                Some(&u32::MAX) => return true,
                Some(&p) => x = p,
                None => return false,
            }
        }
        false
    }

    fn use_(&self, st: &State, x: u32, what: &str) -> Result<(), String> {
        if !self.objects.contains(&x) || self.valid(st, x) { return Ok(()); }
        Err(format!("{what} reads x_{x}, which holds no reference"))
    }

    fn consume(&self, st: &mut State, x: u32, what: &str) -> Result<(), String> {
        if !self.objects.contains(&x) { return Ok(()); }
        match st.owned.get_mut(&x) {
            Some(n) if *n > 0 => *n -= 1,
            _ if self.persistent.contains(&x) || st.free.contains(&x) => {}
            _ => return Err(format!("{what} consumes x_{x}, which owns no reference")),
        }
        // A cell passed on holds its fields: those not set again hold their projections' references.
        if let Some(holes) = st.holes.remove(&x) {
            for (i, p) in holes {
                match st.owned.get_mut(&p) {
                    Some(n) if *n > 0 => *n -= 1,
                    _ => return Err(format!("{what} consumes x_{x}, whose field {i} lost its reference (x_{p})")),
                }
            }
        }
        Ok(())
    }

    fn consume_args(&self, st: &mut State, args: &[Arg], what: &str) -> Result<(), String> {
        for a in args {
            if let Arg::Var(y) = a { self.consume(st, *y, what)?; }
        }
        Ok(())
    }

    fn own(&self, st: &mut State, x: u32) {
        if self.objects.contains(&x) { *st.owned.entry(x).or_default() += 1; }
    }

    fn block(&mut self, b: &Block, mut st: State) -> Result<(), String> {
        for i in &b.instrs {
            match i {
                Instr::VDecl(x, _, e) => {
                    match e {
                        Expr::Ctor(_, ys) => { self.consume_args(&mut st, ys, "a constructor")?; self.own(&mut st, *x); }
                        Expr::Reuse(y, _, _, ys) => {
                            self.consume(&mut st, *y, "reuse")?;
                            self.consume_args(&mut st, ys, "reuse")?;
                            self.own(&mut st, *x);
                        }
                        Expr::Reset(_, y) => { self.consume(&mut st, *y, "reset")?; self.own(&mut st, *x); }
                        Expr::Proj(i, y) => {
                            self.use_(&st, *y, "proj")?;
                            self.field.insert(*x, *i);
                            if st.exclusive.contains(y) {
                                *st.owned.entry(*x).or_default() += 1;
                                st.holes.entry(*y).or_default().push((*i, *x));
                            } else {
                                st.from.insert(*x, *y);
                            }
                        }
                        Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Unbox(y) => self.use_(&st, *y, "a read")?,
                        Expr::IsShared(y) => { self.use_(&st, *y, "isShared")?; self.shared.insert(*x, *y); }
                        Expr::Fap(_, ys) if ys.is_empty() => { self.persistent.insert(*x); st.from.insert(*x, u32::MAX); }
                        Expr::Fap(f, ys) => {
                            // `Lean.Compiler.LCNF.ExplicitRC`'s borrowing getters: the result is borrowed from the array.
                            let from = match (self.name)(*f).as_str() {
                                "Array.getInternalBorrowed" | "Array.ugetBorrowed" => Some(1),
                                "Array.get!InternalBorrowed" => Some(2),
                                _ => None,
                            };
                            let ps = (self.params)(*f);
                            for (k, a) in ys.iter().enumerate() {
                                let Arg::Var(y) = a else { continue };
                                if ps.as_ref().and_then(|ps| ps.get(k)).is_some_and(|p| p.borrow) {
                                    self.use_(&st, *y, "a borrowed argument")?;
                                } else {
                                    self.consume(&mut st, *y, "an owned argument")?;
                                }
                            }
                            match from.and_then(|k| match ys.get(k) { Some(Arg::Var(a)) => Some(*a), _ => None }) {
                                Some(a) => { st.from.insert(*x, a); }
                                None => self.own(&mut st, *x),
                            }
                        }
                        Expr::Pap(_, ys) => { self.consume_args(&mut st, ys, "a closure")?; self.own(&mut st, *x); }
                        Expr::Ap(c, ys) => {
                            self.consume(&mut st, *c, "an applied closure")?;
                            self.consume_args(&mut st, ys, "a closure's argument")?;
                            self.own(&mut st, *x);
                        }
                        Expr::Box(_, _) | Expr::Lit(_) => self.own(&mut st, *x),
                    }
                }
                Instr::Set(x, i, a) => {
                    self.use_(&st, *x, "set")?;
                    if let Arg::Var(y) = a { self.consume(&mut st, *y, "set")?; }
                    if let Some(h) = st.holes.get_mut(x) { h.retain(|(f, _)| f != i); }
                }
                Instr::SetTag(x, _) | Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) => self.use_(&st, *x, "a write")?,
                Instr::Inc(x, n, _) => {
                    self.use_(&st, *x, "inc")?;
                    if self.objects.contains(x) { *st.owned.entry(*x).or_default() += n; }
                }
                Instr::Dec(x, n, _) => for _ in 0..*n.max(&1) { self.consume(&mut st, *x, "dec")?; },
                // `del` frees an exclusive cell without its fields, whose references moved to its projections.
                Instr::Del(x) => { st.holes.remove(x); st.exclusive.remove(x); self.consume(&mut st, *x, "del")?; }
            }
        }
        match &*b.term {
            Term::Case(_, x, _, alts) => {
                self.use_(&st, *x, "case")?;
                let taken = st.known.get(x).map(|&k| alts.iter().position(|(c, _, _)| *c == Some(k))
                    .or_else(|| alts.iter().position(|(c, _, _)| c.is_none())));
                for (i, (c, scalar, a)) in alts.iter().enumerate() {
                    if taken.is_some_and(|t| t != Some(i)) { continue; }
                    let mut st = st.clone();
                    if let Some(c) = c { st.known.insert(*x, *c); }
                    if *scalar { st.owned.remove(x); st.free.insert(*x); }
                    // `false`: the tested variable is exclusive, its projections own what its fields held.
                    if let (Some(0), Some(&y)) = (c, self.shared.get(x)) {
                        let fields: Vec<u32> = st.from.iter().filter(|(_, p)| **p == y).map(|(v, _)| *v).collect();
                        let mut holes = Vec::new();
                        for v in fields {
                            st.from.remove(&v);
                            *st.owned.entry(v).or_default() += 1;
                            if let Some(&i) = self.field.get(&v) { holes.push((i, v)); }
                        }
                        st.holes.insert(y, holes);
                        st.exclusive.insert(y);
                    }
                    self.block(a, st)?;
                }
                Ok(())
            }
            Term::Ret(a) => {
                if let Arg::Var(x) = a { self.consume(&mut st, *x, "ret")?; }
                self.leaks(&st)
            }
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                for (p, a) in jp.params.iter().zip(args) {
                    let Arg::Var(y) = a else { continue };
                    if let Some(&k) = st.known.get(y) { st.known.insert(p.x, k); }
                    if let Some(&t) = self.shared.get(y) { self.shared.insert(p.x, t); }
                    if !counted(&p.ty) { continue; }
                    if p.borrow {
                        self.use_(&st, *y, "a borrowed join point argument")?;
                        st.from.insert(p.x, *y);
                    } else {
                        // The cell moves into the join point with its holes.
                        if let Some(h) = st.holes.remove(y) { st.holes.insert(p.x, h); }
                        if st.exclusive.remove(y) { st.exclusive.insert(p.x); }
                        self.consume(&mut st, *y, "a join point argument")?;
                        st.owned.insert(p.x, 1);
                    }
                }
                self.depth += 1;
                if self.depth > 64 { return Err("join points nest more than 64 deep".into()); }
                let r = self.block(&jp.body, st);
                self.depth -= 1;
                r
            }
            Term::Unreachable => Ok(()),
        }
    }

    fn leaks(&self, st: &State) -> Result<(), String> {
        match st.owned.iter().filter(|(_, n)| **n > 0).map(|(x, _)| *x).min() {
            Some(x) => Err(format!("x_{x} still owns a reference at a return")),
            None => Ok(()),
        }
    }
}

impl<H: crate::interp::Host> crate::interp::Rt<H> {
    /// Check the ownership discipline of the functions, among the first `limit`, this runtime runs from an IR
    /// declaration it has: the violations, each with its function's name.
    pub fn check_ownership(&mut self, limit: usize) -> Vec<String> {
        struct Res<'a, H: crate::interp::Host>(&'a mut crate::interp::Rt<H>);
        impl<H: crate::interp::Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: crate::obj::O) -> u32 { self.0.fun_id(name) }
        }
        let mut out = Vec::new();
        let mut f = 0;
        while f < self.fns.len().min(limit) {
            let fun = &self.fns[f];
            let checked = matches!(fun.kind, crate::interp::Kind::Ir) && !fun.host && fun.head.as_ref().is_some_and(|h| !h.is_extern());
            if checked {
                let decl = fun.head.as_ref().unwrap().source();
                let head = unsafe { decode_head(decl) };
                let code = unsafe { decode_code(&head, &mut Res(self)) };
                let params = |g: u32| self.fns[g as usize].head.as_ref().map(|h| h.params.clone());
                let name = |g: u32| crate::name::name_string(self.fns[g as usize].name);
                if let Err(e) = check(&code, &head.params, &params, &name) {
                    out.push(format!("{}: {e}", crate::name::name_string(head.name)));
                }
            }
            f += 1;
        }
        out
    }
}
