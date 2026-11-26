//! The ownership discipline of Lean's IR (`Lean.Compiler.LCNF.ExplicitRC`, `ExpandResetReuse`), checked on a decoded
//! function: every reference a value of a type that may be a reference holds is consumed exactly once on every path
//! (by `dec`, `del`, a `ret`, an owned argument of a call, a field of a constructor or closure, a `set`, a `reset`), a
//! borrowed one never. References are counted by value: a variable, or every projection of one field of one cell (they
//! are the same object). A projection is borrowed from its cell, usable while the cell is, owned only through `inc`s.
//! A global constant (a call without arguments) is persistent: borrowed for good, consumed without a reference, and the
//! borrowing getters' results (`Array.getInternalBorrowed`, `get!InternalBorrowed`, `ugetBorrowed`) are borrowed from
//! their array. Where `isShared y` is false, y is exclusive: each of its fields' references belongs to the field's
//! value, its projections (expanded reset/reuse); a `set` refills a field, `del` frees the cell without its fields, and
//! passing the cell on refills the fields not set from their values (the self-sets Lean drops). In an alternative for a
//! constructor without fields, and for an erased join point argument, the value is a scalar and holds no reference.
//! Every executor of the IR (the interpreter, native code) trusts these counts, so a violation is a use after free, a
//! double free or a leak.
use crate::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A path's references.
#[derive(Clone, Default)]
struct State {
    /// The value each variable denotes (itself unless it is a projection or an alias).
    value: FxHashMap<u32, u32>,
    /// The references each value owns.
    owned: FxHashMap<u32, u32>,
    /// A borrowed value's owner (a variable); `u32::MAX` for one borrowed for good (a borrowed parameter, a constant).
    from: FxHashMap<u32, u32>,
    /// The value of each field of a cell read so far.
    field: FxHashMap<(u32, u32), u32>,
    /// The constructor (or value) a `case` on the path chose, carried into join points.
    known: FxHashMap<u32, u32>,
    /// Scalars (by the alternative the path took, or an erased argument) and constants: consumed for free.
    free: FxHashSet<u32>,
    /// The cells the path knows exclusive, and the fields of each whose reference its value took.
    exclusive: FxHashSet<u32>,
    holes: FxHashMap<u32, Vec<u32>>,
    next: u32,
}

impl State {
    /// A hash of the state that does not depend on the maps' order: two paths reaching a join point in one state check
    /// its body once.
    fn key(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        fn sorted<T: Ord + Clone>(it: impl Iterator<Item = T>) -> Vec<T> { let mut v: Vec<T> = it.collect(); v.sort(); v }
        let mut h = rustc_hash::FxHasher::default();
        sorted(self.value.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
        sorted(self.owned.iter().filter(|(_, n)| **n > 0).map(|(a, b)| (*a, *b))).hash(&mut h);
        sorted(self.from.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
        sorted(self.field.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
        sorted(self.known.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
        sorted(self.free.iter().copied()).hash(&mut h);
        sorted(self.exclusive.iter().copied()).hash(&mut h);
        sorted(self.holes.iter().map(|(a, b)| (*a, sorted(b.iter().copied())))).hash(&mut h);
        h.finish()
    }
}

struct Check<'a> {
    code: &'a Code,
    counted: FxHashSet<u32>,
    shared: FxHashMap<u32, u32>,
    params: &'a dyn Fn(u32) -> Option<Vec<Param>>,
    name: &'a dyn Fn(u32) -> String,
    depth: u32,
    /// Blocks left to check: paths multiply through `case`s and join points.
    budget: u32,
    /// The join points checked, each in the states it was entered in.
    seen: FxHashSet<(u32, u64)>,
}

/// Blocks the check of one function visits at most.
const BUDGET: u32 = 200_000;

/// Whether a value of type `ty` may be a reference (`isPossibleRef`): `tagged` is always a scalar.
fn counted(ty: &Ty) -> bool {
    ty.is_obj() && !matches!(ty, Ty::Tagged)
}

fn collect(b: &Block, out: &mut FxHashSet<u32>) {
    for i in &b.instrs {
        if let Instr::VDecl(x, ty, _) = i && counted(ty) { out.insert(*x); }
    }
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, a) in alts { collect(a, out); }
    }
}

/// Check `code`, of parameters `params`; `callee` gives a called function's parameters, `name` its name.
pub fn check(code: &Code, params: &[Param], callee: &dyn Fn(u32) -> Option<Vec<Param>>, name: &dyn Fn(u32) -> String) -> Result<(), String> {
    let mut counted_vars = FxHashSet::default();
    let mut st = State { next: code.nvars, ..State::default() };
    for p in params {
        if !counted(&p.ty) { continue; }
        counted_vars.insert(p.x);
        if p.borrow { st.from.insert(p.x, u32::MAX); } else { st.owned.insert(p.x, 1); }
    }
    collect(&code.body, &mut counted_vars);
    for jp in &code.jps {
        for p in &jp.params { if counted(&p.ty) { counted_vars.insert(p.x); } }
        collect(&jp.body, &mut counted_vars);
    }
    Check { code, counted: counted_vars, shared: FxHashMap::default(), params: callee, name, depth: 0, budget: BUDGET, seen: FxHashSet::default() }
        .block(&code.body, st)
}

impl Check<'_> {
    fn val(st: &State, x: u32) -> u32 {
        st.value.get(&x).copied().unwrap_or(x)
    }

    fn valid(&self, st: &State, x: u32) -> bool {
        let mut v = Self::val(st, x);
        if st.free.contains(&x) || st.free.contains(&v) { return true; }
        for _ in 0..1024 {
            if st.owned.get(&v).is_some_and(|&n| n > 0) || st.free.contains(&v) { return true; }
            match st.from.get(&v) {
                Some(&u32::MAX) => return true,
                Some(&p) => v = Self::val(st, p),
                None => return false,
            }
        }
        false
    }

    fn use_(&self, st: &State, x: u32, what: &str) -> Result<(), String> {
        if !self.counted.contains(&x) || self.valid(st, x) { return Ok(()); }
        Err(format!("{what} reads x_{x}, which holds no reference"))
    }

    /// Take one reference of `x`'s value.
    fn take(&self, st: &mut State, x: u32, what: &str) -> Result<(), String> {
        let v = Self::val(st, x);
        match st.owned.get_mut(&v) {
            Some(n) if *n > 0 => { *n -= 1; Ok(()) }
            _ if st.free.contains(&x) || st.free.contains(&v) => Ok(()),
            _ => Err(format!("{what} consumes x_{x}, which owns no reference")),
        }
    }

    fn consume(&self, st: &mut State, x: u32, what: &str) -> Result<(), String> {
        if !self.counted.contains(&x) { return Ok(()); }
        self.take(st, x, what)?;
        // A cell passed on holds its fields: those not set again take a reference of their value.
        if let Some(holes) = st.holes.remove(&x) {
            st.exclusive.remove(&x);
            for i in holes {
                let f = st.field[&(x, i)];
                match st.owned.get_mut(&f) {
                    Some(n) if *n > 0 => *n -= 1,
                    _ if st.free.contains(&f) => {}
                    _ => return Err(format!("{what} consumes x_{x}, whose field {i} lost its reference")),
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
        if self.counted.contains(&x) { *st.owned.entry(x).or_default() += 1; }
    }

    /// The value of field `i` of cell `y`, made on its first read: borrowed from the cell, or owning the field's
    /// reference when the cell is exclusive.
    fn field_value(st: &mut State, y: u32, i: u32) -> u32 {
        if let Some(&f) = st.field.get(&(y, i)) { return f; }
        let f = st.next;
        st.next += 1;
        st.field.insert((y, i), f);
        st.from.insert(f, y);
        if st.exclusive.contains(&y) {
            *st.owned.entry(f).or_default() += 1;
            st.holes.entry(y).or_default().push(i);
        }
        f
    }

    fn block(&mut self, b: &Block, mut st: State) -> Result<(), String> {
        if self.budget == 0 { return Err(format!("its paths exceed {BUDGET} blocks: unchecked")); }
        self.budget -= 1;
        for i in &b.instrs {
            match i {
                Instr::VDecl(x, _, e) => match e {
                    Expr::Ctor(info, ys) => {
                        self.consume_args(&mut st, ys, "a constructor")?;
                        self.own(&mut st, *x);
                        st.known.insert(*x, info.cidx);
                    }
                    Expr::Reuse(y, _, _, ys) => {
                        self.consume(&mut st, *y, "reuse")?;
                        self.consume_args(&mut st, ys, "reuse")?;
                        self.own(&mut st, *x);
                    }
                    Expr::Reset(_, y) => { self.consume(&mut st, *y, "reset")?; self.own(&mut st, *x); }
                    Expr::Proj(i, y) => {
                        self.use_(&st, *y, "proj")?;
                        // A scalar field holds no reference.
                        if self.counted.contains(x) {
                            let f = Self::field_value(&mut st, *y, *i);
                            st.value.insert(*x, f);
                        }
                    }
                    Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Unbox(y) => self.use_(&st, *y, "a read")?,
                    Expr::IsShared(y) => { self.use_(&st, *y, "isShared")?; self.shared.insert(*x, *y); }
                    Expr::Fap(_, ys) if ys.is_empty() => { st.from.insert(*x, u32::MAX); st.free.insert(*x); }
                    Expr::Fap(f, ys) => {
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
                },
                Instr::Set(x, i, a) => {
                    self.use_(&st, *x, "set")?;
                    if let Arg::Var(y) = a { self.consume(&mut st, *y, "set")?; }
                    if let Some(h) = st.holes.get_mut(x) { h.retain(|f| f != i); }
                    st.field.remove(&(*x, *i));
                }
                Instr::SetTag(x, _) | Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) => self.use_(&st, *x, "a write")?,
                Instr::Inc(x, n, _) => {
                    self.use_(&st, *x, "inc")?;
                    if self.counted.contains(x) { *st.owned.entry(Self::val(&st, *x)).or_default() += n; }
                }
                Instr::Dec(x, n, _) => for _ in 0..*n.max(&1) { self.consume(&mut st, *x, "dec")?; },
                Instr::Del(x) => {
                    st.holes.remove(x);
                    st.exclusive.remove(x);
                    self.consume(&mut st, *x, "del")?;
                }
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
                    if *scalar { let v = Self::val(&st, *x); st.owned.remove(&v); st.free.insert(*x); st.free.insert(v); }
                    // `false`: the tested cell is exclusive; the fields read so far own their references.
                    if let (Some(0), Some(&y)) = (c, self.shared.get(x)) {
                        st.exclusive.insert(y);
                        let read: Vec<(u32, u32)> = st.field.iter().filter(|((c, _), _)| *c == y).map(|((_, i), f)| (*i, *f)).collect();
                        for (i, f) in read {
                            *st.owned.entry(f).or_default() += 1;
                            st.holes.entry(y).or_default().push(i);
                        }
                    }
                    self.block(a, st)?;
                }
                Ok(())
            }
            Term::Ret(a) => {
                if let Arg::Var(x) = a { self.consume(&mut st, *x, "ret")?; }
                match st.owned.iter().filter(|(_, n)| **n > 0).map(|(v, _)| *v).min() {
                    Some(v) => Err(format!("{} still owns a reference at a return", self.describe(&st, v))),
                    None => Ok(()),
                }
            }
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                for (p, a) in jp.params.iter().zip(args) {
                    // An erased argument is the scalar `box 0`.
                    let Arg::Var(y) = a else { st.free.insert(p.x); continue };
                    if let Some(&k) = st.known.get(y) { st.known.insert(p.x, k); }
                    if let Some(&t) = self.shared.get(y) { self.shared.insert(p.x, t); }
                    // An object passed for a scalar is one: what it owns ends with it.
                    if !counted(&p.ty) {
                        if self.counted.contains(y) { let _ = self.take(&mut st, *y, ""); }
                        continue;
                    }
                    // A scalar passed for an object: the parameter holds no reference.
                    if !self.counted.contains(y) { st.free.insert(p.x); continue; }
                    if p.borrow {
                        self.use_(&st, *y, "a borrowed join point argument")?;
                        let v = Self::val(&st, *y);
                        st.value.insert(p.x, v);
                    } else {
                        // The cell moves into the join point with its fields.
                        if let Some(h) = st.holes.remove(y) { st.holes.insert(p.x, h); }
                        if st.exclusive.remove(y) { st.exclusive.insert(p.x); }
                        let moved: Vec<(u32, u32)> = st.field.iter().filter(|((c, _), _)| c == y).map(|((_, i), f)| (*i, *f)).collect();
                        for (i, f) in moved { st.field.remove(&(*y, i)); st.field.insert((p.x, i), f); }
                        // The parameter is the argument's value, which a reference of it now reaches.
                        self.use_(&st, *y, "a join point argument")?;
                        let v = Self::val(&st, *y);
                        st.value.insert(p.x, v);
                    }
                }
                if !self.seen.insert((*j, st.key())) { return Ok(()); }
                self.depth += 1;
                if self.depth > 64 { return Err("join points nest more than 64 deep".into()); }
                let r = self.block(&jp.body, st);
                self.depth -= 1;
                r
            }
            Term::Unreachable => Ok(()),
        }
    }

    fn describe(&self, st: &State, v: u32) -> String {
        match st.field.iter().find(|(_, f)| **f == v) {
            Some(((c, i), _)) => format!("field {i} of x_{c}"),
            None => format!("x_{v}"),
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
            // The borrowing getters' boxed variants return the borrowed element, as the getters do.
            let getter = matches!(crate::name::name_string(fun.name).strip_suffix("._boxed"),
                Some("Array.getInternalBorrowed" | "Array.get!InternalBorrowed" | "Array.ugetBorrowed"));
            let checked = matches!(fun.kind, crate::interp::Kind::Ir) && !fun.host && !getter && fun.head.as_ref().is_some_and(|h| !h.is_extern());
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
