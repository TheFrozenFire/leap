//! The IR interpreter.
//!
//! Every function of the loaded IR has an id. A function runs from its IR, decoded on first call, or as a
//! primitive: a Rust function registered under the Lean name, which replaces externs (Lean's C runtime)
//! and any function the host takes over (the engine's boundary). Values are pointer-sized words in a
//! frame per call: objects, or scalars of the IR's unboxed types. Reference counting follows the IR's
//! explicit `inc`/`dec`; a primitive receives its arguments with the ownership its declaration states.
use crate::ir::*;
use crate::name::{NameKey, name_string};
use crate::obj::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// A failure of interpretation itself (a missing function or primitive), as opposed to a Lean exception.
#[derive(Debug)]
pub struct Trap(pub String);
pub type R<T> = Result<T, Trap>;

pub fn trap<T>(s: impl Into<String>) -> R<T> {
    Err(Trap(s.into()))
}

impl<H: Host> Rt<H> {
    /// The innermost IR functions of the last trap, and reset the record.
    pub fn trap_frames(&mut self) -> String {
        let mut fs: Vec<String> = self.frames.iter().rev().map(|&f| self.name_of(f)).collect();
        self.frames.clear();
        if self.trace_frames {
            eprintln!("[frames] {}", fs.join(" < "));
        }
        fs.truncate(8);
        fs.join(" < ")
    }
}

pub type Prim<H> = fn(&mut Rt<H>, &[u64]) -> R<u64>;

/// Every `every` calls, the clock's advance since the last sample is charged to each function on the stack
/// (inclusive) and to the innermost one (self).
pub struct Profile {
    pub every: u64,
    pub clock: fn() -> u64,
    last: u64,
    pub incl: FxHashMap<u32, u64>,
    pub own: FxHashMap<u32, u64>,
}

impl Profile {
    pub fn new(every: u64, clock: fn() -> u64) -> Profile {
        Profile { every, clock, last: clock(), incl: FxHashMap::default(), own: FxHashMap::default() }
    }
    fn sample(&mut self, frames: &[u32]) {
        let now = (self.clock)();
        let d = now - self.last;
        self.last = now;
        let mut seen = rustc_hash::FxHashSet::default();
        for &f in frames {
            if seen.insert(f) {
                *self.incl.entry(f).or_default() += d;
            }
        }
        if let Some(&f) = frames.last() {
            *self.own.entry(f).or_default() += d;
        }
    }
    /// Restart the clock (after time spent outside the interpreter).
    pub fn reset(&mut self) {
        self.last = (self.clock)();
    }
}

/// How a primitive treats its arguments.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Own {
    /// As borrowed: the interpreter releases the owned ones after the call.
    Borrow,
    /// As the declaration states: the primitive consumes the owned ones.
    Decl,
}

pub enum Kind<H: Host> {
    Ir,
    Prim(Prim<H>, Own),
    /// An extern implemented in Lean under `@[export]`: the implementing function.
    Alias(u32),
    /// The `_redArg` variant of a replaced function: that function, with its erased arguments put back.
    Expand(u32),
    /// A name the IR mentions without a declaration or primitive.
    Missing,
}

pub struct Fun<H: Host> {
    pub name: O,
    pub head: Option<DeclHead>,
    pub kind: Kind<H>,
    pub code: Option<Rc<Code>>,
    /// The value of a nullary function, once computed.
    pub cval: Option<u64>,
    /// Whether the host replaces it (`over`).
    pub host: bool,
}

/// What the interpreter asks of its host: the meaning of external objects (store handles).
pub trait Host: Sized {
    fn ext_tag(rt: &mut Rt<Self>, o: O) -> R<usize>;
    /// Field `i` of an external object, as a value the object keeps alive.
    fn ext_proj(rt: &mut Rt<Self>, o: O, i: usize) -> R<O>;
    /// The scalar at `sproj[n, off]` of an external object.
    fn ext_sproj(rt: &mut Rt<Self>, o: O, n: usize, off: usize) -> R<u64>;
}

pub struct Rt<H: Host> {
    pub fns: Vec<Fun<H>>,
    pub by_name: FxHashMap<NameKey, u32>,
    prims: FxHashMap<String, (Prim<H>, Own)>,
    overrides: FxHashMap<String, (Prim<H>, Own)>,
    /// Initializers: a nullary declaration's value is computed by the `IO` action of its `[init]` function.
    pub inits: FxHashMap<u32, u32>,
    stack: Vec<u64>,
    pub host: H,
    /// Calls made, for the trace of what ran.
    pub calls: u64,
    pub trace: bool,
    /// Print every frame of a trap's context to stderr.
    pub trace_frames: bool,
    /// A sampling profile of the IR functions running, when set.
    pub profile: Option<Profile>,
    /// The IR functions running, innermost last, for the context of a trap.
    pub frames: Vec<u32>,
    /// The number of `[init]` initializers running (`IO.initializing`).
    pub initializing: u32,
    /// The declarations with initializers (`IO Unit` ones and those giving a declaration's value), in the order stock
    /// Lean runs them.
    pub init_order: Vec<u32>,
    /// Open files and child processes.
    pub io: crate::prims::io::Io,
}

impl<H: Host> Rt<H> {
    pub fn new(host: H) -> Self {
        Rt { fns: Vec::new(), by_name: FxHashMap::default(), prims: FxHashMap::default(), overrides: FxHashMap::default(), inits: FxHashMap::default(), stack: Vec::with_capacity(1 << 20), host, calls: 0, trace: false, trace_frames: false, profile: None, frames: Vec::new(), initializing: 0, init_order: Vec::new(), io: Default::default() }
    }

    /// Register the primitive implementing the extern `name` (Lean's C runtime), before the IR is added.
    pub fn prim(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "primitive {name} registered after the IR");
        self.prims.insert(name.to_string(), (f, own));
    }

    /// Replace the function `name`, whatever its IR, by a primitive (the host's boundary), before the IR
    /// is added.
    pub fn over(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.overrides.insert(name.to_string(), (f, own));
    }

    /// Send the `_redArg` variants of replaced functions to the replacements (after the IR is added).
    pub fn link_reduced(&mut self) {
        for f in 0..self.fns.len() {
            if !matches!(self.fns[f].kind, Kind::Prim(..)) || self.fns[f].head.is_none() {
                continue;
            }
            let red = crate::name::mk_name_str(self.fns[f].name, "_redArg");
            if let Some(r) = self.find(red)
                && self.fns[r as usize].head.is_some()
                && !matches!(self.fns[r as usize].kind, Kind::Prim(..))
            {
                self.fns[r as usize].kind = Kind::Expand(f as u32);
            }
        }
    }

    /// Run the IR of `f` when it is an extern implemented in Lean (`@[export sym]` on `imp`).
    pub fn export(&mut self, f: u32, imp: u32) {
        if matches!(self.fns[f as usize].kind, Kind::Missing) {
            self.fns[f as usize].kind = Kind::Alias(imp);
        }
    }

    /// Add an IR declaration (a `Lean.IR.Decl` object of a loaded image).
    pub fn add_decl(&mut self, d: O) {
        let head = unsafe { decode_head(d) };
        let name = head.name;
        let id = self.fun_id(name);
        let f = &mut self.fns[id as usize];
        if f.head.is_some() {
            return;
        }
        let s = name_string(name);
        let prim = if head.ext.is_some() { self.prims.get(&s) } else { None };
        f.host = self.overrides.contains_key(&s);
        f.kind = match self.overrides.get(&s).or(prim) {
            Some(&(p, o)) => Kind::Prim(p, o),
            None if head.ext.is_some() => Kind::Missing,
            None => Kind::Ir,
        };
        f.head = Some(head);
    }

    /// The id of the function named `name`, registering the name if it is new.
    pub fn fun_id(&mut self, name: O) -> u32 {
        if let Some(&i) = self.by_name.get(&NameKey(name)) {
            return i;
        }
        let i = self.fns.len() as u32;
        let s = name_string(name);
        let kind = match self.overrides.get(&s).or(self.prims.get(&s)) {
            Some(&(p, o)) => Kind::Prim(p, o),
            None => Kind::Missing,
        };
        let host = self.overrides.contains_key(&s);
        self.fns.push(Fun { name, head: None, kind, code: None, cval: None, host });
        self.by_name.insert(NameKey(name), i);
        i
    }

    pub fn find(&self, name: O) -> Option<u32> {
        self.by_name.get(&NameKey(name)).copied()
    }

    pub fn name_of(&self, f: u32) -> String {
        name_string(self.fns[f as usize].name)
    }

    fn code(&mut self, f: u32) -> Rc<Code> {
        if let Some(c) = &self.fns[f as usize].code {
            return c.clone();
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: O) -> u32 {
                self.0.fun_id(name)
            }
        }
        let head = self.fns[f as usize].head.take().unwrap();
        let c = Rc::new(unsafe { decode_code(&head, &mut Res(self)) });
        let fun = &mut self.fns[f as usize];
        fun.head = Some(head);
        fun.code = Some(c.clone());
        c
    }

    pub fn arity(&self, f: u32) -> Option<usize> {
        self.fns[f as usize].head.as_ref().map(|h| h.params.len())
    }

    /// Call function `f` with arguments as its declaration takes them (owned or borrowed).
    pub fn call(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(feature = "rc-check")]
        {
            self.check_borrowed(f, args, "a borrowed argument at the call");
            let r = self.call_checked(f, args);
            if r.is_ok() {
                self.check_borrowed(f, args, "a borrowed argument after the call");
            }
            r
        }
        #[cfg(not(feature = "rc-check"))]
        self.call_checked(f, args)
    }

    #[cfg(feature = "rc-check")]
    fn check_borrowed(&self, f: u32, args: &[u64], what: &str) {
        if let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if p.borrow && p.ty.is_obj() {
                    if !is_scalar(a as O) && unsafe { (*(a as O)).rc } < 0 {
                        eprintln!("rc-check: {what} of {}", self.name_of(f));
                    }
                    check_live(a as O, what);
                }
            }
        }
    }

    fn call_checked(&mut self, f: u32, args: &[u64]) -> R<u64> {
        self.calls += 1;
        if let Some(p) = &mut self.profile
            && self.calls % p.every == 0
        {
            p.sample(&self.frames);
        }
        let fun = &self.fns[f as usize];
        match fun.kind {
            Kind::Prim(p, own) => {
                if self.trace {
                    eprintln!("[prim] {}", name_string(fun.name));
                }
                // A host function may run long without calls: charge what ran before it on entry, and it on return.
                if self.fns[f as usize].host
                    && let Some(p) = &mut self.profile
                {
                    p.sample(&self.frames);
                }
                self.frames.push(f);
                let r = p(self, args)?;
                if self.fns[f as usize].host
                    && let Some(p) = &mut self.profile
                {
                    p.sample(&self.frames);
                }
                self.frames.pop();
                if own == Own::Borrow {
                    if let Some(h) = &self.fns[f as usize].head {
                        for (p, &a) in h.params.iter().zip(args) {
                            if !p.borrow && p.ty.is_obj() {
                                dec(a as O);
                            }
                        }
                    }
                }
                Ok(r)
            }
            Kind::Alias(imp) => {
                // The caller passed arguments as the extern declares them; adapt to the implementation's.
                let (ext, own) = (&self.fns[f as usize].head, &self.fns[imp as usize].head);
                let mut after = Vec::new();
                if let (Some(e), Some(i)) = (ext, own) {
                    for ((pe, pi), &a) in e.params.iter().zip(&i.params).zip(args) {
                        if pe.ty.is_obj() {
                            if pe.borrow && !pi.borrow {
                                inc(a as O);
                            } else if !pe.borrow && pi.borrow {
                                after.push(a);
                            }
                        }
                    }
                }
                let r = self.call(imp, args)?;
                for a in after {
                    dec(a as O);
                }
                Ok(r)
            }
            Kind::Expand(full) => {
                let (red, fh) = (self.fns[f as usize].head.as_ref().unwrap(), self.fns[full as usize].head.as_ref().unwrap());
                let mut all = Vec::with_capacity(fh.params.len());
                let mut after = Vec::new();
                let mut it = red.params.iter().zip(args);
                for p in &fh.params {
                    if p.ty == Ty::Erased {
                        all.push(bx(0) as u64);
                        continue;
                    }
                    let Some((rp, &a)) = it.next() else { return trap("reduced-arity variant with more arguments") };
                    if rp.ty.is_obj() {
                        if rp.borrow && !p.borrow {
                            inc(a as O);
                        } else if !rp.borrow && p.borrow {
                            after.push(a);
                        }
                    }
                    all.push(a);
                }
                let r = self.call(full, &all)?;
                for a in after {
                    dec(a as O);
                }
                Ok(r)
            }
            Kind::Missing => {
                let what = if fun.head.as_ref().is_some_and(|h| h.ext.is_some()) { "primitive" } else { "function" };
                trap(format!("missing {what} {}", name_string(fun.name)))
            }
            Kind::Ir => {
                if args.is_empty() && fun.head.as_ref().is_some_and(|h| h.params.is_empty()) {
                    return self.constant(f);
                }
                if self.trace {
                    eprintln!("[ir] {} {:x?}", name_string(fun.name), args);
                }
                let code = self.code(f);
                let base = self.stack.len();
                self.stack.resize(base + code.nvars as usize, 0);
                let params: Vec<u32> = self.fns[f as usize].head.as_ref().unwrap().params.iter().map(|p| p.x).collect();
                for (p, &a) in params.iter().zip(args) {
                    self.stack[base + *p as usize] = a;
                }
                self.frames.push(f);
                let r = self.exec(f, &code, &params, base);
                self.stack.truncate(base);
                if r.is_ok() {
                    self.frames.pop();
                }
                r
            }
        }
    }

    /// Run `f`'s IR, also when a primitive replaces it (a replacement falling back to Lean's code).
    pub fn call_ir(&mut self, f: u32, args: &[u64]) -> R<u64> {
        if self.fns[f as usize].head.as_ref().is_none_or(|h| h.ext.is_some()) {
            return trap(format!("no IR for {}", self.name_of(f)));
        }
        let code = self.code(f);
        let base = self.stack.len();
        self.stack.resize(base + code.nvars as usize, 0);
        let params: Vec<u32> = self.fns[f as usize].head.as_ref().unwrap().params.iter().map(|p| p.x).collect();
        for (p, &a) in params.iter().zip(args) {
            self.stack[base + *p as usize] = a;
        }
        self.frames.push(f);
        let r = self.exec(f, &code, &params, base);
        self.stack.truncate(base);
        if r.is_ok() {
            self.frames.pop();
        }
        r
    }

    /// The function currently running a primitive (the innermost frame).
    pub fn current(&self) -> u32 {
        *self.frames.last().unwrap()
    }

    /// Run the initializers, as stock Lean does at startup and import: the names of those that fail.
    pub fn run_inits(&mut self) -> Vec<String> {
        let mut failed = Vec::new();
        for f in std::mem::take(&mut self.init_order) {
            if self.inits.contains_key(&f) {
                if let Err(Trap(t)) = self.constant(f) {
                    self.frames.clear();
                    failed.push(format!("{}: {t}", self.name_of(f)));
                }
                continue;
            }
            self.initializing += 1;
            let r = self.call(f, &[bx(0) as u64]);
            self.initializing -= 1;
            match r {
                Ok(v) if unsafe { tag(v as O) } == 0 => dec(v as O),
                Ok(v) => {
                    dec(v as O);
                    failed.push(self.name_of(f));
                }
                Err(Trap(t)) => {
                    self.frames.clear();
                    failed.push(format!("{}: {t}", self.name_of(f)));
                }
            }
        }
        failed
    }

    /// The value of a nullary declaration: its initializer's result, or its body's, computed once.
    fn constant(&mut self, f: u32) -> R<u64> {
        if let Some(v) = self.fns[f as usize].cval {
            return Ok(v);
        }
        let v = if let Some(&init) = self.inits.get(&f) {
            self.initializing += 1;
            let r = self.call(init, &[bx(0) as u64]);
            self.initializing -= 1;
            let r = r? as O;
            // `EST.Out.ok a` or `EST.Out.error e`.
            unsafe {
                if tag(r) != 0 {
                    let e = ctor_get(r, 0);
                    let msg = if !is_scalar(e) && ctor_num_objs(e) > 0 && !is_scalar(ctor_get(e, 0)) && tag(ctor_get(e, 0)) == STRING { str_ref(ctor_get(e, 0)).to_string() } else { String::new() };
                    return trap(format!("initializer of {} failed: {msg}", self.name_of(f)));
                }
                let a = ctor_get(r, 0);
                inc(a);
                dec(r);
                a as u64
            }
        } else {
            let code = self.code(f);
            let base = self.stack.len();
            self.stack.resize(base + code.nvars as usize, 0);
            let r = self.exec(f, &code, &[], base);
            self.stack.truncate(base);
            r?
        };
        let ret_obj = self.fns[f as usize].head.as_ref().unwrap().ret.is_obj();
        if ret_obj {
            mark_persistent(v as O);
        }
        self.fns[f as usize].cval = Some(v);
        Ok(v)
    }

    #[inline(always)]
    fn arg(&self, base: usize, a: &Arg) -> u64 {
        match a {
            Arg::Var(v) => self.stack[base + *v as usize],
            Arg::Erased => bx(0) as u64,
        }
    }

    fn args(&self, base: usize, a: &[Arg]) -> Vec<u64> {
        a.iter().map(|a| self.arg(base, a)).collect()
    }

    fn exec(&mut self, f: u32, code: &Code, params: &[u32], base: usize) -> R<u64> {
        let mut block = &code.body;
        'blocks: loop {
            let n = block.instrs.len();
            for (k, ins) in block.instrs.iter().enumerate() {
                match ins {
                    Instr::VDecl(x, ty, e) => {
                        if let Expr::Fap(g, ys) = e
                            && *g == f
                            && k + 1 == n
                            && matches!(&*block.term, Term::Ret(Arg::Var(r)) if r == x)
                        {
                            // A self tail call: rebind the parameters and start over.
                            let vs = self.args(base, ys);
                            for (p, v) in params.iter().zip(vs) {
                                self.stack[base + *p as usize] = v;
                            }
                            block = &code.body;
                            continue 'blocks;
                        }
                        let v = self.eval(base, ty, e)?;
                        self.stack[base + *x as usize] = v;
                    }
                    Instr::Set(x, i, y) => {
                        let v = self.arg(base, y);
                        unsafe { ctor_set(self.var(base, *x), *i as usize, v as O) }
                    }
                    Instr::SetTag(x, c) => unsafe { (*self.var(base, *x)).tag = *c as u8 },
                    Instr::USet(x, i, y) => unsafe {
                        let o = self.var(base, *x);
                        *((o as *mut u8).add(8 + 8 * *i as usize) as *mut u64) = self.stack[base + *y as usize];
                    },
                    Instr::SSet(x, nn, off, y, ty) => unsafe {
                        let p = ctor_scalar(self.var(base, *x), *nn as usize, *off as usize);
                        let v = self.stack[base + *y as usize];
                        match ty {
                            Ty::U8 => *p = v as u8,
                            Ty::U16 => *(p as *mut u16) = v as u16,
                            Ty::U32 | Ty::Float32 => *(p as *mut u32) = v as u32,
                            _ => *(p as *mut u64) = v,
                        }
                    },
                    Instr::Inc(x, k, _) => inc_n(self.var(base, *x), *k),
                    Instr::Dec(x, _, _) => dec(self.var(base, *x)),
                    Instr::Del(x) => {
                        // `lean_del_object`: the cell of an unshared object, nothing for a scalar.
                        let o = self.var(base, *x);
                        if !is_scalar(o) {
                            unsafe { free_cell(o) }
                        }
                    }
                }
            }
            match &*block.term {
                Term::Ret(a) => return Ok(self.arg(base, a)),
                Term::Jmp(j, ys) => {
                    let jp = &code.jps[*j as usize];
                    let vs = self.args(base, ys);
                    for (p, v) in jp.params.iter().zip(vs) {
                        self.stack[base + p.x as usize] = v;
                    }
                    block = &jp.body;
                }
                Term::Case(_, x, ty, alts) => {
                    let v = self.stack[base + *x as usize];
                    let t = if ty.is_obj() {
                        let o = v as O;
                        if !is_scalar(o) && unsafe { tag(o) } == EXTERNAL { H::ext_tag(self, o)? } else { obj_tag(o) }
                    } else {
                        v as usize
                    };
                    let mut next = None;
                    for (c, b) in alts {
                        match c {
                            Some(c) if *c as usize == t => {
                                next = Some(b);
                                break;
                            }
                            None => {
                                next = Some(b);
                                break;
                            }
                            _ => {}
                        }
                    }
                    match next {
                        Some(b) => block = b,
                        None => return trap(format!("no alternative for tag {t} of x_{x} = {v:x} in {}", self.name_of(f))),
                    }
                }
                Term::Unreachable => return trap(format!("unreachable code in {}", self.name_of(f))),
            }
        }
    }

    #[inline(always)]
    fn var(&self, base: usize, x: u32) -> O {
        self.stack[base + x as usize] as O
    }

    fn eval(&mut self, base: usize, ty: &Ty, e: &Expr) -> R<u64> {
        Ok(match e {
            Expr::Fap(g, ys) => {
                let vs = self.args(base, ys);
                self.call(*g, &vs)?
            }
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    bx(info.cidx as usize) as u64
                } else {
                    unsafe {
                        let o = alloc_ctor(info.cidx as u8, info.size as usize, 8 * info.usize as usize + info.ssize as usize);
                        for (i, y) in ys.iter().enumerate() {
                            ctor_set(o, i, self.arg(base, y) as O);
                        }
                        o as u64
                    }
                }
            }
            Expr::Proj(i, x) => {
                let o = self.var(base, *x);
                unsafe { if tag(o) == EXTERNAL { H::ext_proj(self, o, *i as usize)? as u64 } else { ctor_get(o, *i as usize) as u64 } }
            }
            Expr::SProj(nn, off, x) => {
                let o = self.var(base, *x);
                unsafe {
                    if tag(o) == EXTERNAL {
                        H::ext_sproj(self, o, *nn as usize, *off as usize)?
                    } else {
                        let p = ctor_scalar(o, *nn as usize, *off as usize);
                        match ty {
                            Ty::U8 => *p as u64,
                            Ty::U16 => *(p as *const u16) as u64,
                            Ty::U32 | Ty::Float32 => *(p as *const u32) as u64,
                            _ => *(p as *const u64),
                        }
                    }
                }
            }
            Expr::UProj(i, x) => unsafe { *((self.var(base, *x) as *mut u8).add(8 + 8 * *i as usize) as *const u64) },
            Expr::Reset(nn, x) => unsafe {
                let o = self.var(base, *x);
                watch(o, "reset");
                if is_exclusive(o) {
                    for i in 0..*nn as usize {
                        dec(ctor_get(o, i));
                    }
                    o as u64
                } else {
                    dec(o);
                    bx(0) as u64
                }
            },
            Expr::Reuse(x, info, upd, ys) => unsafe {
                let mut o = self.var(base, *x);
                if is_scalar(o) {
                    o = alloc_ctor(info.cidx as u8, info.size as usize, 8 * info.usize as usize + info.ssize as usize);
                } else if *upd {
                    (*o).tag = info.cidx as u8;
                }
                for (i, y) in ys.iter().enumerate() {
                    ctor_set(o, i, self.arg(base, y) as O);
                }
                o as u64
            },
            Expr::Pap(g, ys) => {
                let vs = self.args(base, ys);
                let arity = match self.arity(*g) {
                    Some(a) => a,
                    None => return trap(format!("partial application of {} without a declaration", self.name_of(*g))),
                };
                unsafe {
                    let c = alloc_closure(*g as usize, arity as u16, vs.len() as u16);
                    for (i, v) in vs.iter().enumerate() {
                        *closure_args(c).add(i) = *v as O;
                    }
                    c as u64
                }
            }
            Expr::Ap(x, ys) => {
                let c = self.var(base, *x);
                let vs: Vec<O> = ys.iter().map(|y| self.arg(base, y) as O).collect();
                self.apply(c, &vs)? as u64
            }
            Expr::Box(sty, x) => box_scalar(sty, self.stack[base + *x as usize]) as u64,
            Expr::Unbox(x) => unbox_scalar(ty, self.var(base, *x)),
            Expr::Lit(Lit::Str(s)) => *s as u64,
            Expr::Lit(Lit::Num(n)) => {
                if ty.is_obj() {
                    *n as u64
                } else if is_scalar(*n) {
                    unbx(*n) as u64
                } else {
                    let v = unsafe { mpz_value(*n) };
                    let (_, digits) = v.to_u64_digits();
                    digits.first().copied().unwrap_or(0)
                }
            }
            Expr::IsShared(x) => unsafe { is_shared(self.var(base, *x)) as u64 },
        })
    }

    /// `lean_apply_n`: apply closure `c` (consumed) to owned arguments.
    pub fn apply(&mut self, c: O, args: &[O]) -> R<O> {
        unsafe {
            if is_scalar(c) || tag(c) != CLOSURE {
                return trap("application of a value that is not a closure");
            }
            let arity = closure_arity(c);
            let fixed = closure_fixed(c);
            let fun = closure_fun(c) as u32;
            let n = args.len();
            if fixed + n < arity {
                let r = alloc_closure(fun as usize, arity as u16, (fixed + n) as u16);
                for i in 0..fixed {
                    let a = *closure_args(c).add(i);
                    inc(a);
                    *closure_args(r).add(i) = a;
                }
                for (i, a) in args.iter().enumerate() {
                    *closure_args(r).add(fixed + i) = *a;
                }
                dec(c);
                return Ok(r);
            }
            let take = arity - fixed;
            let mut all: Vec<u64> = Vec::with_capacity(arity);
            for i in 0..fixed {
                let a = *closure_args(c).add(i);
                inc(a);
                all.push(a as u64);
            }
            dec(c);
            all.extend(args[..take].iter().map(|a| *a as u64));
            let r = self.call(fun, &all)? as O;
            if take < n { self.apply(r, &args[take..]) } else { Ok(r) }
        }
    }
}

pub fn box_scalar(ty: &Ty, v: u64) -> O {
    unsafe {
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => bx(v as usize),
            Ty::U64 | Ty::USize | Ty::Float => {
                let o = alloc_ctor(0, 0, 8);
                *(ctor_scalar(o, 0, 0) as *mut u64) = v;
                o
            }
            Ty::Float32 => {
                let o = alloc_ctor(0, 0, 4);
                *(ctor_scalar(o, 0, 0) as *mut u32) = v as u32;
                o
            }
            _ => v as O,
        }
    }
}

pub fn unbox_scalar(ty: &Ty, o: O) -> u64 {
    unsafe {
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => unbx(o) as u64,
            Ty::U64 | Ty::USize | Ty::Float => *(ctor_scalar(o, 0, 0) as *const u64),
            Ty::Float32 => *(ctor_scalar(o, 0, 0) as *const u32) as u64,
            _ => o as u64,
        }
    }
}

static mut SEGV_RT: *const () = std::ptr::null();
static mut SEGV_NAMES: Option<fn(*const ()) -> String> = None;

impl<H: Host> Rt<H> {
    /// Print a backtrace and the running IR functions on a segmentation fault (debugging); `self` must stay
    /// in place.
    pub fn install_segv_backtrace(&self) {
        fn names<H: Host>(p: *const ()) -> String {
            let rt = unsafe { &*(p as *const Rt<H>) };
            rt.frames.iter().rev().take(12).map(|&f| rt.name_of(f)).collect::<Vec<_>>().join(" < ")
        }
        extern "C" fn handler(_: libc::c_int) {
            let frames = unsafe { SEGV_NAMES.map(|f| f(SEGV_RT)).unwrap_or_default() };
            eprintln!("segmentation fault in the meta layer, in {frames}:\n{}", std::backtrace::Backtrace::force_capture());
            unsafe { libc::_exit(139) };
        }
        fn now<H: Host>() -> String {
            unsafe { SEGV_NAMES.map(|f| f(SEGV_RT)).unwrap_or_default() }
        }
        #[cfg(feature = "rc-check")]
        unsafe {
            WATCH_FRAMES = Some(now::<H>);
            if let Ok(w) = std::env::var("LEAN_RT_WATCH") {
                WATCH.store(usize::from_str_radix(w.trim_start_matches("0x"), 16).unwrap(), std::sync::atomic::Ordering::Relaxed);
            }
        }
        #[cfg(not(feature = "rc-check"))]
        let _ = now::<H>;
        unsafe {
            SEGV_RT = self as *const Self as *const ();
            SEGV_NAMES = Some(names::<H>);
            libc::signal(libc::SIGSEGV, handler as *const () as libc::sighandler_t);
        }
    }
}
