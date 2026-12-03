//! Lean 4.35's IR (`Lean.Compiler.IR.Basic`), decoded from its objects into flat blocks.
//!
//! A body is a block of instructions ending in a terminator (`case`, `ret`, `jmp`, `unreachable`). Join
//! points become numbered blocks of their function, so `jmp` is a jump to a block with parameters.
use crate::name::name_string;
use crate::obj::*;

/// An IR instruction borrows its literal on every execution.
unsafe fn lasting_literal(value: O, string: bool) -> O {
    if is_scalar(value) || unsafe { is_persistent(value) } { return value; }
    if unsafe { ref_count(value) } > 0 {
        mark_persistent(value);
        return value;
    }
    if string {
        mk_cached_string(unsafe { str_ref(value) })
    } else {
        let value = crate::prims::num::mk_nat(unsafe { mpz_value(value) });
        mark_persistent(value);
        value
    }
}

/// Runtime storage classes. Aggregate values use object slots; their field types belong to the IR image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Float,
    U8,
    U16,
    U32,
    U64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct,
    Union,
    Tagged,
    Void,
}
impl Ty {
    /// Whether values of this type are boxed objects or scalars in a pointer-sized slot.
    pub fn is_obj(&self) -> bool {
        matches!(self, Ty::Object | Ty::TObject | Ty::Tagged | Ty::Struct | Ty::Union)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Var(u32),
    Erased,
}

#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub name: O,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// A literal, persistent: an instruction borrows it on every execution.
#[derive(Clone, Copy)]
pub enum Lit {
    Num(Ref<'static, crate::view::Nat>),
    Str(Ref<'static, crate::view::Str>),
}

impl std::fmt::Debug for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lit::Num(n) => write!(f, "Num({})", n.big()),
            Lit::Str(s) => write!(f, "Str({:?})", s.as_str()),
        }
    }
}

impl Lit {
    /// The string literal `s`.
    pub fn string(s: &str) -> Lit {
        // SAFETY: a persistent string, alive for the process.
        Lit::Str(unsafe { Ref::from_raw(mk_cached_string(s)).cast() })
    }
    /// The natural-number literal `n`.
    pub fn number(n: u64) -> Lit {
        let o = crate::prims::num::mk_nat_u64(n);
        mark_persistent(o);
        // SAFETY: a persistent natural number, alive for the process.
        Lit::Num(unsafe { Ref::from_raw(o).cast() })
    }
    /// The literal's object.
    pub fn object(self) -> Ref<'static> {
        match self {
            Lit::Num(n) => n.erase(),
            Lit::Str(s) => s.erase(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, u32),
    Reuse(u32, CtorInfo, bool, Vec<Arg>),
    Proj(u32, u32),
    UProj(u32, u32),
    SProj(u32, u32, u32),
    Fap(u32, Vec<Arg>),
    Pap(u32, Vec<Arg>),
    Ap(u32, Vec<Arg>),
    Box(Ty, u32),
    Unbox(u32),
    Lit(Lit),
    IsShared(u32),
}

#[derive(Clone, Debug)]
pub enum Instr {
    VDecl(u32, Ty, Expr),
    Set(u32, u32, Arg),
    SetTag(u32, u32),
    USet(u32, u32, u32),
    SSet(u32, u32, u32, u32, Ty),
    Inc(u32, u32, bool),
    Dec(u32, u32, bool),
    Del(u32),
}

#[derive(Clone, Debug)]
pub enum Term {
    /// The inductive type cased on (from an alternative's constructor; else the IR's type name, which the impure phase
    /// can leave as `obj` or `tobj`), the scrutinee and its type, and the alternatives: a constructor index (and
    /// whether the constructor has no fields, so that its value is a scalar) or the default.
    Case(O, u32, Ty, Vec<(Option<u32>, bool, Block)>),
    Ret(Arg),
    Jmp(u32, Vec<Arg>),
    Unreachable,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub term: Box<Term>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub x: u32,
    pub borrow: bool,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct JoinPoint {
    pub params: Vec<Param>,
    pub body: Block,
}

/// A decoded function body.
#[derive(Clone, Debug)]
pub struct Code {
    pub body: Block,
    pub jps: Vec<JoinPoint>,
    /// One more than the largest variable index.
    pub nvars: u32,
    /// The variables of the parameters, in order.
    pub params: Vec<u32>,
}

/// The parts of a `Decl` object every function needs before its body is decoded.
#[derive(Clone)]
pub struct DeclHead {
    pub params: Vec<Param>,
    pub ret: Ty,
    /// For `extern` declarations, the C symbols of their `standard`/`adhoc` entries.
    pub ext: Option<Vec<String>>,
    parts: Parts,
}

/// A signature's name and body: given, or the fields of the image declaration it was read for, read when asked.
#[derive(Clone, Copy)]
enum Parts {
    Given { name: O, body: O },
    Of(O),
}

impl DeclHead {
    pub fn new(name: O, params: Vec<Param>, ret: Ty, ext: Option<Vec<String>>, body: O) -> Self {
        Self { params, ret, ext, parts: Parts::Given { name, body } }
    }

    pub fn name(&self) -> O {
        match self.parts {
            Parts::Given { name, .. } => name,
            Parts::Of(d) => unsafe { ctor_get(d, 0) },
        }
    }

    /// The body (the box of 0 for an `extern` declaration).
    pub fn body(&self) -> O {
        match self.parts {
            Parts::Given { body, .. } => body,
            Parts::Of(_) if self.ext.is_some() => bx(0),
            Parts::Of(d) => unsafe { ctor_get(d, 3) },
        }
    }

    pub fn set_name(&mut self, name: O) {
        self.parts = Parts::Given { name, body: self.body() };
    }

    /// The signature as [`DeclHead::unpack`] reads it: the `extern` flag, the result type, the parameters (variable,
    /// type, borrow) and the C symbols, little-endian.
    pub fn pack(&self, out: &mut Vec<u8>) {
        out.extend([self.ext.is_some() as u8, ty_code(self.ret)]);
        out.extend(u16::try_from(self.params.len()).expect("IR parameter count").to_le_bytes());
        for p in &self.params {
            out.extend(p.x.to_le_bytes());
            out.extend([ty_code(p.ty), p.borrow as u8]);
        }
        if let Some(syms) = &self.ext {
            out.extend(u16::try_from(syms.len()).expect("extern symbol count").to_le_bytes());
            for s in syms {
                out.extend(u16::try_from(s.len()).expect("extern symbol length").to_le_bytes());
                out.extend(s.as_bytes());
            }
        }
    }

    /// The signature [`DeclHead::pack`] wrote at `record`, of the image declaration `decl`, whose name and body are
    /// read from it when asked.
    ///
    /// # Safety
    /// `record` points to a whole packed signature in memory that lives for the process.
    pub unsafe fn unpack(record: *const u8, decl: O) -> Self {
        let mut at = record;
        let mut take = |n: usize| unsafe { let s = std::slice::from_raw_parts(at, n); at = at.add(n); s };
        let (ext, ret) = { let b = take(2); (b[0] != 0, ty_of_code(b[1])) };
        let n = u16::from_le_bytes(take(2).try_into().unwrap());
        let params = (0..n).map(|_| {
            let b = take(6);
            Param { x: u32::from_le_bytes(b[..4].try_into().unwrap()), ty: ty_of_code(b[4]), borrow: b[5] != 0 }
        }).collect();
        let ext = ext.then(|| {
            let n = u16::from_le_bytes(take(2).try_into().unwrap());
            (0..n).map(|_| {
                let len = u16::from_le_bytes(take(2).try_into().unwrap()) as usize;
                String::from_utf8(take(len).to_vec()).expect("a packed extern symbol")
            }).collect()
        });
        Self { params, ret, ext, parts: Parts::Of(decl) }
    }
}

const TYS: [Ty; 14] = [Ty::Float, Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::USize, Ty::Erased, Ty::Object, Ty::TObject,
    Ty::Float32, Ty::Struct, Ty::Union, Ty::Tagged, Ty::Void];

fn ty_code(t: Ty) -> u8 {
    TYS.iter().position(|&u| u == t).expect("an IR type") as u8
}

fn ty_of_code(c: u8) -> Ty {
    TYS[c as usize]
}

/// A declaration signature decoded on first use. Imported declarations stay in their image;
/// generated declarations retain their source object while the interpreter can call them.
pub struct Head {
    // Bit zero distinguishes immutable image sources and the already-decoded signature (the scalar zero).
    source: std::num::NonZeroUsize,
    /// An image declaration's packed signature ([`DeclHead::pack`]), which decoding reads instead of the
    /// declaration (0 for none).
    packed: usize,
    decoded: std::sync::OnceLock<std::sync::Arc<DeclHead>>,
}

impl Head {
    pub unsafe fn new(source: O) -> Self {
        inc(source);
        Self { source: std::num::NonZeroUsize::new(source as usize).unwrap(), packed: 0, decoded: Default::default() }
    }

    /// A validated address in a compacted image, which owns the declaration for the process lifetime.
    pub(crate) unsafe fn from_image(source: O) -> Self {
        debug_assert!(!source.is_null() && !is_scalar(source));
        Self { source: std::num::NonZeroUsize::new(source as usize | 1).unwrap(), packed: 0, decoded: Default::default() }
    }

    /// [`Head::from_image`] with the declaration's signature packed at `packed` ([`DeclHead::unpack`]'s record), so
    /// that decoding it reads no page of the image.
    pub(crate) unsafe fn from_image_packed(source: O, packed: *const u8) -> Self {
        debug_assert!(!source.is_null() && !is_scalar(source));
        Self { source: std::num::NonZeroUsize::new(source as usize | 1).unwrap(), packed: packed as usize, decoded: Default::default() }
    }

    pub fn is_extern(&self) -> bool {
        match self.decoded.get() {
            Some(h) => h.ext.is_some(),
            None if self.packed != 0 => unsafe { *(self.packed as *const u8) != 0 },
            None => unsafe { tag(self.source()) != 0 },
        }
    }

    /// The declaration object the signature is decoded from (the box of 0 for one given decoded).
    pub fn source(&self) -> O {
        let address = self.source.get();
        if address == 1 { bx(0) } else { (address & !1) as O }
    }

    /// Make the declaration backing this signature safe to decode from another runtime.
    pub(crate) fn mark_shared(&self) {
        if self.source.get() & 1 == 0 {
            mark_mt(self.source());
        } else if self.source.get() == 1 {
            let decoded = self.decoded.get().expect("a decoded signature");
            mark_mt(decoded.name());
            mark_mt(decoded.body());
        }
    }

    pub(crate) fn needs_sharing(&self) -> bool {
        self.source.get() & 1 == 0 || self.source.get() == 1
    }

    pub fn extern_symbols(&self) -> Option<&[String]> {
        if self.is_extern() { self.ext.as_deref() } else { None }
    }
}

impl From<DeclHead> for Head {
    fn from(head: DeclHead) -> Self {
        Self { source: std::num::NonZeroUsize::MIN, packed: 0, decoded: std::sync::OnceLock::from(std::sync::Arc::new(head)) }
    }
}

impl Clone for Head {
    fn clone(&self) -> Self {
        if self.source.get() & 1 == 0 { inc(self.source()); }
        Self { source: self.source, packed: self.packed, decoded: self.decoded.clone() }
    }
}

impl std::ops::Deref for Head {
    type Target = DeclHead;
    fn deref(&self) -> &DeclHead {
        self.decoded.get_or_init(|| {
            crate::learned::note_decoded(self.source());
            std::sync::Arc::new(if self.packed != 0 {
                unsafe { DeclHead::unpack(self.packed as *const u8, self.source()) }
            } else {
                unsafe { decode_head(self.source()) }
            })
        })
    }
}

impl std::ops::DerefMut for Head {
    fn deref_mut(&mut self) -> &mut DeclHead {
        let _ = std::ops::Deref::deref(self);
        std::sync::Arc::make_mut(self.decoded.get_mut().expect("decoded signature"))
    }
}

impl Drop for Head {
    fn drop(&mut self) {
        if self.source.get() & 1 == 0 { dec(self.source()); }
    }
}

pub fn nat(o: O) -> u32 {
    assert!(is_scalar(o), "IR index is not a small number");
    unbx(o) as u32
}

pub unsafe fn decode_ty(o: O) -> Ty {
    unsafe {
        if is_scalar(o) {
            return match unbx(o) {
                0 => Ty::Float,
                1 => Ty::U8,
                2 => Ty::U16,
                3 => Ty::U32,
                4 => Ty::U64,
                5 => Ty::USize,
                6 => Ty::Erased,
                7 => Ty::Object,
                8 => Ty::TObject,
                9 => Ty::Float32,
                12 => Ty::Tagged,
                13 => Ty::Void,
                k => panic!("IR type {k}"),
            };
        }
        match tag(o) {
            10 => Ty::Struct,
            11 => Ty::Union,
            k => panic!("IR type {k}"),
        }
    }
}

unsafe fn decode_params(a: O) -> Vec<Param> {
    unsafe {
        (0..array_size(a))
            .map(|i| {
                let p = array_get(a, i);
                Param { x: nat(ctor_get(p, 0)), ty: decode_ty(ctor_get(p, 1)), borrow: *ctor_scalar(p, 2, 0) != 0 }
            })
            .collect()
    }
}

pub unsafe fn decode_head(d: O) -> DeclHead {
    unsafe {
        let name = ctor_get(d, 0);
        let params = decode_params(ctor_get(d, 1));
        let ret = decode_ty(ctor_get(d, 2));
        if tag(d) == 0 {
            DeclHead::new(name, params, ret, None, ctor_get(d, 3))
        } else {
            // `ExternAttrData` is a structure with the single field `entries : List ExternEntry`.
            let mut syms = Vec::new();
            let mut l = ctor_get(d, 3);
            while !is_scalar(l) {
                let e = ctor_get(l, 0);
                if !is_scalar(e) && (tag(e) == 2) {
                    syms.push(str_ref(ctor_get(e, 1)).to_string());
                }
                l = ctor_get(l, 1);
            }
            DeclHead::new(name, params, ret, Some(syms), bx(0))
        }
    }
}

/// Resolves function names to function ids while decoding.
pub trait Resolve {
    fn fun(&mut self, name: O) -> u32;
}

struct Dec<'a, R: Resolve> {
    r: &'a mut R,
    jps: Vec<Option<JoinPoint>>,
    /// The join points in scope: Lean's index and ours.
    scope: Vec<(u32, u32)>,
    nvars: u32,
}

impl<R: Resolve> Dec<'_, R> {
    fn var(&mut self, o: O) -> u32 {
        let v = nat(o);
        self.nvars = self.nvars.max(v + 1);
        v
    }
    unsafe fn arg(&mut self, o: O) -> Arg {
        unsafe { if is_scalar(o) { Arg::Erased } else { Arg::Var(self.var(ctor_get(o, 0))) } }
    }
    unsafe fn args(&mut self, a: O) -> Vec<Arg> {
        unsafe { (0..array_size(a)).map(|i| self.arg(array_get(a, i))).collect() }
    }
    unsafe fn ctor_info(&mut self, o: O) -> CtorInfo {
        unsafe {
            let name = ctor_get(o, 0);
            let info = CtorInfo {
                name,
                cidx: nat(ctor_get(o, 1)),
                size: nat(ctor_get(o, 2)),
                usize: nat(ctor_get(o, 3)),
                ssize: nat(ctor_get(o, 4)),
            };
            crate::view::check_layout(&info);
            info
        }
    }
    unsafe fn expr(&mut self, e: O) -> Expr {
        unsafe {
            let f = |i| ctor_get(e, i);
            match tag(e) {
                0 => Expr::Ctor(self.ctor_info(f(0)), self.args(f(1))),
                1 => Expr::Reset(nat(f(0)), self.var(f(1))),
                2 => {
                    let x = self.var(f(0));
                    let i = self.ctor_info(f(1));
                    let ys = self.args(f(2));
                    Expr::Reuse(x, i, *ctor_scalar(e, 3, 0) != 0, ys)
                }
                3 => Expr::Proj(nat(f(0)), self.var(f(1))),
                4 => Expr::UProj(nat(f(0)), self.var(f(1))),
                5 => Expr::SProj(nat(f(0)), nat(f(1)), self.var(f(2))),
                6 => Expr::Fap(self.r.fun(f(0)), self.args(f(1))),
                7 => Expr::Pap(self.r.fun(f(0)), self.args(f(1))),
                8 => Expr::Ap(self.var(f(0)), self.args(f(1))),
                9 => Expr::Box(decode_ty(f(0)), self.var(f(1))),
                10 => Expr::Unbox(self.var(f(0))),
                11 => {
                    let v = f(0);
                    let string = tag(v) != 0;
                    // `lasting_literal` makes the literal persistent.
                    let x = Ref::from_raw(lasting_literal(ctor_get(v, 0), string));
                    Expr::Lit(if string { Lit::Str(x.cast()) } else { Lit::Num(x.cast()) })
                }
                12 => Expr::IsShared(self.var(f(0))),
                k => panic!("IR expression {k}"),
            }
        }
    }
    unsafe fn block(&mut self, mut b: O) -> Block {
        unsafe {
            let mut instrs = Vec::new();
            let depth = self.scope.len();
            let term = loop {
                if is_scalar(b) {
                    assert_eq!(unbx(b), 12, "scalar IR body");
                    break Term::Unreachable;
                }
                let f = |i| ctor_get(b, i);
                match tag(b) {
                    0 => {
                        let x = self.var(f(0));
                        instrs.push(Instr::VDecl(x, decode_ty(f(1)), self.expr(f(2))));
                        b = f(3);
                    }
                    1 => {
                        let j = nat(f(0));
                        let params = decode_params(f(1));
                        for p in &params {
                            self.nvars = self.nvars.max(p.x + 1);
                        }
                        let ours = self.jps.len() as u32;
                        self.jps.push(None);
                        // The join point's body sees the join points declared before it, not itself.
                        let body = self.block(f(2));
                        self.jps[ours as usize] = Some(JoinPoint { params, body });
                        self.scope.push((j, ours));
                        b = f(3);
                    }
                    2 => {
                        instrs.push(Instr::Set(self.var(f(0)), nat(f(1)), self.arg(f(2))));
                        b = f(3);
                    }
                    3 => {
                        instrs.push(Instr::SetTag(self.var(f(0)), nat(f(1))));
                        b = f(2);
                    }
                    4 => {
                        instrs.push(Instr::USet(self.var(f(0)), nat(f(1)), self.var(f(2))));
                        b = f(3);
                    }
                    5 => {
                        instrs.push(Instr::SSet(self.var(f(0)), nat(f(1)), nat(f(2)), self.var(f(3)), decode_ty(f(4))));
                        b = f(5);
                    }
                    6 | 7 => {
                        let x = self.var(f(0));
                        let n = nat(f(1));
                        let checked = *ctor_scalar(b, 3, 0) != 0;
                        let persistent = *ctor_scalar(b, 3, 1) != 0;
                        let _ = persistent;
                        instrs.push(if tag(b) == 6 { Instr::Inc(x, n, checked) } else { Instr::Dec(x, n, checked) });
                        b = f(2);
                    }
                    8 => {
                        instrs.push(Instr::Del(self.var(f(0))));
                        b = f(1);
                    }
                    9 => {
                        let x = self.var(f(1));
                        let ty = decode_ty(f(2));
                        let cs = f(3);
                        let mut alts = Vec::new();
                        let mut tid = f(0);
                        for i in 0..array_size(cs) {
                            let a = array_get(cs, i);
                            if tag(a) == 0 {
                                let info = ctor_get(a, 0);
                                // A constructor's name is its type's, one component longer, and one more for the
                                // implementation of a type with computed fields (`Lean.Expr.const._impl`).
                                let ctor = ctor_get(info, 0);
                                if !is_scalar(ctor) {
                                    let last = ctor_get(ctor, 1);
                                    let implemented = tag(ctor) == 1 && str_bytes(last) == b"_impl";
                                    tid = ctor_get(ctor, 0);
                                    if implemented && !is_scalar(tid) { tid = ctor_get(tid, 0); }
                                }
                                let scalar = (2..5).all(|k| nat(ctor_get(info, k)) == 0);
                                alts.push((Some(nat(ctor_get(info, 1))), scalar, self.block(ctor_get(a, 1))));
                            } else {
                                alts.push((None, false, self.block(ctor_get(a, 0))));
                            }
                        }
                        break Term::Case(tid, x, ty, alts);
                    }
                    10 => break Term::Ret(self.arg(f(0))),
                    11 => {
                        let j = nat(f(0));
                        let ours = self.scope.iter().rev().find(|s| s.0 == j).unwrap_or_else(|| panic!("jump to undeclared block_{j}")).1;
                        break Term::Jmp(ours, self.args(f(1)));
                    }
                    k => panic!("IR body {k}"),
                }
            };
            self.scope.truncate(depth);
            Block { instrs, term: Box::new(term) }
        }
    }
}

pub unsafe fn decode_code<R: Resolve>(head: &DeclHead, r: &mut R) -> Code {
    let mut d = Dec { r, jps: Vec::new(), scope: Vec::new(), nvars: 0 };
    for p in &head.params {
        d.nvars = d.nvars.max(p.x + 1);
    }
    let body = unsafe { d.block(head.body()) };
    let nvars = d.nvars;
    Code { body, jps: d.jps.into_iter().map(|j| j.unwrap()).collect(), nvars, params: head.params.iter().map(|p| p.x).collect() }
}

pub fn ty_string(t: &Ty) -> &'static str {
    match t {
        Ty::Float => "float",
        Ty::U8 => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::USize => "usize",
        Ty::Erased => "◾",
        Ty::Object => "obj",
        Ty::TObject => "tobj",
        Ty::Float32 => "float32",
        Ty::Struct => "struct",
        Ty::Union => "union",
        Ty::Tagged => "tagged",
        Ty::Void => "void",
    }
}

pub fn head_string(h: &DeclHead) -> String {
    let mut s = format!("def {}", name_string(h.name()));
    for p in &h.params {
        s += &format!(" (x_{} : {}{})", p.x, if p.borrow { "@& " } else { "" }, ty_string(&p.ty));
    }
    s += &format!(" : {}", ty_string(&h.ret));
    s
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_packed_signature_unpacks_to_the_one_packed() {
        let params = vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 7, borrow: false, ty: Ty::U64 },
            Param { x: 70_000, borrow: false, ty: Ty::Struct }];
        for (ret, ext) in [(Ty::Tagged, None), (Ty::Void, Some(vec!["lean_io_prim".to_string(), String::new()]))] {
            let head = DeclHead::new(bx(0), params.clone(), ret, ext.clone(), bx(0));
            let mut packed = Vec::new();
            head.pack(&mut packed);
            packed.push(0xff);
            let back = unsafe { DeclHead::unpack(packed.as_ptr(), bx(0)) };
            assert_eq!(back.ret, ret);
            assert_eq!(back.ext, ext);
            assert_eq!(back.params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>(),
                params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>());
            let head = unsafe { Head::from_image_packed(16 as O, packed.as_ptr()) };
            assert_eq!(head.is_extern(), ext.is_some());
        }
    }

    use super::*;

    #[test]
    fn signatures_decode_on_use_and_keep_generated_sources_alive() {
        unsafe {
            let name = crate::images::mk_name("Deferred.signature");
            let params = crate::prims::array::mk_array(&[]);
            let declaration = alloc_ctor(0, 4, 0);
            for (i, value) in [name, params, bx(7), bx(0)].into_iter().enumerate() {
                ctor_set(declaration, i, value);
            }
            let mut head = Head::new(declaration);
            dec(declaration);
            assert!(head.decoded.get().is_none());
            assert!(!head.is_extern());
            assert!(head.extern_symbols().is_none());
            assert!(head.decoded.get().is_none());
            assert!(head.params.is_empty());
            assert_eq!(name_string(head.name()), "Deferred.signature");
            assert!(head.ret.is_obj());
            let decoded = &**head.decoded.get().unwrap() as *const DeclHead;
            head.ret = Ty::Erased;
            assert_eq!(decoded, &*head as *const DeclHead);
            assert!(!head.ret.is_obj());
            let mut changed = head.clone();
            changed.ret = Ty::Object;
            assert!(changed.ret.is_obj());
            assert!(!head.ret.is_obj());
        }
    }

    #[test]
    fn heap_ir_literals_survive_repeated_owned_uses() {
        unsafe {
            let local = mk_string("local");
            assert_eq!(lasting_literal(local, true), local);
            assert!(is_persistent(local));

            let shared = mk_string(" ");
            mark_mt(shared);
            let literal = lasting_literal(shared, true);
            assert_ne!(literal, shared);
            assert!(is_persistent(literal));
            dec(shared);
            for _ in 0..8 { inc(literal); dec(literal); }
            assert_eq!(str_ref(literal), " ");

            let shared_num = crate::prims::num::mk_nat(num_bigint::BigInt::from(u64::MAX));
            mark_mt(shared_num);
            let number = lasting_literal(shared_num, false);
            assert_ne!(number, shared_num);
            assert!(is_persistent(number));
            dec(shared_num);
            for _ in 0..8 { inc(number); dec(number); }
            assert_eq!(mpz_value(number), num_bigint::BigInt::from(u64::MAX));
        }
    }
}
