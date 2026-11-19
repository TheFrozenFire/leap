//! Native code compiled from IR ahead of time (`lean-native`), loaded next to the interpreter.
//!
//! A built library is a shared object holding the native code of modules, each described by a [`Desc`]. Native code
//! keeps the object model and calling conventions of `INTERFACE.md`: every value is a word, a function takes its
//! arguments as its IR declaration says. It reaches the runtime through a [`NativeCtx`] it is passed as its first
//! argument: the entry points of the runtime it needs out of line (calls of functions without native code, closure
//! application, allocation, release, external objects), and per module a table of what the loader resolved:
//!
//! - for each callee (a slot), the native code to call (the callee's own, or the module's stub for slot `k`, which
//!   calls it through [`Rt::call`]), its function id, and a constant's cached value (or for a stub, whether it ran:
//!   the externs native code calls are those it reaches, `Rt::externs_reached`);
//! - the module's string and big-number literals, as persistent objects.
//!
//! A function gets native code only when it runs from its IR (not a primitive, not replaced by the host) and its
//! signature is the one compiled, and only from a module whose image is the one compiled. A trap in native code
//! (a failure of the runtime, never a Lean exception) sets `trapped`; native code returns at once after any call
//! that set it, and the interpreter's entry turns it back into the [`Trap`].
use crate::interp::{Host, Kind, Rt, Trap};
use crate::ir::{Param, Ty};
use crate::name::{mk_cached_name_num, mk_cached_name_str};
use crate::obj::*;

/// The version of the descriptor layout and of the native calling convention; a library of another is refused.
pub const VERSION: u64 = 1;

/// The symbol of a library's index of module descriptors.
pub const INDEX_SYMBOL: &str = "leap_native_index";

/// The words of a slot in a module's table: native code, function id, cached constant, whether cached.
pub const SLOT_WORDS: usize = 4;

/// The most modules native code is loaded for in one process.
const MAX_MODULES: usize = 1 << 14;

/// What native code is passed: the field offsets are part of the calling convention (`lean-native` emits them).
#[repr(C)]
pub struct NativeCtx {
    /// Nonzero after a trap, until the interpreter's entry takes it.
    pub trapped: u64,
    /// The `Rt<H>` running.
    pub rt: *mut (),
    /// By module index, the module's table.
    pub tables: *mut *mut u64,
    /// `call(ctx, fid, args, n)`: [`Rt::call`].
    pub call: unsafe extern "C" fn(*mut NativeCtx, u64, *const u64, u64) -> u64,
    /// `apply(ctx, closure, args, n)`: [`Rt::apply`], the closure and arguments owned.
    pub apply: unsafe extern "C" fn(*mut NativeCtx, u64, *const u64, u64) -> u64,
    /// `constant(ctx, slot)`: the value of the nullary function of the slot, cached there once it is the
    /// declaration's constant value.
    pub constant: unsafe extern "C" fn(*mut NativeCtx, *mut u64) -> u64,
    /// `pap(ctx, fid, args, n)`: a closure of `fid` with the `n` owned arguments.
    pub pap: unsafe extern "C" fn(*mut NativeCtx, u64, *const u64, u64) -> u64,
    /// `alloc_ctor(tag, objects, scalar bytes)`.
    pub alloc_ctor: unsafe extern "C" fn(u64, u64, u64) -> u64,
    /// `dec` of an object whose count is 1.
    pub free: unsafe extern "C" fn(u64),
    /// `del`: the cell alone.
    pub free_cell: unsafe extern "C" fn(u64),
    /// `ext_tag(ctx, o)`, `ext_proj(ctx, o, i)`, `ext_sproj(ctx, o, n, off)`: the host's meaning of external objects.
    pub ext_tag: unsafe extern "C" fn(*mut NativeCtx, u64) -> u64,
    pub ext_proj: unsafe extern "C" fn(*mut NativeCtx, u64, u64) -> u64,
    pub ext_sproj: unsafe extern "C" fn(*mut NativeCtx, u64, u64, u64) -> u64,
    /// `trap(ctx, message, length)`.
    pub trap: unsafe extern "C" fn(*mut NativeCtx, *const u8, u64),
    /// `reached(ctx, fid)`: native code calls `fid` through its stub for the first time (the externs it reaches).
    pub reached: unsafe extern "C" fn(*mut NativeCtx, u64),
}

/// A function's native code: the entry native code calls (`tailcc`, the context then the arguments as words) and the
/// adapter the interpreter calls (the context and a pointer to the argument words).
#[derive(Clone, Copy)]
pub struct NativeFn {
    pub direct: *const (),
    pub adapter: Adapter,
}

pub type Adapter = unsafe extern "C" fn(*mut NativeCtx, *const u64) -> u64;

/// A library's index of module descriptors.
#[repr(C)]
pub struct Index {
    pub version: u64,
    pub n: u64,
    pub modules: *const *const Desc,
}

/// A module's native code.
#[repr(C)]
pub struct Desc {
    /// The module's index in the process, which its code reads (written by the first loader).
    pub index: *mut u64,
    /// The module's name ([`encode_name`]) and the hash of its IR image ([`image_hash`]), whose objects its literals are.
    pub name: *const u8,
    pub image_hash: *const [u8; 32],
    pub nfuns: u64,
    pub funs: *const FunDesc,
    pub nslots: u64,
    /// Each slot's callee name.
    pub slot_names: *const *const u8,
    /// Each slot's stub (null for a slot only applied partially or read as a constant).
    pub slot_stubs: *const *const (),
    pub nlits: u64,
    pub lits: *const LitDesc,
    /// The functions whose common case the code runs inline on objects: they must take their arguments as the rule
    /// says.
    pub nprims: u64,
    pub prims: *const PrimDesc,
}

#[repr(C)]
pub struct FunDesc {
    pub name: *const u8,
    pub direct: *const (),
    pub adapter: Option<Adapter>,
    pub sig: u64,
}

/// A function native code runs inline in its common case, and how it must take its arguments: by argument, `b`
/// borrowed, `o` owned, `-` either (NUL-terminated), or `B` for every object argument borrowed.
#[repr(C)]
pub struct PrimDesc {
    pub name: *const u8,
    pub rule: *const std::ffi::c_char,
}

/// A literal: the object at offset `len` of the module's IR image (kind 2), or one made from `bytes`: a string (kind 0,
/// UTF-8) or a natural number (kind 1, decimal digits).
#[repr(C)]
pub struct LitDesc {
    pub kind: u64,
    pub bytes: *const u8,
    pub len: u64,
}

/// A name as bytes: the number of components, then each from the root: `1`, a 4-byte length and the UTF-8 text, or
/// `2` and an 8-byte number (little endian).
pub fn encode_name(n: O) -> Vec<u8> {
    let cs = unsafe { crate::name::components(n) };
    let mut v = (cs.len() as u32).to_le_bytes().to_vec();
    for c in cs {
        match c {
            crate::name::Comp::Str(s) => {
                v.push(1);
                v.extend((s.len() as u32).to_le_bytes());
                v.extend(s.as_bytes());
            }
            crate::name::Comp::Num(k) => {
                v.push(2);
                v.extend(k.to_le_bytes());
            }
        }
    }
    v
}

/// The persistent name of [`encode_name`]'s bytes at `p`.
pub unsafe fn decode_name(p: *const u8) -> O {
    unsafe {
        let rd = |at: usize, n: usize| std::slice::from_raw_parts(p.add(at), n);
        let k = u32::from_le_bytes(rd(0, 4).try_into().unwrap());
        let mut at = 4;
        let mut n = bx(0);
        for _ in 0..k {
            if *p.add(at) == 1 {
                let len = u32::from_le_bytes(rd(at + 1, 4).try_into().unwrap()) as usize;
                n = mk_cached_name_str(n, std::str::from_utf8(rd(at + 5, len)).expect("UTF-8 name"));
                at += 5 + len;
            } else {
                n = mk_cached_name_num(n, u64::from_le_bytes(rd(at + 1, 8).try_into().unwrap()) as usize);
                at += 9;
            }
        }
        n
    }
}

/// [`decode_name`] as an ordinary (owned, releasable) object, for lookups.
unsafe fn decode_name_temp(p: *const u8) -> O {
    unsafe {
        let rd = |at: usize, n: usize| std::slice::from_raw_parts(p.add(at), n);
        let k = u32::from_le_bytes(rd(0, 4).try_into().unwrap());
        let mut at = 4;
        let mut n = bx(0);
        for _ in 0..k {
            if *p.add(at) == 1 {
                let len = u32::from_le_bytes(rd(at + 1, 4).try_into().unwrap()) as usize;
                n = crate::name::mk_name_str(n, std::str::from_utf8_unchecked(rd(at + 5, len)));
                at += 5 + len;
            } else {
                n = crate::name::mk_name_num(n, u64::from_le_bytes(rd(at + 1, 8).try_into().unwrap()) as usize);
                at += 9;
            }
        }
        n
    }
}

fn ty_code(t: Ty) -> u8 {
    match t {
        Ty::Float => 0,
        Ty::U8 => 1,
        Ty::U16 => 2,
        Ty::U32 => 3,
        Ty::U64 => 4,
        Ty::USize => 5,
        Ty::Erased => 6,
        Ty::Object => 7,
        Ty::TObject => 8,
        Ty::Float32 => 9,
        Ty::Struct => 10,
        Ty::Union => 11,
        Ty::Tagged => 12,
        Ty::Void => 13,
    }
}

/// A hash of a signature: each parameter's type and whether it is borrowed, and the result type.
pub fn sig_hash(params: &[Param], ret: Ty) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    let mut eat = |b: u8| h = (h ^ b as u64).wrapping_mul(0x100000001b3);
    for p in params {
        eat(ty_code(p.ty));
        eat(p.borrow as u8);
    }
    eat(0xff);
    eat(ty_code(ret));
    h
}

/// The hash of a module's IR image: its `.ir` and `.ir.sig`, or its `.olean` for a module outside the module system
/// (`path` without extension, as [`crate::images::Module::path`]).
pub fn image_hash(path: &std::path::Path) -> std::io::Result<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
    for ext in parts {
        h.update_reader(std::fs::File::open(path.with_extension(ext))?)?;
    }
    Ok(*h.finalize().as_bytes())
}

/// The process's module indices, by descriptor address.
static MODULES: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());

fn module_index(d: *const Desc) -> u64 {
    let mut m = MODULES.lock().unwrap();
    let i = match m.iter().position(|&x| x == d as usize) {
        Some(i) => i,
        None => {
            assert!(m.len() < MAX_MODULES, "too many native modules");
            m.push(d as usize);
            m.len() - 1
        }
    };
    unsafe { *(*d).index = i as u64 };
    i as u64
}

/// A runtime's native code: the context, the modules' tables and the trap native code raised.
pub struct State {
    pub ctx: Box<NativeCtx>,
    tables: Box<[*mut u64]>,
    /// The loaded modules: descriptor and table.
    modules: Vec<(*const Desc, Box<[u64]>)>,
    pub trap: Option<Trap>,
}

impl State {
    fn new<H: Host>() -> Box<State> {
        let mut tables = vec![std::ptr::null_mut(); MAX_MODULES].into_boxed_slice();
        let ctx = Box::new(NativeCtx {
            trapped: 0,
            rt: std::ptr::null_mut(),
            tables: tables.as_mut_ptr(),
            call: n_call::<H>,
            apply: n_apply::<H>,
            constant: n_constant::<H>,
            pap: n_pap::<H>,
            alloc_ctor: n_alloc_ctor,
            free: n_free,
            free_cell: n_free_cell,
            ext_tag: n_ext_tag::<H>,
            ext_proj: n_ext_proj::<H>,
            ext_sproj: n_ext_sproj::<H>,
            trap: n_trap::<H>,
            reached: n_reached::<H>,
        });
        Box::new(State { ctx, tables, modules: Vec::new(), trap: None })
    }
}

/// What [`Rt::load_native`] did.
#[derive(Debug, Default)]
pub struct Loaded {
    pub modules: usize,
    pub functions: usize,
    /// Modules whose image is not the one compiled, or not loaded.
    pub stale: Vec<String>,
}

unsafe fn rt<'a, H: Host>(ctx: *mut NativeCtx) -> &'a mut Rt<H> {
    unsafe { &mut *((*ctx).rt as *mut Rt<H>) }
}

unsafe fn raise<H: Host>(ctx: *mut NativeCtx, t: Trap) -> u64 {
    unsafe {
        let st = rt::<H>(ctx).native.as_mut().expect("native state");
        if st.trap.is_none() { st.trap = Some(t); }
        (*ctx).trapped = 1;
    }
    0
}

unsafe fn ok<H: Host>(ctx: *mut NativeCtx, r: Result<u64, Trap>) -> u64 {
    match r {
        Ok(v) => v,
        Err(t) => unsafe { raise::<H>(ctx, t) },
    }
}

unsafe extern "C" fn n_call<H: Host>(ctx: *mut NativeCtx, f: u64, args: *const u64, n: u64) -> u64 {
    unsafe {
        let a = std::slice::from_raw_parts(args, n as usize);
        let r = rt::<H>(ctx).call_from_native(f as u32, a);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_apply<H: Host>(ctx: *mut NativeCtx, c: u64, args: *const u64, n: u64) -> u64 {
    unsafe {
        let a = std::slice::from_raw_parts(args as *const O, n as usize);
        let r = rt::<H>(ctx).apply(c as O, a).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_constant<H: Host>(ctx: *mut NativeCtx, slot: *mut u64) -> u64 {
    unsafe {
        let f = *slot.add(1) as u32;
        let rt = rt::<H>(ctx);
        let r = rt.call(f, &[]);
        if let Ok(v) = r
            && rt.is_constant(f)
        {
            *slot.add(2) = v;
            *slot.add(3) = 1;
        }
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_pap<H: Host>(ctx: *mut NativeCtx, f: u64, args: *const u64, n: u64) -> u64 {
    unsafe {
        let a = std::slice::from_raw_parts(args, n as usize);
        let r = rt::<H>(ctx).partial_application(f as u32, a);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_alloc_ctor(tag: u64, objs: u64, scalars: u64) -> u64 {
    unsafe { alloc_ctor(tag as u8, objs as usize, scalars as usize) as u64 }
}

unsafe extern "C" fn n_free(o: u64) {
    dec(o as O)
}

unsafe extern "C" fn n_free_cell(o: u64) {
    unsafe { free_cell(o as O) }
}

unsafe extern "C" fn n_ext_tag<H: Host>(ctx: *mut NativeCtx, o: u64) -> u64 {
    unsafe {
        let r = H::ext_tag(rt::<H>(ctx), o as O).map(|t| t as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_proj<H: Host>(ctx: *mut NativeCtx, o: u64, i: u64) -> u64 {
    unsafe {
        let r = H::ext_proj(rt::<H>(ctx), o as O, i as usize).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_sproj<H: Host>(ctx: *mut NativeCtx, o: u64, n: u64, off: u64) -> u64 {
    unsafe {
        let r = H::ext_sproj(rt::<H>(ctx), o as O, n as usize, off as usize);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_trap<H: Host>(ctx: *mut NativeCtx, msg: *const u8, len: u64) {
    unsafe {
        let m = String::from_utf8_lossy(std::slice::from_raw_parts(msg, len as usize)).into_owned();
        raise::<H>(ctx, Trap(m));
    }
}

unsafe extern "C" fn n_reached<H: Host>(ctx: *mut NativeCtx, f: u64) {
    let rt = unsafe { rt::<H>(ctx) };
    let fun = &rt.fns[f as usize];
    if matches!(fun.kind, Kind::Prim(..)) && fun.head.as_ref().is_some_and(|h| h.ext.is_some()) {
        rt.externs_reached.insert(f as u32);
    }
}

impl<H: Host> Rt<H> {
    /// Run native code through its adapter on `args`, as the interpreter calls a function.
    #[inline]
    pub(crate) fn call_native(&mut self, adapter: Adapter, args: &[u64]) -> Result<u64, Trap> {
        let me = self as *mut Rt<H> as *mut ();
        let st = self.native.as_mut().expect("native state");
        let ctx = &mut *st.ctx as *mut NativeCtx;
        unsafe {
            (*ctx).rt = me;
            let r = adapter(ctx, args.as_ptr());
            if (*ctx).trapped != 0 {
                (*ctx).trapped = 0;
                let st = self.native.as_mut().expect("native state");
                return Err(st.trap.take().unwrap_or_else(|| Trap("trap in native code".into())));
            }
            Ok(r)
        }
    }

    /// Load the native code of the library at `lib` for the functions of modules whose IR image `image` gives as the
    /// one compiled: its hash and where it is mapped. Call after the IR is added and the host's replacements are
    /// registered.
    pub fn load_native(&mut self, lib: &std::path::Path, image: &mut dyn FnMut(O) -> Option<([u8; 32], usize)>) -> Result<Loaded, String> {
        if cfg!(feature = "rc-check") {
            return Ok(Loaded::default());
        }
        if self.native.is_none() {
            self.native = Some(State::new::<H>());
        }
        let path = std::ffi::CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        let index = unsafe {
            let h = libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
            if h.is_null() {
                let e = std::ffi::CStr::from_ptr(libc::dlerror()).to_string_lossy().into_owned();
                return Err(format!("loading {}: {e}", lib.display()));
            }
            let sym = std::ffi::CString::new(INDEX_SYMBOL).unwrap();
            let p = libc::dlsym(h, sym.as_ptr()) as *const Index;
            if p.is_null() {
                return Err(format!("{} has no {INDEX_SYMBOL}", lib.display()));
            }
            &*p
        };
        if index.version != VERSION {
            return Err(format!("{} is of native version {}, not {VERSION}", lib.display(), index.version));
        }
        let mut loaded = Loaded::default();
        for i in 0..index.n as usize {
            let d = unsafe { &**index.modules.add(i) };
            let name = unsafe { decode_name_temp(d.name) };
            let found = image(name);
            let module = crate::name::name_string(name);
            dec(name);
            let begin = match found {
                Some((hash, begin)) if hash == unsafe { *d.image_hash } => begin,
                _ => {
                    loaded.stale.push(module);
                    continue;
                }
            };
            self.check_prims(d)?;
            let mi = module_index(d);
            let mut table = vec![0u64; SLOT_WORDS * d.nslots as usize + d.nlits as usize].into_boxed_slice();
            for k in 0..d.nslots as usize {
                table[SLOT_WORDS * k + 1] = self.slot_fun(unsafe { *d.slot_names.add(k) }) as u64;
            }
            for j in 0..d.nlits as usize {
                let l = unsafe { &*d.lits.add(j) };
                if l.kind == 2 {
                    table[SLOT_WORDS * d.nslots as usize + j] = (begin + l.len as usize) as u64;
                    continue;
                }
                let bytes = unsafe { std::slice::from_raw_parts(l.bytes, l.len as usize) };
                let s = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
                let o = if l.kind == 0 {
                    mk_cached_string(s)
                } else {
                    let v: num_bigint::BigInt = s.parse().map_err(|_| format!("literal {s}"))?;
                    let o = alloc_mpz(v);
                    mark_persistent(o);
                    o
                };
                table[SLOT_WORDS * d.nslots as usize + j] = o as u64;
            }
            for k in 0..d.nfuns as usize {
                let fd = unsafe { &*d.funs.add(k) };
                let Some(adapter) = fd.adapter else { continue };
                let n = unsafe { decode_name_temp(fd.name) };
                let f = self.find(n);
                dec(n);
                let Some(f) = f else { continue };
                let fun = &self.fns[f as usize];
                let Some(h) = &fun.head else { continue };
                if !matches!(fun.kind, Kind::Ir) || fun.host || h.ext.is_some() || sig_hash(&h.params, h.ret) != fd.sig {
                    continue;
                }
                self.set_native(f, NativeFn { direct: fd.direct, adapter });
                loaded.functions += 1;
            }
            let st = self.native.as_mut().unwrap();
            st.tables[mi as usize] = table.as_mut_ptr();
            st.modules.push((d as *const Desc, table));
            loaded.modules += 1;
        }
        self.link_native();
        Ok(loaded)
    }

    /// The function named by the encoded name at `p`, registered if it is new.
    fn slot_fun(&mut self, p: *const u8) -> u32 {
        let n = unsafe { decode_name_temp(p) };
        let f = self.find(n);
        dec(n);
        f.unwrap_or_else(|| self.fun_id(unsafe { decode_name(p) }))
    }

    /// The functions a module runs inline on objects must take their arguments as its code assumes.
    fn check_prims(&mut self, d: &Desc) -> Result<(), String> {
        for k in 0..d.nprims as usize {
            let p = unsafe { &*d.prims.add(k) };
            let n = unsafe { decode_name_temp(p.name) };
            let f = self.find(n);
            let name = crate::name::name_string(n);
            dec(n);
            let Some(f) = f else { continue };
            let rule = unsafe { std::ffi::CStr::from_ptr(p.rule) }.to_bytes();
            let Some(h) = &self.fns[f as usize].head else { continue };
            let ok = if rule == b"B" {
                h.params.iter().all(|p| !p.ty.is_obj() || p.borrow)
            } else {
                rule.len() <= h.params.len() && rule.iter().zip(&h.params).all(|(r, p)| match r {
                    b'b' => !p.ty.is_obj() || p.borrow,
                    b'o' => p.ty.is_obj() && !p.borrow,
                    _ => true,
                })
            };
            if !ok {
                return Err(format!("native code runs {name} inline, which here does not take its arguments as {}", String::from_utf8_lossy(rule)));
            }
        }
        Ok(())
    }

    /// Point every slot at its callee's native code, or at the slot's stub.
    pub(crate) fn link_native(&mut self) {
        let Some(st) = self.native.as_mut() else { return };
        for (d, table) in &mut st.modules {
            let d = unsafe { &**d };
            for k in 0..d.nslots as usize {
                let f = table[SLOT_WORDS * k + 1] as usize;
                let stub = unsafe { *d.slot_stubs.add(k) };
                table[SLOT_WORDS * k] = match self.fns[f].native {
                    Some(n) => n.direct as u64,
                    None => stub as u64,
                };
            }
        }
    }
}
