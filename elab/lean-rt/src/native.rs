//! Native code compiled from IR ahead of time (`lean-native`), loaded next to the interpreter.
//!
//! A built library is a shared object holding the native code of modules, each described by a [`Desc`]. Native code
//! keeps the object model and calling conventions of `INTERFACE.md`: every value is a word, a function takes its
//! arguments as its IR declaration says. It reaches the runtime through a [`NativeCtx`] it is passed as its first
//! argument: the entry points of the runtime it needs out of line (calls of functions without native code, closure
//! application, allocation, release, external objects), and per module a table, made when the module's code first
//! runs:
//!
//! - for each callee (a slot), the native code to call (the callee's own, or the module's stub for slot `k`, which
//!   calls it through [`Rt::call`]), its function id, and a constant's cached value (or for a stub, whether it ran:
//!   the externs native code calls are those it reaches, `Rt::externs_reached`). A slot starts pointing at its stub,
//!   and is resolved on its first use from the callee name the code passes;
//! - the module's string and big-number literals, as persistent objects.
//!
//! A function gets native code only when it runs from its IR (not a primitive, not replaced by the host) and its
//! signature is the one compiled, and only from a module whose image is the one compiled. A trap in native code
//! (a failure of the runtime, never a Lean exception) sets `trapped`; native code returns at once after any call
//! that set it, and the interpreter's entry turns it back into the [`Trap`].
use crate::interp::{Host, Kind, Rt, Trap};
use crate::name::{mk_cached_name_num, mk_cached_name_str};
use crate::obj::*;

/// The version of the descriptor layout and of the native calling convention; a library of another is refused.
pub const VERSION: u64 = 9;

/// The symbol of a library's index of module descriptors.
pub const INDEX_SYMBOL: &str = "leap_native_index";

/// The words of a slot in a module's table: the code a call runs (the callee's native code, or the slot's stub), the
/// callee's function id plus one (0 while unresolved; [`PRIM_BIT`] set for a primitive), a cached constant and whether
/// it is cached or, for a call, whether its stub ran.
pub const SLOT_WORDS: usize = 4;

/// An external object's header `other` byte when it carries what the host knows of it as a constructor value
/// (`obj::alloc_external_fields`): its tag plus one at byte `EXTERNAL_TAG_OFFSET` and up to `EXTERNAL_FIELD_COUNT`
/// of its fields from byte `EXTERNAL_FIELDS_OFFSET`, each borrowed from the host, 0 where it knows none. Native code
/// reads them without calling the host.
pub const EXTERNAL_FIELDS: u8 = 2;
pub const EXTERNAL_TAG_OFFSET: usize = 24;
pub const EXTERNAL_FIELDS_OFFSET: usize = 32;
pub const EXTERNAL_FIELD_COUNT: usize = 4;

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
    pub apply: unsafe extern "C" fn(*mut NativeCtx, Obj, *const Obj, u64) -> u64,
    /// `constant(ctx, slot, name)`: the value of the nullary function of the slot (whose callee is `name`), cached there
    /// once it is the declaration's constant value.
    pub constant: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// `pap(ctx, slot, name, args, n)`: a closure of the slot's function with the `n` owned arguments.
    pub pap: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8, *const Obj, u64) -> u64,
    /// `alloc_ctor(tag, objects, scalar bytes)`: a new constructor object, owned.
    pub alloc_ctor: unsafe extern "C" fn(u64, u64, u64) -> Obj,
    /// `free(o)`: releases the owned `o` (native code calls it when the count is 1, checked code for every `dec`).
    pub free: unsafe extern "C" fn(Obj),
    /// `del`: the cell alone, whose fields native code took over, so no value.
    pub free_cell: unsafe extern "C" fn(u64),
    /// `ext_tag(ctx, o)`, `ext_proj(ctx, o, i)`, `ext_sproj(ctx, o, n, off)`: the host's meaning of the borrowed external
    /// object `o`; `ext_proj`'s result is borrowed from `o`.
    pub ext_tag: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>) -> u64,
    pub ext_proj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64) -> u64,
    pub ext_sproj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64, u64) -> u64,
    /// `trap(ctx, message, length)`.
    pub trap: unsafe extern "C" fn(*mut NativeCtx, *const u8, u64),
    /// `first(ctx, slot, name)`: the stub of a slot runs for the first time: resolve the slot, record its callee among
    /// the externs reached, and give its function id.
    pub first: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// `table(ctx, index)`: the table of the module of that index, made on the first entry into the module's code.
    pub table: unsafe extern "C" fn(*mut NativeCtx, u64) -> *mut u64,
    /// The runtime's name and expression helpers of the host forms (`Bi::for_host`): `name_node(parent, component,
    /// kind)`, `name_cmp(a, b)` (`Name.quickCmp` as 0, 1, 2), `app_data(f, a)` (`Expr.mkAppData`).
    pub name_node: unsafe extern "C" fn(Obj, Obj, u64) -> Obj,
    pub name_cmp: unsafe extern "C" fn(Ref<'_>, Ref<'_>) -> u64,
    pub app_data: unsafe extern "C" fn(u64, u64) -> u64,
    /// The runtime thread's small-object free lists and heartbeat count (`obj::small_lists`), which native code pops
    /// and counts as `alloc_ctor` does, calling it when a list is empty.
    pub heads: *mut *mut u8,
    pub beats: *mut u64,
    /// `expr_app(ctx, f, a)`: `Expr.app._override` on owned arguments ([`Rt::expr_app`]), for those of the host.
    pub expr_app: unsafe extern "C" fn(*mut NativeCtx, Obj, Obj) -> u64,
    /// `inc(o, n)` and `live(o)`: the runtime's `inc_n` and `check_live`, which [`CHECKED`] code calls for every
    /// reference count increment and before it reads or writes an object.
    pub inc: unsafe extern "C" fn(Ref<'_>, u32),
    pub live: unsafe extern "C" fn(Ref<'_>),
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

/// A module's native code. Its arrays refer to code and data by self-relative offsets ([`rel`]), so that loading the
/// library relocates nothing in them.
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
    /// Each slot's stub (none for a slot only applied partially or read as a constant).
    pub slot_stubs: *const i64,
    pub nlits: u64,
    pub lits: *const LitDesc,
    /// The functions whose common case the code runs inline on objects: they must take their arguments as the rule
    /// says.
    pub nprims: u64,
    pub prims: *const PrimDesc,
    /// In a profiling build, a byte per function that its code sets when it runs; null otherwise.
    pub hits: *const u8,
}

#[repr(C)]
pub struct FunDesc {
    /// The function's IR declaration: its offset in the module's IR image.
    pub decl: u64,
    pub direct: i64,
    pub adapter: i64,
    pub nparams: u64,
}

/// The address a self-relative offset at `p` refers to (null for offset 0).
pub unsafe fn rel(p: *const i64) -> *const u8 {
    unsafe { if *p == 0 { std::ptr::null() } else { (p as *const u8).offset(*p as isize) } }
}

/// A function native code runs inline in its common case, and how it must take its arguments: by argument, `b`
/// borrowed, `o` owned, `-` either (NUL-terminated), `B` for every object argument borrowed, or `H:` and a host form
/// (`Bi::for_host`) the interpreter must run for it too.
#[repr(C)]
pub struct PrimDesc {
    pub name: i64,
    pub rule: i64,
}

/// A literal: the object at offset `len` of the module's IR image (kind 2), or one made from `bytes`: a string (kind 0,
/// UTF-8) or a natural number (kind 1, decimal digits).
#[repr(C)]
pub struct LitDesc {
    pub kind: u64,
    pub bytes: i64,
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
pub(crate) unsafe fn decode_name_temp(p: *const u8) -> O {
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

/// Image hashes by the identity of their files, kept in a file so that a process hashes only the images that changed.
pub struct HashCache {
    file: std::path::PathBuf,
    known: rustc_hash::FxHashMap<String, (String, [u8; 32])>,
    added: bool,
}

impl HashCache {
    pub fn open(file: std::path::PathBuf) -> HashCache {
        let mut known = rustc_hash::FxHashMap::default();
        for l in std::fs::read_to_string(&file).unwrap_or_default().lines() {
            let mut it = l.splitn(3, ' ');
            if let (Some(id), Some(h), Some(p)) = (it.next(), it.next(), it.next())
                && let Some(h) = unhex(h)
            {
                known.insert(p.to_string(), (id.to_string(), h));
            }
        }
        HashCache { file, known, added: false }
    }

    /// [`image_hash`] of the image at `path`.
    pub fn hash(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
        let mut id = String::new();
        for ext in parts {
            let m = std::fs::metadata(path.with_extension(ext))?;
            id += &hex(&crate::region::file_identity(&m));
        }
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let h = image_hash(path)?;
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// Write the hashes computed, replacing the file.
    pub fn save(&self) {
        if !self.added { return; }
        let mut out = String::new();
        for (p, (id, h)) in &self.known {
            out += &format!("{id} {} {p}\n", hex(h));
        }
        let tmp = self.file.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, out).is_ok() {
            let _ = std::fs::rename(&tmp, &self.file);
        }
    }
}

/// `b` in lowercase hexadecimal.
pub fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = Vec::with_capacity(2 * b.len());
    for &x in b {
        s.push(DIGITS[(x >> 4) as usize]);
        s.push(DIGITS[(x & 15) as usize]);
    }
    String::from_utf8(s).unwrap()
}

fn unhex(s: &str) -> Option<[u8; 32]> {
    let mut h = [0u8; 32];
    if s.len() != 64 { return None; }
    for (i, b) in h.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(h)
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

/// A loaded module: its descriptor, where its IR image is mapped, and its table once made.
struct Module {
    desc: *const Desc,
    begin: usize,
    table: Option<Box<[u64]>>,
}

/// A runtime's native code: the context, the modules' tables and the trap native code raised.
pub struct State {
    pub ctx: Box<NativeCtx>,
    tables: Box<[*mut u64]>,
    /// The loaded modules, and their position by module index.
    modules: Vec<Module>,
    by_index: rustc_hash::FxHashMap<u64, usize>,
    pub trap: Option<Trap>,
    /// Native code of declarations the runtime has not added yet (a build module's, added on their first call), by
    /// the declaration's address: installed when `Rt::add_decl` adds it.
    pending: rustc_hash::FxHashMap<usize, (NativeFn, bool)>,
    /// The functions that run from IR, by the address of their declaration: a library's function is found from the
    /// declaration compiled, without reading the image. Seeded from the runtime's functions when the first library
    /// loads, then kept by `Rt::add_decl`; a function leaves it when it gets native code.
    by_decl: rustc_hash::FxHashMap<usize, u32>,
    /// The functions installed from `pending`.
    late: usize,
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
            first: n_first::<H>,
            table: n_table::<H>,
            name_node: n_name_node,
            name_cmp: n_name_cmp,
            app_data: n_app_data,
            heads: small_lists().0,
            beats: small_lists().1,
            expr_app: n_expr_app::<H>,
            inc: n_inc,
            live: n_live,
        });
        Box::new(State { ctx, tables, modules: Vec::new(), by_index: Default::default(), trap: None, pending: Default::default(), by_decl: Default::default(), late: 0 })
    }
}

/// In a slot's function word (fid + 1), the bit that says the function is a primitive (a runtime or host function
/// over IR values): native code calls it through `call` at the call site, without the slot's stub.
pub const PRIM_BIT: u64 = 1 << 63;

/// Whether this runtime checks reference counts (`rc-check`): native code for it is compiled checked as well
/// (`lean-native`), its libraries kept apart from the others by the compiler's hash.
pub const CHECKED: bool = cfg!(feature = "rc-check");

/// A module's IR image as the runtime loaded it: the hash of its files ([`image_hash`]) and where it is mapped.
pub struct Image {
    pub hash: [u8; 32],
    pub begin: usize,
}

/// The process's resident bytes.
pub fn resident() -> usize {
    std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(0) * 4096
}

/// The resident bytes of the mappings of the file `lib` (native code and data the run touched).
pub fn mapped_resident(lib: &std::path::Path) -> usize {
    let name = lib.canonicalize().unwrap_or(lib.to_path_buf()).display().to_string();
    let smaps = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
    let mut ours = false;
    let mut kb = 0;
    for l in smaps.lines() {
        if let Some(first) = l.split_whitespace().next() && first.contains('-') && !first.ends_with(':') {
            ours = l.ends_with(&name);
        } else if ours && let Some(v) = l.strip_prefix("Rss:") {
            kb += v.trim().trim_end_matches(" kB").trim().parse::<usize>().unwrap_or(0);
        }
    }
    kb * 1024
}

/// What [`Rt::load_native`] did.
#[derive(Debug, Default)]
pub struct Loaded {
    pub modules: usize,
    pub functions: usize,
    /// Resident bytes the process gained mapping the library, before installing its code.
    pub resident_open: usize,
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

unsafe extern "C" fn n_apply<H: Host>(ctx: *mut NativeCtx, c: Obj, args: *const Obj, n: u64) -> u64 {
    unsafe {
        // Rt::apply takes the closure and the arguments over.
        let a = std::slice::from_raw_parts(args as *const O, n as usize);
        let r = rt::<H>(ctx).apply(c.into_raw(), a).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_constant<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    unsafe {
        let rt = rt::<H>(ctx);
        let f = rt.resolve_slot(slot, name);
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

unsafe extern "C" fn n_pap<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8, args: *const Obj, n: u64) -> u64 {
    unsafe {
        // The closure takes the arguments over.
        let a = std::slice::from_raw_parts(args as *const u64, n as usize);
        let rt = rt::<H>(ctx);
        let f = rt.resolve_slot(slot, name);
        let r = rt.partial_application(f, a);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_alloc_ctor(tag: u64, objs: u64, scalars: u64) -> Obj {
    unsafe { Obj::from_raw(alloc_ctor(tag as u8, objs as usize, scalars as usize)) }
}

unsafe extern "C" fn n_free(o: Obj) {
    drop(o)
}

unsafe extern "C" fn n_inc(o: Ref<'_>, n: u32) {
    // Native code takes `n` references of its own, which it releases as the IR says.
    inc_n(o.raw(), n)
}

unsafe extern "C" fn n_live(o: Ref<'_>) {
    check_live(o.raw(), "native code's use")
}

unsafe extern "C" fn n_free_cell(o: u64) {
    unsafe { free_cell(o as O) }
}

unsafe extern "C" fn n_ext_tag<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>) -> u64 {
    unsafe {
        let r = H::ext_tag(rt::<H>(ctx), o.raw()).map(|t| t as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_proj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, i: u64) -> u64 {
    unsafe {
        let r = H::ext_proj(rt::<H>(ctx), o.raw(), i as usize).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_expr_app<H: Host>(ctx: *mut NativeCtx, f: Obj, a: Obj) -> u64 {
    unsafe {
        // Rt::expr_app takes both arguments over.
        let r = rt::<H>(ctx).expr_app(f.into_raw(), a.into_raw()).map(|v| v as u64);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_ext_sproj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, n: u64, off: u64) -> u64 {
    unsafe {
        let r = H::ext_sproj(rt::<H>(ctx), o.raw(), n as usize, off as usize);
        ok::<H>(ctx, r)
    }
}

unsafe extern "C" fn n_trap<H: Host>(ctx: *mut NativeCtx, msg: *const u8, len: u64) {
    unsafe {
        let m = String::from_utf8_lossy(std::slice::from_raw_parts(msg, len as usize)).into_owned();
        raise::<H>(ctx, Trap(m));
    }
}

unsafe extern "C" fn n_first<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    let rt = unsafe { rt::<H>(ctx) };
    let f = unsafe { rt.resolve_slot(slot, name) };
    let fun = &rt.fns[f as usize];
    if matches!(fun.kind, Kind::Prim(..)) {
        if fun.head.as_ref().is_some_and(|h| h.ext.is_some()) {
            rt.externs_reached.insert(f);
        }
        unsafe { *slot.add(1) |= PRIM_BIT };
    }
    f as u64
}

unsafe extern "C" fn n_name_node(p: Obj, c: Obj, kind: u64) -> Obj {
    // name_node takes the prefix and the component over.
    unsafe { Obj::from_raw(crate::name::name_node(p.into_raw(), c.into_raw(), kind as u8)) }
}

unsafe extern "C" fn n_name_cmp(a: Ref<'_>, b: Ref<'_>) -> u64 {
    match unsafe { crate::name::name_quick_cmp(a.raw(), b.raw()) } {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

unsafe extern "C" fn n_app_data(f: u64, a: u64) -> u64 {
    crate::prog::expr_app_data(f, a)
}

unsafe extern "C" fn n_table<H: Host>(ctx: *mut NativeCtx, mi: u64) -> *mut u64 {
    let rt = unsafe { rt::<H>(ctx) };
    let st = rt.native.as_mut().expect("native state");
    let m = &mut st.modules[st.by_index[&mi]];
    let d = unsafe { &*m.desc };
    let ns = d.nslots as usize;
    let mut table = vec![0u64; SLOT_WORDS * ns + d.nlits as usize].into_boxed_slice();
    for k in 0..ns {
        table[SLOT_WORDS * k] = unsafe { rel(d.slot_stubs.add(k)) } as u64;
    }
    for j in 0..d.nlits as usize {
        let l = unsafe { &*d.lits.add(j) };
        table[SLOT_WORDS * ns + j] = if l.kind == 2 {
            (m.begin + l.len as usize) as u64
        } else {
            let bytes = unsafe { std::slice::from_raw_parts(rel(&l.bytes), l.len as usize) };
            let s = std::str::from_utf8(bytes).expect("UTF-8 literal");
            if l.kind == 0 {
                mk_cached_string(s) as u64
            } else {
                let o = alloc_mpz(s.parse().expect("a numeral"));
                mark_persistent(o);
                o as u64
            }
        };
    }
    let p = table.as_mut_ptr();
    m.table = Some(table);
    st.tables[mi as usize] = p;
    p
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
    /// one compiled. Call after the IR is added and the host's replacements are registered.
    pub fn load_native(&mut self, lib: &std::path::Path, image: &mut dyn FnMut(O) -> Option<Image>) -> Result<Loaded, String> {
        if self.native.is_none() {
            let mut st = State::new::<H>();
            st.by_decl.reserve(self.fns.len());
            st.by_decl.extend(self.fns.iter().enumerate()
                .filter(|(_, fun)| matches!(fun.kind, Kind::Ir) && !fun.host && fun.native.is_none())
                .filter_map(|(f, fun)| Some((fun.head.as_ref()?.source() as usize, f as u32))));
            self.native = Some(st);
        }
        let path = std::ffi::CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        let before = resident();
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
        let mut loaded = Loaded { resident_open: resident().saturating_sub(before), ..Loaded::default() };
        let mut found = Vec::new();
        for i in 0..index.n as usize {
            let d = unsafe { &**index.modules.add(i) };
            let name = unsafe { decode_name_temp(d.name) };
            let im = image(name);
            let module = crate::name::name_string(name);
            dec(name);
            match im {
                Some(im) if im.hash == unsafe { *d.image_hash } => found.push((d, im)),
                _ => loaded.stale.push(module),
            }
        }
        for (d, im) in found {
            self.check_prims(d)?;
            let mi = module_index(d);
            for k in 0..d.nfuns as usize {
                let fd = unsafe { &*d.funs.add(k) };
                let decl = im.begin + fd.decl as usize;
                let (direct, adapter) = unsafe { (rel(&fd.direct) as *const (), rel(&fd.adapter)) };
                let n = NativeFn { direct, adapter: unsafe { std::mem::transmute::<*const u8, Adapter>(adapter) } };
                match self.native.as_mut().unwrap().by_decl.remove(&decl) {
                    // A declaration replaced since (`Rt::replace_decl`) runs other code.
                    Some(f) if self.fns[f as usize].head.as_ref().is_some_and(|h| h.source() as usize == decl) => {
                        self.set_native(f, n, fd.nparams > 0);
                        loaded.functions += 1;
                    }
                    _ => { self.native.as_mut().unwrap().pending.insert(decl, (n, fd.nparams > 0)); }
                }
            }
            let st = self.native.as_mut().unwrap();
            if !st.by_index.contains_key(&mi) {
                st.by_index.insert(mi, st.modules.len());
                st.modules.push(Module { desc: d, begin: im.begin, table: None });
            }
            loaded.modules += 1;
        }
        let by_decl = &mut self.native.as_mut().unwrap().by_decl;
        if by_decl.len() < by_decl.capacity() / 4 {
            by_decl.shrink_to_fit();
        }
        // Slots resolved before point at stubs, which reach the new native code too; linking them skips the stub.
        if loaded.functions > 0 {
            self.link_native();
        }
        Ok(loaded)
    }

    /// Install the native code of `f`, whose declaration `d` was just added, if a library has some for it.
    pub(crate) fn native_for_added(&mut self, f: u32, d: O) {
        let Some(st) = self.native.as_mut() else { return };
        let fun = &self.fns[f as usize];
        if !matches!(fun.kind, Kind::Ir) || fun.host {
            return;
        }
        let Some((n, params)) = st.pending.remove(&(d as usize)) else {
            st.by_decl.insert(d as usize, f);
            return;
        };
        st.late += 1;
        // Slots resolved to `f` before keep calling it through their stubs, which reach its native code too.
        self.set_native(f, n, params);
    }

    /// The functions with an IR declaration that the runtime does not run from it (primitives, host replacements,
    /// expansions of replaced functions), by name, sorted: native code calls them through its module's table.
    pub fn not_from_ir(&self) -> Vec<String> {
        let mut v: Vec<String> = self.fns.iter().filter(|f| f.head.is_some() && (f.host || !matches!(f.kind, Kind::Ir)))
            .map(|f| crate::name::name_string(f.name)).collect();
        v.sort_unstable();
        v
    }

    /// Whether the runtime runs the function named `name` from its IR declaration (see [`Rt::not_from_ir`]).
    pub fn runs_from_ir(&mut self, name: O) -> bool {
        match self.find(name) {
            Some(f) => {
                let f = &self.fns[f as usize];
                !f.host && matches!(f.kind, Kind::Ir)
            }
            // Not registered yet: as it would be once its declaration is added.
            None => {
                let (kind, host) = self.registered_kind(name);
                !host && !matches!(kind, Kind::Prim(..))
            }
        }
    }

    /// The functions that ran from their IR in this run (the interpreter prepared their code), by name, with the address
    /// of their declaration and whether they have native code now (installed after they ran).
    pub fn ran_from_ir(&self) -> Vec<(String, usize, bool)> {
        self.fns.iter().filter(|f| f.code.is_some() && matches!(f.kind, Kind::Ir) && !f.host)
            .map(|f| (crate::name::name_string(f.name), f.head.as_ref().map_or(0, |h| h.source() as usize), f.native.is_some())).collect()
    }

    /// The functions installed when their declaration was added, after their library loaded.
    pub fn native_installed_late(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.late)
    }

    /// The function of a slot, resolving it on its first use from its callee's encoded `name`: the callee is registered
    /// if new, and the slot points at the callee's native code if it has any.
    pub(crate) unsafe fn resolve_slot(&mut self, slot: *mut u64, name: *const u8) -> u32 {
        unsafe {
            let w = *slot.add(1);
            if w != 0 {
                return ((w & !PRIM_BIT) - 1) as u32;
            }
            let f = self.slot_fun(name);
            *slot.add(1) = f as u64 + 1;
            if let Some(n) = self.fns[f as usize].native {
                *slot = n.direct as u64;
            }
            f
        }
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
            let n = unsafe { decode_name_temp(rel(&p.name)) };
            let f = self.find(n);
            let name = crate::name::name_string(n);
            dec(n);
            let Some(f) = f else { continue };
            let rule = unsafe { std::ffi::CStr::from_ptr(rel(&p.rule) as *const std::ffi::c_char) }.to_bytes();
            // A host form: the function must be one the interpreter runs the same form for.
            if let Some(form) = rule.strip_prefix(b"H:") {
                if self.builtin(f).map(|b| format!("{b:?}")).as_deref().map(str::as_bytes) != Some(form) {
                    return Err(format!("native code runs {name} as {}, which this runtime does not", String::from_utf8_lossy(form)));
                }
                continue;
            }
            // How the primitive takes its arguments: its typed signature, or, for one not typed yet, its declaration's.
            use crate::typed::Pass;
            let passes: Vec<Pass> = match self.signature(f) {
                Some(sig) => sig.params.to_vec(),
                None => {
                    let Some(h) = &self.fns[f as usize].head else { continue };
                    h.params.iter().map(|p| match (p.ty.is_obj(), p.borrow) {
                        (true, true) => Pass::Borrowed,
                        (true, false) => Pass::Owned,
                        (false, _) => Pass::Scalar,
                    }).collect()
                }
            };
            let ok = if rule == b"B" {
                passes.iter().all(|p| *p != Pass::Owned)
            } else {
                rule.len() <= passes.len() && rule.iter().zip(&passes).all(|(r, p)| match r {
                    b'b' => *p != Pass::Owned,
                    b'o' => *p == Pass::Owned,
                    _ => true,
                })
            };
            if !ok {
                return Err(format!("native code runs {name} inline, which here does not take its arguments as {}", String::from_utf8_lossy(rule)));
            }
        }
        Ok(())
    }

    /// The functions of a profiling build's library that ran, by name.
    pub fn native_ran(&self) -> Vec<String> {
        let Some(st) = self.native.as_ref() else { return Vec::new() };
        let mut out = Vec::new();
        for m in &st.modules {
            let d = unsafe { &*m.desc };
            if d.hits.is_null() { continue; }
            for k in 0..d.nfuns as usize {
                if unsafe { *d.hits.add(k) } != 0 {
                    let decl = (m.begin + unsafe { (*d.funs.add(k)).decl } as usize) as O;
                    out.push(crate::name::name_string(unsafe { ctor_get(decl, 0) }));
                }
            }
        }
        out
    }

    /// Point every resolved slot at its callee's native code, or at the slot's stub.
    pub(crate) fn link_native(&mut self) {
        let Some(st) = self.native.as_mut() else { return };
        for m in &mut st.modules {
            let d = unsafe { &*m.desc };
            let Some(table) = &mut m.table else { continue };
            for k in 0..d.nslots as usize {
                let w = table[SLOT_WORDS * k + 1] & !PRIM_BIT;
                if w == 0 { continue; }
                let stub = unsafe { rel(d.slot_stubs.add(k)) };
                table[SLOT_WORDS * k] = self.fns[w as usize - 1].native.map_or(stub as u64, |n| n.direct as u64);
            }
        }
    }
}
