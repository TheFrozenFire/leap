//! Typed access to Lean values. A handle's type parameter ([`Obj<T>`], [`Ref<'a, T>`]) names the value's Lean type;
//! this module gives Lean core's built-in containers their accessors, and [`crate::views`] (generated from stock's
//! constructor layouts) every other type the host reads. Accessors read a field by its name at the offset the type's
//! layout gives it, borrowed for as long as the value, so reading takes no reference counts; under the `rc-check`
//! feature every read also checks that the value is live and built by the constructor it is read as.
//!
//! A hosted type's values may be host handles (external objects whose fields the host materializes on demand, `Host`'s
//! `ext_*` hooks): its accessors take the runtime and may fail.
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use std::marker::PhantomData;

/// `Array T`.
pub struct Array<T>(PhantomData<fn() -> T>);
/// `List T`.
pub struct List<T>(PhantomData<fn() -> T>);
/// `Option T`.
pub struct Opt<T>(PhantomData<fn() -> T>);
/// `Prod A B`.
pub struct Prod<A, B>(PhantomData<fn() -> (A, B)>);
/// `Nat`: a boxed scalar when small, else a big number.
pub enum Nat {}
/// `String`.
pub enum Str {}

/// `ST.Ref σ T` (`IO.Ref T`): a cell.
pub struct StRef<T>(PhantomData<fn() -> T>);
/// The result of an `IO` (`EIO`, `BaseIO`, `ST`) action of value `T`: `ok` (tag 0) or `error` (tag 1).
pub struct IoResult<T>(PhantomData<fn() -> T>);

/// A scalar field's Rust type, read from the word a host's scalar projection gives.
pub trait Scalar: Copy {
    fn from_word(w: u64) -> Self;
}

macro_rules! scalar {
    ($($t:ty),*) => {$(impl Scalar for $t { #[inline(always)] fn from_word(w: u64) -> Self { w as $t } })*};
}
scalar!(u8, u16, u32, u64, usize);

impl Scalar for bool {
    #[inline(always)]
    fn from_word(w: u64) -> Self { w as u8 != 0 }
}
impl Scalar for f64 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f64::from_bits(w) }
}
impl Scalar for f32 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f32::from_bits(w as u32) }
}

/// The checks of the `rc-check` feature on a read of a constructor with tag `cidx` and `size` object fields.
#[inline(always)]
fn checked(o: O, cidx: u8, size: usize) {
    #[cfg(feature = "rc-check")]
    {
        check_live(o, "view");
        assert!(!is_scalar(o) && unsafe { tag(o) } == cidx && unsafe { ctor_num_objs(o) } == size,
            "a view of constructor {cidx} with {size} object fields reads {}", if is_scalar(o) { "a scalar".to_string() } else { format!("tag {}", unsafe { tag(o) }) });
    }
    let _ = (o, cidx, size);
}

impl<'a, T> Ref<'a, T> {
    /// Object field `i` of a value built by constructor `cidx` of `size` object fields.
    #[inline(always)]
    pub(crate) unsafe fn obj_field<F>(self, cidx: u8, size: usize, i: usize) -> Ref<'a, F> {
        checked(self.raw(), cidx, size);
        unsafe { Ref::from_raw(ctor_get(self.raw(), i)).cast() }
    }
    /// Word `i` (counting the object fields) of a value built by constructor `cidx`: a `USize` field.
    #[inline(always)]
    pub(crate) unsafe fn usize_field(self, cidx: u8, size: usize, i: usize) -> usize {
        checked(self.raw(), cidx, size);
        unsafe { *(ctor_objs(self.raw()).add(i) as *const usize) }
    }
    /// The scalar at byte `off` past the first `n` words of a value built by constructor `cidx`.
    #[inline(always)]
    pub(crate) unsafe fn scalar_at<S: Copy>(self, cidx: u8, size: usize, n: usize, off: usize) -> S {
        checked(self.raw(), cidx, size);
        unsafe { (ctor_scalar(self.raw(), n, off) as *const S).read_unaligned() }
    }
    /// The constructor index of a value of a hosted type (the interpreter's `case`).
    #[inline(always)]
    pub(crate) fn hosted_tag<H: Host>(self, rt: &mut Rt<H>) -> R<usize> {
        if self.is_external() { H::ext_tag(rt, self.raw()) } else { Ok(self.obj_tag()) }
    }
    /// [`Ref::obj_field`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) unsafe fn hosted_field<F, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, i: usize) -> R<Ref<'a, F>> {
        if self.is_external() {
            return H::ext_proj(rt, self.raw(), i).map(|f| unsafe { Ref::from_raw(f).cast() });
        }
        Ok(unsafe { self.obj_field(cidx, size, i) })
    }
    /// [`Ref::scalar_at`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) unsafe fn hosted_scalar<S: Scalar, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, n: usize, off: usize) -> R<S> {
        if self.is_external() {
            return H::ext_sproj(rt, self.raw(), n, off).map(S::from_word);
        }
        Ok(unsafe { self.scalar_at(cidx, size, n, off) })
    }
}

impl<'a, T> Ref<'a, Array<T>> {
    #[inline(always)]
    pub fn len(self) -> usize {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == ARRAY, "an array view of another value");
        unsafe { array_size(self.raw()) }
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    /// Element `i`, when the array has it.
    #[inline(always)]
    pub fn get(self, i: usize) -> Option<Ref<'a, T>> {
        (i < self.len()).then(|| unsafe { Ref::from_raw(*array_data(self.raw()).add(i)).cast() })
    }
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Ref<'a, T>> + ExactSizeIterator {
        (0..self.len()).map(move |i| unsafe { Ref::from_raw(*array_data(self.raw()).add(i)).cast() })
    }
}

impl<'a, T> Ref<'a, List<T>> {
    /// The head and tail of a `cons`, or `None` for `nil`.
    #[inline(always)]
    pub fn uncons(self) -> Option<(Ref<'a, T>, Ref<'a, List<T>>)> {
        if self.is_scalar() { return None; }
        unsafe { Some((self.obj_field(1, 2, 0), self.obj_field(1, 2, 1))) }
    }
    pub fn iter(self) -> impl Iterator<Item = Ref<'a, T>> {
        let mut l = self;
        std::iter::from_fn(move || {
            let (h, t) = l.uncons()?;
            l = t;
            Some(h)
        })
    }
}

impl<'a, T> Ref<'a, Opt<T>> {
    #[inline(always)]
    pub fn get(self) -> Option<Ref<'a, T>> {
        if self.is_scalar() { None } else { Some(unsafe { self.obj_field(1, 1, 0) }) }
    }
}

impl<'a, A, B> Ref<'a, Prod<A, B>> {
    #[inline(always)]
    pub fn fst(self) -> Ref<'a, A> {
        unsafe { self.obj_field(0, 2, 0) }
    }
    #[inline(always)]
    pub fn snd(self) -> Ref<'a, B> {
        unsafe { self.obj_field(0, 2, 1) }
    }
}

impl<'a> Ref<'a, Nat> {
    /// The number when it is small (a boxed scalar).
    #[inline(always)]
    pub fn small(self) -> Option<usize> {
        self.is_scalar().then(|| self.unbox())
    }
}

impl<'a> Ref<'a, Str> {
    #[inline(always)]
    pub fn as_str(self) -> &'a str {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == STRING, "a string view of another value");
        unsafe { str_ref(self.raw()) }
    }
}

impl<'a, T> Ref<'a, StRef<T>> {
    /// The value the cell holds, borrowed while the runtime is: nothing replaces it while no Lean code runs.
    #[inline(always)]
    pub fn get<'r, H: Host>(self, _rt: &'r Rt<H>) -> Ref<'r, T> where 'a: 'r {
        #[cfg(feature = "rc-check")]
        assert!(!is_scalar(self.raw()) && unsafe { tag(self.raw()) } == REF, "a cell view of another value");
        unsafe { Ref::from_raw(*cell_val(self.raw())).cast() }
    }
}

impl<'a, T> Ref<'a, IoResult<T>> {
    /// The value of an `ok` result.
    #[inline(always)]
    pub fn ok(self) -> Option<Ref<'a, T>> {
        if self.tag() == 0 { Some(unsafe { self.obj_field(0, 1, 0) }) } else { None }
    }
}

impl<T> Obj<IoResult<T>> {
    /// `ok v`.
    pub fn ok(v: Obj<T>) -> Self {
        unsafe { Obj::ctor(0, [v.erase()], 0).cast() }
    }
    /// An `error` result, as a result of an action of any value.
    #[inline(always)]
    pub fn rethrow<U>(self) -> Obj<IoResult<U>> {
        assert!(self.borrow().tag() == 1, "rethrowing an ok result");
        unsafe { self.cast() }
    }
}

impl<T> Obj<Opt<T>> {
    pub fn none() -> Self {
        unsafe { Obj::scalar(0).cast() }
    }
    pub fn some(v: Obj<T>) -> Self {
        unsafe { Obj::ctor(1, [v.erase()], 0).cast() }
    }
}

impl<A, B> Obj<Prod<A, B>> {
    pub fn pair(a: Obj<A>, b: Obj<B>) -> Self {
        unsafe { Obj::ctor(0, [a.erase(), b.erase()], 0).cast() }
    }
}

impl<T> Obj<Array<T>> {
    pub fn of(items: impl ExactSizeIterator<Item = Obj<T>>) -> Self {
        unsafe { Obj::array(items.map(Obj::erase)).cast() }
    }
}

impl<T> Obj<List<T>> {
    pub fn of(items: impl DoubleEndedIterator<Item = Obj<T>>) -> Self {
        unsafe { Obj::list(items.map(Obj::erase)).cast() }
    }
}

impl Obj<Nat> {
    pub fn small(n: usize) -> Self {
        assert!(n <= usize::MAX >> 1, "a small natural number");
        unsafe { Obj::scalar(n).cast() }
    }
}

impl Obj<Str> {
    pub fn of(s: &str) -> Self {
        unsafe { Obj::string(s).cast() }
    }
}

/// A constructor every compiled use must build as the host reads it: its name, index, object fields, `USize` fields
/// and scalar bytes (the IR's `CtorInfo`).
pub struct Layout {
    pub name: &'static str,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// Lean core's constructors this module reads.
pub const CORE: &[Layout] = &[
    Layout { name: "List.cons", cidx: 1, size: 2, usize: 0, ssize: 0 },
    Layout { name: "Option.some", cidx: 1, size: 1, usize: 0, ssize: 0 },
    Layout { name: "Prod.mk", cidx: 0, size: 2, usize: 0, ssize: 0 },
];

/// The layouts the host reads, by the hash of the constructor's name.
fn layouts() -> &'static rustc_hash::FxHashMap<u64, &'static Layout> {
    static TABLE: std::sync::OnceLock<rustc_hash::FxHashMap<u64, &'static Layout>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| CORE.iter().chain(crate::views::LAYOUTS).map(|l| {
        let name = unsafe { Obj::from_raw(crate::images::mk_name(l.name)) };
        (crate::name::name_hash(name.borrow()), l)
    }).collect())
}

/// Refuse code that builds a constructor the host reads at a layout other than the one the host reads it at: an IR
/// image compiled from other sources than the host's views.
pub fn check_layout(info: &crate::ir::CtorInfo) {
    let Some(l) = layouts().get(&crate::name::name_hash(unsafe { Ref::from_raw(info.name) })) else { return };
    let name = crate::name::name_string(info.name);
    if name != l.name { return; }
    assert!((info.cidx, info.size, info.usize, info.ssize) == (l.cidx, l.size, l.usize, l.ssize),
        "the IR builds {name} as constructor {} with {} object fields, {} USize fields and {} scalar bytes; the host reads it as constructor {} with {}, {} and {}",
        info.cidx, info.size, info.usize, info.ssize, l.cidx, l.size, l.usize, l.ssize);
}
