//! `Nat`, `Int`, fixed-width integers, `Float` and `Bool`: `lean.h`'s inline functions and the big-number
//! parts of `runtime/object.cpp`.
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// A `Nat` or `Int` object's value.
pub fn big(o: O) -> BigInt {
    if is_scalar(o) { BigInt::from(unbx(o) as u64) } else { unsafe { mpz_value(o) } }
}
pub fn int_big(o: O) -> BigInt {
    if is_scalar(o) { BigInt::from(unbx(o) as u32 as i32) } else { unsafe { mpz_value(o) } }
}
pub fn mk_nat(v: BigInt) -> O {
    match v.to_u64() {
        Some(x) if x <= MAX_SMALL_NAT => bx(x as usize),
        _ => alloc_mpz(v),
    }
}
pub fn mk_nat_u64(x: u64) -> O {
    if x <= MAX_SMALL_NAT { bx(x as usize) } else { alloc_mpz(BigInt::from(x)) }
}
pub fn mk_int(v: BigInt) -> O {
    match v.to_i32() {
        Some(x) => bx(x as u32 as usize),
        None => alloc_mpz(v),
    }
}
pub fn mk_int_i64(x: i64) -> O {
    if x >= i32::MIN as i64 && x <= i32::MAX as i64 { bx(x as i32 as u32 as usize) } else { alloc_mpz(BigInt::from(x)) }
}
/// The low 64 bits of a `Nat` (`lean_uint64_of_nat`).
pub fn nat_u64(o: O) -> u64 {
    if is_scalar(o) {
        unbx(o) as u64
    } else {
        let v = big(o);
        v.to_u64_digits().1.first().copied().unwrap_or(0)
    }
}
fn small(o: O) -> Option<u64> {
    if is_scalar(o) { Some(unbx(o) as u64) } else { None }
}
fn small_int(o: O) -> Option<i64> {
    if is_scalar(o) { Some(unbx(o) as u32 as i32 as i64) } else { None }
}

fn b(x: bool) -> R<u64> {
    Ok(x as u64)
}
fn o(x: O) -> R<u64> {
    Ok(x as u64)
}

macro_rules! nat2 {
    ($name:ident, $fast:expr, $slow:expr) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let (x, y) = (a[0] as O, a[1] as O);
            if let (Some(x), Some(y)) = (small(x), small(y)) {
                let f: fn(u64, u64) -> Option<u64> = $fast;
                if let Some(r) = f(x, y) {
                    return o(mk_nat_u64(r));
                }
            }
            let g: fn(BigInt, BigInt) -> BigInt = $slow;
            o(mk_nat(g(big(x), big(y))))
        }
    };
}
nat2!(nat_add, |x, y| x.checked_add(y), |x, y| x + y);
nat2!(nat_sub, |x, y| Some(x.saturating_sub(y)), |x, y| if x > y { x - y } else { BigInt::zero() });
nat2!(nat_mul, |x, y| x.checked_mul(y), |x, y| x * y);
nat2!(nat_div, |x, y| Some(if y == 0 { 0 } else { x / y }), |x, y| if y.is_zero() { y } else { x / y });
nat2!(nat_mod, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| if y.is_zero() { x } else { x % y });
nat2!(nat_gcd, |x, y| Some(x.gcd(&y)), |x, y| x.gcd(&y));
nat2!(nat_land, |x, y| Some(x & y), |x, y| x & y);
nat2!(nat_lor, |x, y| Some(x | y), |x, y| x | y);
nat2!(nat_xor, |x, y| Some(x ^ y), |x, y| x ^ y);
nat2!(nat_shiftr, |x, y| Some(if y >= 64 { 0 } else { x >> y }), |x, y| x >> y.to_usize().unwrap_or(usize::MAX));
nat2!(nat_shiftl, |x, y| if y < 64 && (x << y) >> y == x { Some(x << y) } else { None }, |x, y| x << y.to_usize().expect("shift too large"));
nat2!(nat_pow, |x, y| if y <= u32::MAX as u64 { x.checked_pow(y as u32) } else { None }, |x, y| num_traits::pow(x, y.to_usize().expect("exponent too large")));

pub(crate) fn nat_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    if is_scalar(x) || is_scalar(y) { b(x == y) } else { b(big(x) == big(y)) }
}
pub(crate) fn nat_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    match (small(x), small(y)) {
        (Some(x), Some(y)) => b(x < y),
        _ => b(big(x) < big(y)),
    }
}
pub(crate) fn nat_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    match (small(x), small(y)) {
        (Some(x), Some(y)) => b(x <= y),
        _ => b(big(x) <= big(y)),
    }
}
pub(crate) fn nat_pred<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    match small(x) {
        Some(x) => o(bx(x.saturating_sub(1) as usize)),
        None => o(mk_nat(big(x) - 1)),
    }
}
pub(crate) fn nat_log2<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = big(a[0] as O);
    o(bx(if v.is_zero() { 0 } else { v.bits() as usize - 1 }))
}

macro_rules! int2 {
    ($name:ident, $fast:expr, $slow:expr) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let (x, y) = (a[0] as O, a[1] as O);
            if let (Some(x), Some(y)) = (small_int(x), small_int(y)) {
                let f: fn(i64, i64) -> Option<i64> = $fast;
                if let Some(r) = f(x, y) {
                    return o(mk_int_i64(r));
                }
            }
            let g: fn(BigInt, BigInt) -> BigInt = $slow;
            o(mk_int(g(int_big(x), int_big(y))))
        }
    };
}
fn ediv(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() {
        return y;
    }
    let (q, r) = (&x / &y, &x % &y);
    if r.is_negative() { if y.is_positive() { q - 1 } else { q + 1 } } else { q }
}
fn emod(x: BigInt, y: BigInt) -> BigInt {
    if y.is_zero() {
        return x;
    }
    let r = &x % &y;
    if r.is_negative() { r + y.abs() } else { r }
}
int2!(int_add, |x, y| Some(x + y), |x, y| x + y);
int2!(int_sub, |x, y| Some(x - y), |x, y| x - y);
int2!(int_mul, |x, y| Some(x * y), |x, y| x * y);
int2!(int_tdiv, |x, y| Some(if y == 0 { 0 } else { x / y }), |x, y| if y.is_zero() { y } else { x / y });
int2!(int_tmod, |x, y| Some(if y == 0 { x } else { x % y }), |x, y| if y.is_zero() { x } else { x % y });
int2!(int_ediv, |x, y| Some(if y == 0 { 0 } else { x.div_euclid(y) }), ediv);
int2!(int_emod, |x, y| Some(if y == 0 { x } else { x.rem_euclid(y) }), emod);

pub(crate) fn int_neg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_int(-int_big(a[0] as O)))
}
pub(crate) fn int_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(int_big(a[0] as O) == int_big(a[1] as O))
}
pub(crate) fn int_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    match (small_int(a[0] as O), small_int(a[1] as O)) {
        (Some(x), Some(y)) => b(x < y),
        _ => b(int_big(a[0] as O) < int_big(a[1] as O)),
    }
}
pub(crate) fn int_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    match (small_int(a[0] as O), small_int(a[1] as O)) {
        (Some(x), Some(y)) => b(x <= y),
        _ => b(int_big(a[0] as O) <= int_big(a[1] as O)),
    }
}
/// `Int.ofNat` consumes its argument.
pub(crate) fn nat_to_int<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    if is_scalar(x) {
        return o(mk_int_i64(unbx(x) as i64));
    }
    let v = big(x);
    dec(x);
    o(mk_int(v))
}
/// `Int.negSucc` consumes its argument.
pub(crate) fn int_neg_succ<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    let v = big(x);
    dec(x);
    o(mk_int(-(v + BigInt::one())))
}
pub(crate) fn nat_abs<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_nat(int_big(a[0] as O).abs()))
}
pub(crate) fn int_dec_nonneg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(!int_big(a[0] as O).is_negative())
}

/// Fixed-width integers: the IR keeps an `N`-bit value zero-extended in its slot, signed or not.
macro_rules! fixed {
    ($m:ident, $T:literal, $u:ty, $i:ty, $bits:expr, $signed:expr) => {
        // Each width has the operations Lean declares `@[extern]` for it (`externs.rs`), a subset of these.
        #[allow(dead_code)]
        pub(crate) mod $m {
            use super::*;
            const BITS: u32 = $bits;
            fn mask(x: u64) -> u64 {
                if BITS == 64 { x } else { x & ((1u64 << BITS) - 1) }
            }
            fn s(x: u64) -> i64 {
                (x as $u as $i) as i64
            }
            fn w(x: u64) -> R<u64> {
                Ok(mask(x))
            }
            pub fn add<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0].wrapping_add(a[1])) }
            pub fn sub<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0].wrapping_sub(a[1])) }
            pub fn mul<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0].wrapping_mul(a[1])) }
            pub fn div<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                if $signed {
                    let (x, y) = (a[0] as $u as $i, a[1] as $u as $i);
                    w(if y == 0 { 0 } else { x.wrapping_div(y) as $u as u64 })
                } else {
                    w(if a[1] == 0 { 0 } else { a[0] / a[1] })
                }
            }
            pub fn modu<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                if $signed {
                    let (x, y) = (a[0] as $u as $i, a[1] as $u as $i);
                    w(if y == 0 { x as $u as u64 } else { x.wrapping_rem(y) as $u as u64 })
                } else {
                    w(if a[1] == 0 { a[0] } else { a[0] % a[1] })
                }
            }
            pub fn land<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0] & a[1]) }
            pub fn lor<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0] | a[1]) }
            pub fn xor<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0] ^ a[1]) }
            pub fn shl<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                let k = if $signed { (s(a[1]).rem_euclid(BITS as i64)) as u32 } else { (a[1] % BITS as u64) as u32 };
                w(a[0] << k)
            }
            pub fn shr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                if $signed {
                    let k = (s(a[1]).rem_euclid(BITS as i64)) as u32;
                    w(((a[0] as $u as $i) >> k) as $u as u64)
                } else {
                    w(a[0] >> (a[1] % BITS as u64))
                }
            }
            pub fn complement<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(!a[0]) }
            pub fn neg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(a[0].wrapping_neg()) }
            pub fn abs<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w((a[0] as $u as $i).wrapping_abs() as $u as u64) }
            pub fn dec_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(a[0] == a[1]) }
            pub fn dec_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { if $signed { b(s(a[0]) < s(a[1])) } else { b(a[0] < a[1]) } }
            pub fn dec_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { if $signed { b(s(a[0]) <= s(a[1])) } else { b(a[0] <= a[1]) } }
            pub fn of_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { w(nat_u64(a[0] as O)) }
            /// `ofNat` of signed types saturates? No: Lean's `IntN.ofNat` wraps like `ofInt`.
            pub fn of_int<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                let v = int_big(a[0] as O);
                let m: BigInt = BigInt::one() << 64;
                let r: BigInt = ((v % &m) + &m) % &m;
                w(r.to_u64().unwrap())
            }
            /// `ofBitVec`/`ofNatMk` consume their argument.
            pub fn of_nat_own<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                let r = nat_u64(a[0] as O);
                dec(a[0] as O);
                w(r)
            }
            pub fn to_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                if $signed { o(mk_nat_u64(s(a[0]).max(0) as u64)) } else { o(mk_nat_u64(a[0])) }
            }
            pub fn to_int<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
                if $signed { o(mk_int_i64(s(a[0]))) } else { o(mk_int(BigInt::from(a[0]))) }
            }
            pub fn to_u8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok(a[0] & 0xff) }
            pub fn to_u16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok(a[0] & 0xffff) }
            pub fn to_u32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok(a[0] & 0xffff_ffff) }
            pub fn to_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { if $signed { Ok(s(a[0]) as u64) } else { Ok(a[0]) } }
            pub fn to_i8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok((if $signed { s(a[0]) as u64 } else { a[0] }) & 0xff) }
            pub fn to_i16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok((if $signed { s(a[0]) as u64 } else { a[0] }) & 0xffff) }
            pub fn to_i32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok((if $signed { s(a[0]) as u64 } else { a[0] }) & 0xffff_ffff) }
            pub fn to_float<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok((if $signed { s(a[0]) as f64 } else { a[0] as f64 }).to_bits()) }
            pub fn to_float32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok((if $signed { s(a[0]) as f32 } else { a[0] as f32 }).to_bits() as u64) }
            pub fn log2<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok(if a[0] == 0 { 0 } else { 63 - a[0].leading_zeros() as u64 }) }
            pub fn repr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { o(mk_string(&(if $signed { s(a[0]).to_string() } else { a[0].to_string() }))) }

        }
    };
}
fixed!(u8_, "UInt8", u8, i8, 8, false);
fixed!(u16_, "UInt16", u16, i16, 16, false);
fixed!(u32_, "UInt32", u32, i32, 32, false);
fixed!(u64_, "UInt64", u64, i64, 64, false);
fixed!(usize_, "USize", u64, i64, 64, false);
fixed!(i8_, "Int8", u8, i8, 8, true);
fixed!(i16_, "Int16", u16, i16, 16, true);
fixed!(i32_, "Int32", u32, i32, 32, true);
fixed!(i64_, "Int64", u64, i64, 64, true);
fixed!(isize_, "ISize", u64, i64, 64, true);

fn f(x: u64) -> f64 {
    f64::from_bits(x)
}
fn fr(x: f64) -> R<u64> {
    Ok(x.to_bits())
}
macro_rules! float1 {
    ($name:ident, $e:expr) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let g: fn(f64) -> f64 = $e;
            fr(g(f(a[0])))
        }
    };
}
macro_rules! float2 {
    ($name:ident, $e:expr) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let g: fn(f64, f64) -> f64 = $e;
            fr(g(f(a[0]), f(a[1])))
        }
    };
}
float2!(fadd, |x, y| x + y);
float2!(fsub, |x, y| x - y);
float2!(fmul, |x, y| x * y);
float2!(fdiv, |x, y| x / y);
float2!(fpow, f64::powf);
float1!(fneg, |x| -x);
float1!(fsqrt, f64::sqrt);
float1!(ffloor, f64::floor);
float1!(fceil, f64::ceil);
float1!(fround, f64::round);
float1!(fabs, f64::abs);
float1!(fexp, f64::exp);
float1!(flog, f64::ln);
float1!(flog2, f64::log2);
float1!(flog10, f64::log10);
pub(crate) fn fbeq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) == f(a[1]))
}
pub(crate) fn flt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) < f(a[1]))
}
pub(crate) fn fle<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) <= f(a[1]))
}
/// `Float.ofScientific m s e` = `m * 10^(-e)` if `s` else `m * 10^e` (`lean_float_of_scientific`).
pub(crate) fn fto_string<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    // `std::to_string` of a double prints six decimals.
    let s = if x.is_nan() { "NaN".to_string() } else if x.is_infinite() { if x > 0.0 { "inf".into() } else { "-inf".into() } } else { format!("{x:.6}") };
    o(mk_string(&s))
}
pub(crate) fn fto_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= u64::MAX as f64 { u64::MAX } else { x as u64 })
}
pub(crate) fn fto_u8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= 255.0 { 255 } else { x as u64 })
}
pub(crate) fn fof_bits<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0])
}
pub(crate) fn bool_to_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0] & 1)
}
pub(crate) fn char_of_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = nat_u64(a[0] as O);
    Ok(if v < 0xd800 || (0xdfff < v && v < 0x110000) { v } else { 0 })
}
pub(crate) fn mix_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(crate::name::mix_hash(a[0], a[1]))
}


// Floating point as Lean's runtime computes it (`lean.h`, the C library's functions the `@[extern]`s name).
// `Float32` values are their bits in the low 32 bits of a scalar.

unsafe extern "C" {
    fn sin(x: f64) -> f64;
    fn cos(x: f64) -> f64;
    fn tan(x: f64) -> f64;
    fn asin(x: f64) -> f64;
    fn acos(x: f64) -> f64;
    fn atan(x: f64) -> f64;
    fn atan2(y: f64, x: f64) -> f64;
    fn sinh(x: f64) -> f64;
    fn cosh(x: f64) -> f64;
    fn tanh(x: f64) -> f64;
    fn asinh(x: f64) -> f64;
    fn acosh(x: f64) -> f64;
    fn atanh(x: f64) -> f64;
    fn exp2(x: f64) -> f64;
    fn cbrt(x: f64) -> f64;
    fn fma(x: f64, y: f64, z: f64) -> f64;
    fn frexp(x: f64, e: *mut i32) -> f64;
    fn scalbn(x: f64, n: i32) -> f64;
    fn sinf(x: f32) -> f32;
    fn cosf(x: f32) -> f32;
    fn tanf(x: f32) -> f32;
    fn asinf(x: f32) -> f32;
    fn acosf(x: f32) -> f32;
    fn atanf(x: f32) -> f32;
    fn atan2f(y: f32, x: f32) -> f32;
    fn sinhf(x: f32) -> f32;
    fn coshf(x: f32) -> f32;
    fn tanhf(x: f32) -> f32;
    fn asinhf(x: f32) -> f32;
    fn acoshf(x: f32) -> f32;
    fn atanhf(x: f32) -> f32;
    fn expf(x: f32) -> f32;
    fn exp2f(x: f32) -> f32;
    fn logf(x: f32) -> f32;
    fn log2f(x: f32) -> f32;
    fn log10f(x: f32) -> f32;
    fn powf(x: f32, y: f32) -> f32;
    fn sqrtf(x: f32) -> f32;
    fn cbrtf(x: f32) -> f32;
    fn fmaf(x: f32, y: f32, z: f32) -> f32;
    fn ceilf(x: f32) -> f32;
    fn floorf(x: f32) -> f32;
    fn roundf(x: f32) -> f32;
    fn fabsf(x: f32) -> f32;
    fn frexpf(x: f32, e: *mut i32) -> f32;
    fn scalbnf(x: f32, n: i32) -> f32;
}

fn g(x: u64) -> f32 {
    f32::from_bits(x as u32)
}
fn gr(x: f32) -> R<u64> {
    Ok(x.to_bits() as u64)
}
macro_rules! libm1 {
    ($name:ident, $c:ident) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            fr(unsafe { $c(f(a[0])) })
        }
    };
}
macro_rules! libm1f {
    ($name:ident, $c:ident) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            gr(unsafe { $c(g(a[0])) })
        }
    };
}
macro_rules! float32_2 {
    ($name:ident, $e:expr) => {
        pub(crate) fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let h: fn(f32, f32) -> f32 = $e;
            gr(h(g(a[0]), g(a[1])))
        }
    };
}
libm1!(fsin, sin);
libm1!(fcos, cos);
libm1!(ftan, tan);
libm1!(fasin, asin);
libm1!(facos, acos);
libm1!(fatan, atan);
libm1!(fsinh, sinh);
libm1!(fcosh, cosh);
libm1!(ftanh, tanh);
libm1!(fasinh, asinh);
libm1!(facosh, acosh);
libm1!(fatanh, atanh);
libm1!(fexp2, exp2);
libm1!(fcbrt, cbrt);
pub(crate) fn fatan2<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    fr(unsafe { atan2(f(a[0]), f(a[1])) })
}
pub(crate) fn ffma<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    fr(unsafe { fma(f(a[0]), f(a[1]), f(a[2])) })
}
pub(crate) fn fisnan<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]).is_nan())
}
pub(crate) fn fisfinite<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]).is_finite())
}
pub(crate) fn fisinf<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]).is_infinite())
}
/// `lean_float_frexp`: the mantissa and, for a finite value, the exponent (`0` otherwise).
pub(crate) fn ffrexp<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    let mut e = 0i32;
    let m = unsafe { frexp(x, &mut e) };
    o(pair(crate::interp::box_scalar(&crate::ir::Ty::Float, m.to_bits()), if x.is_finite() { mk_int_i64(e as i64) } else { bx(0) }))
}
/// `lean_float_scaleb`: `scalbn (x) (i)` for a small `i`; for a big one, `0` when `x` is zero or `i` negative, else
/// `x * ∞`.
pub(crate) fn fscaleb<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    fr(match small_int(a[1] as O) {
        Some(i) => unsafe { scalbn(x, i as i32) },
        None if x == 0.0 || int_big(a[1] as O).is_negative() => 0.0,
        None => x * f64::INFINITY,
    })
}
fn pair(a: O, b2: O) -> O {
    unsafe {
        let p = alloc_ctor(0, 2, 0);
        ctor_set(p, 0, a);
        ctor_set(p, 1, b2);
        p
    }
}
/// `lean_float_to_int<N>` and `lean_float32_to_int<N>`: `0` for NaN, saturated beyond `[lo, hi]`, truncated toward 0.
fn to_signed(x: f64, lo: f64, hi: f64, min: i64, max: i64, mask: u64) -> R<u64> {
    let r = if x.is_nan() { 0 } else if lo < x { if x < hi { x as i64 } else { max } } else { min };
    Ok(r as u64 & mask)
}
/// `lean_float_to_uint<N>` and `lean_float32_to_uint<N>`: `0` below 0 and for NaN, saturated at the top.
fn to_unsigned(x: f64, top: f64, max: u64) -> R<u64> {
    Ok(if 0.0 <= x { if x < top { x as u64 } else { max } } else { 0 })
}
pub(crate) fn fto_u16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(f(a[0]), 65536.0, u16::MAX as u64) }
pub(crate) fn fto_u32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(f(a[0]), 4294967296.0, u32::MAX as u64) }
pub(crate) fn fto_i8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(f(a[0]), -129.0, 128.0, i8::MIN as i64, i8::MAX as i64, 0xff) }
pub(crate) fn fto_i16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(f(a[0]), -32769.0, 32768.0, i16::MIN as i64, i16::MAX as i64, 0xffff) }
pub(crate) fn fto_i32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(f(a[0]), -2147483649.0, 2147483648.0, i32::MIN as i64, i32::MAX as i64, 0xffff_ffff) }
pub(crate) fn fto_i64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(f(a[0]), -9223372036854775809.0, 9223372036854775808.0, i64::MIN, i64::MAX, u64::MAX) }
pub(crate) fn fto_float32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { gr(f(a[0]) as f32) }

float32_2!(f32_add, |x, y| x + y);
float32_2!(f32_sub, |x, y| x - y);
float32_2!(f32_mul, |x, y| x * y);
float32_2!(f32_div, |x, y| x / y);
pub(crate) fn f32_neg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { gr(-g(a[0])) }
pub(crate) fn f32_beq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]) == g(a[1])) }
pub(crate) fn f32_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]) < g(a[1])) }
pub(crate) fn f32_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]) <= g(a[1])) }
/// `lean_float32_of_bits` and `lean_float32_to_bits`: the same 32 bits.
pub(crate) fn f32_bits<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { Ok(a[0] & 0xffff_ffff) }
pub(crate) fn f32_to_string<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    // `std::to_string` of the value as a double.
    let x = g(a[0]) as f64;
    let s = if x.is_nan() { "NaN".to_string() } else if x.is_infinite() { if x > 0.0 { "inf".into() } else { "-inf".into() } } else { format!("{x:.6}") };
    o(mk_string(&s))
}
pub(crate) fn f32_to_u8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(g(a[0]) as f64, 256.0, u8::MAX as u64) }
pub(crate) fn f32_to_u16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(g(a[0]) as f64, 65536.0, u16::MAX as u64) }
pub(crate) fn f32_to_u32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(g(a[0]) as f64, 4294967296.0, u32::MAX as u64) }
pub(crate) fn f32_to_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_unsigned(g(a[0]) as f64, 18446744073709551616.0, u64::MAX) }
pub(crate) fn f32_to_i8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(g(a[0]) as f64, -129.0, 128.0, i8::MIN as i64, i8::MAX as i64, 0xff) }
pub(crate) fn f32_to_i16<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(g(a[0]) as f64, -32769.0, 32768.0, i16::MIN as i64, i16::MAX as i64, 0xffff) }
pub(crate) fn f32_to_i32<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(g(a[0]) as f64, -2147483649.0, 2147483648.0, i32::MIN as i64, i32::MAX as i64, 0xffff_ffff) }
pub(crate) fn f32_to_i64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { to_signed(g(a[0]) as f64, -9223372036854775809.0, 9223372036854775808.0, i64::MIN, i64::MAX, u64::MAX) }
pub(crate) fn f32_isnan<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]).is_nan()) }
pub(crate) fn f32_isfinite<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]).is_finite()) }
pub(crate) fn f32_isinf<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { b(g(a[0]).is_infinite()) }
/// `lean_float32_frexp`: the mantissa and, for a finite value, the exponent (`0` otherwise).
pub(crate) fn f32_frexp<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = g(a[0]);
    let mut e = 0i32;
    let m = unsafe { frexpf(x, &mut e) };
    o(pair(crate::interp::box_scalar(&crate::ir::Ty::Float32, m.to_bits() as u64), if x.is_finite() { mk_int_i64(e as i64) } else { bx(0) }))
}
/// `lean_float32_scaleb`, as `lean_float_scaleb`.
pub(crate) fn f32_scaleb<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = g(a[0]);
    gr(match small_int(a[1] as O) {
        Some(i) => unsafe { scalbnf(x, i as i32) },
        None if x == 0.0 || int_big(a[1] as O).is_negative() => 0.0,
        None => x * f32::INFINITY,
    })
}
pub(crate) fn f32_to_float<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { fr(g(a[0]) as f64) }
libm1f!(f32_sin, sinf);
libm1f!(f32_cos, cosf);
libm1f!(f32_tan, tanf);
libm1f!(f32_asin, asinf);
libm1f!(f32_acos, acosf);
libm1f!(f32_atan, atanf);
libm1f!(f32_sinh, sinhf);
libm1f!(f32_cosh, coshf);
libm1f!(f32_tanh, tanhf);
libm1f!(f32_asinh, asinhf);
libm1f!(f32_acosh, acoshf);
libm1f!(f32_atanh, atanhf);
libm1f!(f32_exp, expf);
libm1f!(f32_exp2, exp2f);
libm1f!(f32_log, logf);
libm1f!(f32_log2, log2f);
libm1f!(f32_log10, log10f);
libm1f!(f32_sqrt, sqrtf);
libm1f!(f32_cbrt, cbrtf);
libm1f!(f32_ceil, ceilf);
libm1f!(f32_floor, floorf);
libm1f!(f32_round, roundf);
libm1f!(f32_abs, fabsf);
pub(crate) fn f32_atan2<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { gr(unsafe { atan2f(g(a[0]), g(a[1])) }) }
pub(crate) fn f32_pow<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { gr(unsafe { powf(g(a[0]), g(a[1])) }) }
pub(crate) fn f32_fma<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> { gr(unsafe { fmaf(g(a[0]), g(a[1]), g(a[2])) }) }
