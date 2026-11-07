//! `Nat`, `Int`, fixed-width integers, `Float` and `Bool`: `lean.h`'s inline functions and the big-number
//! parts of `runtime/object.cpp`.
use crate::interp::{Host, Own, R, Rt};
use crate::obj::*;
use num_bigint::{BigInt, Sign};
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
        fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
nat2!(nat_lcm, |x, y| if x == 0 || y == 0 { Some(0) } else { (x / x.gcd(&y)).checked_mul(y) }, |x, y| x.lcm(&y));
nat2!(nat_land, |x, y| Some(x & y), |x, y| x & y);
nat2!(nat_lor, |x, y| Some(x | y), |x, y| x | y);
nat2!(nat_xor, |x, y| Some(x ^ y), |x, y| x ^ y);
nat2!(nat_shiftr, |x, y| Some(if y >= 64 { 0 } else { x >> y }), |x, y| x >> y.to_usize().unwrap_or(usize::MAX));
nat2!(nat_shiftl, |x, y| if y < 64 && (x << y) >> y == x { Some(x << y) } else { None }, |x, y| x << y.to_usize().expect("shift too large"));
nat2!(nat_pow, |x, y| if y <= u32::MAX as u64 { x.checked_pow(y as u32) } else { None }, |x, y| num_traits::pow(x, y.to_usize().expect("exponent too large")));

fn nat_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    if is_scalar(x) || is_scalar(y) { b(x == y) } else { b(big(x) == big(y)) }
}
fn nat_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    match (small(x), small(y)) {
        (Some(x), Some(y)) => b(x < y),
        _ => b(big(x) < big(y)),
    }
}
fn nat_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    match (small(x), small(y)) {
        (Some(x), Some(y)) => b(x <= y),
        _ => b(big(x) <= big(y)),
    }
}
fn nat_succ<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    match small(x) {
        Some(x) => o(mk_nat_u64(x + 1)),
        None => o(mk_nat(big(x) + 1)),
    }
}
fn nat_pred<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    match small(x) {
        Some(x) => o(bx(x.saturating_sub(1) as usize)),
        None => o(mk_nat(big(x) - 1)),
    }
}
fn nat_log2<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = big(a[0] as O);
    o(bx(if v.is_zero() { 0 } else { v.bits() as usize - 1 }))
}
fn nat_test_bit<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (v, i) = (big(a[0] as O), big(a[1] as O));
    b(match i.to_u64() {
        Some(i) => v.bit(i),
        None => false,
    })
}
fn nat_repr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_string(&big(a[0] as O).to_string()))
}

macro_rules! int2 {
    ($name:ident, $fast:expr, $slow:expr) => {
        fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
int2!(int_fdiv, |x, y| Some(if y == 0 { 0 } else { Integer::div_floor(&x, &y) }), |x, y| if y.is_zero() { y } else { Integer::div_floor(&x, &y) });
int2!(int_fmod, |x, y| Some(if y == 0 { x } else { Integer::mod_floor(&x, &y) }), |x, y| if y.is_zero() { x } else { Integer::mod_floor(&x, &y) });
int2!(int_land, |x, y| Some(x & y), |x, y| x & y);
int2!(int_lor, |x, y| Some(x | y), |x, y| x | y);
int2!(int_xor, |x, y| Some(x ^ y), |x, y| x ^ y);

fn int_shiftr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, s) = (int_big(a[0] as O), big(a[1] as O));
    let s = s.to_usize().unwrap_or(usize::MAX).min(1 << 20);
    o(mk_int(Integer::div_floor(&x, &(BigInt::one() << s))))
}
fn int_neg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_int(-int_big(a[0] as O)))
}
fn int_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(int_big(a[0] as O) == int_big(a[1] as O))
}
fn int_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    match (small_int(a[0] as O), small_int(a[1] as O)) {
        (Some(x), Some(y)) => b(x < y),
        _ => b(int_big(a[0] as O) < int_big(a[1] as O)),
    }
}
fn int_le<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    match (small_int(a[0] as O), small_int(a[1] as O)) {
        (Some(x), Some(y)) => b(x <= y),
        _ => b(int_big(a[0] as O) <= int_big(a[1] as O)),
    }
}
/// `Int.ofNat` consumes its argument.
fn nat_to_int<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    if is_scalar(x) {
        return o(mk_int_i64(unbx(x) as i64));
    }
    let v = big(x);
    dec(x);
    o(mk_int(v))
}
/// `Int.negSucc` consumes its argument.
fn int_neg_succ<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    let v = big(x);
    dec(x);
    o(mk_int(-(v + BigInt::one())))
}
fn nat_abs<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_nat(int_big(a[0] as O).abs()))
}
fn int_to_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = int_big(a[0] as O);
    o(mk_nat(if v.is_negative() { BigInt::zero() } else { v }))
}
fn int_dec_nonneg<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(!int_big(a[0] as O).is_negative())
}
fn int_repr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_string(&int_big(a[0] as O).to_string()))
}

/// Fixed-width integers: the IR keeps an `N`-bit value zero-extended in its slot, signed or not.
macro_rules! fixed {
    ($m:ident, $T:literal, $u:ty, $i:ty, $bits:expr, $signed:expr) => {
        mod $m {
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

            pub fn register<H: Host>(rt: &mut Rt<H>) {
                let t = $T;
                let ops: &[(&str, crate::interp::Prim<H>, Own)] = &[
                    ("add", add, Own::Borrow), ("sub", sub, Own::Borrow), ("mul", mul, Own::Borrow), ("div", div, Own::Borrow),
                    ("mod", modu, Own::Borrow), ("land", land, Own::Borrow), ("lor", lor, Own::Borrow), ("xor", xor, Own::Borrow),
                    ("shiftLeft", shl, Own::Borrow), ("shiftRight", shr, Own::Borrow), ("complement", complement, Own::Borrow),
                    ("neg", neg, Own::Borrow), ("abs", abs, Own::Borrow), ("decEq", dec_eq, Own::Borrow), ("decLt", dec_lt, Own::Borrow),
                    ("decLe", dec_le, Own::Borrow), ("ofNat", of_nat, Own::Borrow), ("ofNatLT", of_nat, Own::Borrow),
                    ("ofNatTruncate", of_nat, Own::Borrow), ("ofInt", of_int, Own::Borrow), ("ofBitVec", of_nat_own, Own::Decl),
                    ("toNat", to_nat, Own::Borrow), ("toBitVec", to_nat, Own::Borrow), ("toInt", to_int, Own::Borrow),
                    ("toUInt8", to_u8, Own::Borrow), ("toUInt16", to_u16, Own::Borrow), ("toUInt32", to_u32, Own::Borrow),
                    ("toUInt64", to_u64, Own::Borrow), ("toUSize", to_u64, Own::Borrow), ("toInt8", to_i8, Own::Borrow),
                    ("toInt16", to_i16, Own::Borrow), ("toInt32", to_i32, Own::Borrow), ("toInt64", to_u64, Own::Borrow),
                    ("toISize", to_u64, Own::Borrow), ("toFloat", to_float, Own::Borrow), ("toFloat32", to_float32, Own::Borrow),
                    ("log2", log2, Own::Borrow), ("repr", repr, Own::Borrow),
                ];
                for (n, f, own) in ops {
                    rt.prim(&format!("{t}.{n}"), *f, *own);
                }
            }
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
        fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
            let g: fn(f64) -> f64 = $e;
            fr(g(f(a[0])))
        }
    };
}
macro_rules! float2 {
    ($name:ident, $e:expr) => {
        fn $name<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
fn fbeq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) == f(a[1]))
}
fn flt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) < f(a[1]))
}
fn fle<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(f(a[0]) <= f(a[1]))
}
fn fof_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    fr(big(a[0] as O).to_f64().unwrap_or(f64::INFINITY))
}
fn fof_int<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    fr(int_big(a[0] as O).to_f64().unwrap_or(f64::NAN))
}
/// `Float.ofScientific m s e` = `m * 10^(-e)` if `s` else `m * 10^e` (`lean_float_of_scientific`).
fn fof_scientific<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let m = big(a[0] as O);
    let neg = a[1] != 0;
    let e = big(a[2] as O);
    let s = format!("{}e{}{}", m, if neg { "-" } else { "" }, e);
    fr(s.parse::<f64>().unwrap_or(f64::INFINITY))
}
fn fto_string<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    // `std::to_string` of a double prints six decimals.
    let s = if x.is_nan() { "NaN".to_string() } else if x.is_infinite() { if x > 0.0 { "inf".into() } else { "-inf".into() } } else { format!("{x:.6}") };
    o(mk_string(&s))
}
fn fto_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= u64::MAX as f64 { u64::MAX } else { x as u64 })
}
fn fto_u8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = f(a[0]);
    Ok(if x.is_nan() || x <= 0.0 { 0 } else if x >= 255.0 { 255 } else { x as u64 })
}
fn fof_bits<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0])
}
fn bool_to_u64<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0] & 1)
}
fn uint32_of_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(nat_u64(a[0] as O) & 0xffff_ffff)
}
fn char_of_nat<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = nat_u64(a[0] as O);
    Ok(if v < 0xd800 || (0xdfff < v && v < 0x110000) { v } else { 0 })
}
fn mix_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(crate::name::mix_hash(a[0], a[1]))
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    let b = Own::Borrow;
    let d = Own::Decl;
    let ps: &[(&str, crate::interp::Prim<H>, Own)] = &[
        ("Nat.add", nat_add, b), ("Nat.sub", nat_sub, b), ("Nat.mul", nat_mul, b), ("Nat.div", nat_div, b),
        ("Nat.divExact", nat_div, b), ("Nat.mod", nat_mod, b), ("Nat.gcd", nat_gcd, b), ("Nat.lcm", nat_lcm, b),
        ("Nat.land", nat_land, b), ("Nat.lor", nat_lor, b), ("Nat.xor", nat_xor, b), ("Nat.shiftRight", nat_shiftr, b),
        ("Nat.shiftLeft", nat_shiftl, b), ("Nat.pow", nat_pow, b), ("Nat.decEq", nat_eq, b), ("Nat.beq", nat_eq, b),
        ("Nat.decLt", nat_lt, b), ("Nat.blt", nat_lt, b), ("Nat.decLe", nat_le, b), ("Nat.ble", nat_le, b), ("Nat.succ", nat_succ, b),
        ("Nat.pred", nat_pred, b), ("Nat.log2", nat_log2, b), ("Nat.testBit", nat_test_bit, b), ("Nat.repr", nat_repr, b),
        ("Int.add", int_add, b), ("Int.sub", int_sub, b), ("Int.mul", int_mul, b), ("Int.div", int_tdiv, b), ("Int.tdiv", int_tdiv, b),
        ("Int.mod", int_tmod, b), ("Int.tmod", int_tmod, b), ("Int.ediv", int_ediv, b), ("Int.emod", int_emod, b),
        ("Int.fdiv", int_fdiv, b), ("Int.fmod", int_fmod, b), ("Int.divExact", int_tdiv, b), ("Int.land", int_land, b),
        ("Int.lor", int_lor, b), ("Int.xor", int_xor, b), ("Int.shiftRight", int_shiftr, b), ("Int.neg", int_neg, b),
        ("Int.decEq", int_eq, b), ("Int.decLt", int_lt, b), ("Int.decLe", int_le, b), ("Int.ofNat", nat_to_int, d),
        ("Int.negSucc", int_neg_succ, d), ("Int.natAbs", nat_abs, b), ("Int.toNat", int_to_nat, b),
        ("Int.decNonneg", int_dec_nonneg, b), ("Int.repr", int_repr, b),
        ("Float.add", fadd, b), ("Float.sub", fsub, b), ("Float.mul", fmul, b), ("Float.div", fdiv, b), ("Float.pow", fpow, b),
        ("Float.neg", fneg, b), ("Float.sqrt", fsqrt, b), ("Float.floor", ffloor, b), ("Float.ceil", fceil, b),
        ("Float.round", fround, b), ("Float.abs", fabs, b), ("Float.exp", fexp, b), ("Float.log", flog, b), ("Float.log2", flog2, b),
        ("Float.log10", flog10, b), ("Float.beq", fbeq, b), ("Float.decLt", flt, b), ("Float.decLe", fle, b),
        ("Float.ofNat", fof_nat, b), ("Float.ofInt", fof_int, b), ("Float.ofScientific", fof_scientific, b),
        ("Float.toString", fto_string, b), ("Float.toUInt64", fto_u64, b), ("Float.toUSize", fto_u64, b),
        ("Float.toUInt8", fto_u8, b), ("Float.ofBits", fof_bits, b), ("Float.toBits", fof_bits, b),
        ("Bool.toUInt64", bool_to_u64, b), ("Lean.BinderInfo.toUInt64", bool_to_u64, b), ("Char.ofNatAux", char_of_nat, b),
        ("UInt32.ofNatLT", uint32_of_nat, b), ("mixHash", mix_hash, b),
    ];
    for (n, f, own) in ps {
        rt.prim(n, *f, *own);
    }
    u8_::register(rt);
    u16_::register(rt);
    u32_::register(rt);
    u64_::register(rt);
    usize_::register(rt);
    i8_::register(rt);
    i16_::register(rt);
    i32_::register(rt);
    i64_::register(rt);
    isize_::register(rt);
    let _ = Sign::Plus;
}
