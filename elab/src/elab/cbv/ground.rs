//! Lean's `Sym.Simp.evalGround` (`Sym/Simp/EvalGround`): one operation of a builtin type on literal arguments
//! evaluated, with an `Eq.refl` proof (predicates by Sym's `…_eq_true`/`…_eq_false` lemmas). `Nat`, `Int` and `Bool`
//! are evaluated natively; an operation of the other builtin types on literals is reported as not supported.
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::sym::simp::{SimpCx, SymRes};
use crate::expr::Expr;
use crate::level::Level;
use crate::meta::{R, err};
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// A literal value of a builtin type `evalGround` handles natively.
#[derive(Clone)]
enum Val {
    Nat(BigUint),
    Int(BigInt),
}

/// Lean's `EvalStepConfig.maxExponent`.
const MAX_EXPONENT: u64 = 255;

impl<C: Core> Elab<C> {
    fn cnst0(&mut self, n: &str) -> Expr {
        let c = self.m.n(n);
        self.m.st().cnst(c, &[])
    }

    /// `toExpr` of an `Int` (Lean's `ToExpr Int`).
    fn int_to_expr(&mut self, v: &BigInt) -> Expr {
        let mk_nat = |me: &mut Self, n: BigUint| {
            let r = me.mk_raw_nat(n);
            let int = me.cnst0("Int");
            let inst = me.cnst0("instOfNat");
            let inst = me.m.st().app(inst, r);
            let of_nat = me.m.n("OfNat.ofNat");
            let f = me.m.st().cnst(of_nat, &[Level(0)]);
            me.m.st().apps(f, &[int, r, inst])
        };
        if v.sign() != Sign::Minus {
            return mk_nat(self, v.magnitude().clone());
        }
        let n = mk_nat(self, v.magnitude().clone());
        let neg = self.m.n("Neg.neg");
        let neg = self.m.st().cnst(neg, &[Level(0)]);
        let int = self.cnst0("Int");
        let inst = self.cnst0("Int.instNegInt");
        self.m.st().apps(neg, &[int, inst, n])
    }

    fn val_to_expr(&mut self, v: &Val) -> Expr {
        match v {
            Val::Nat(n) => self.sym_mk_nat_lit(n.clone()),
            Val::Int(i) => self.int_to_expr(i),
        }
    }

    fn ground_bool_expr(&mut self, cx: &SimpCx<'_, C>, b: bool) -> Expr {
        if b { cx.sym.shared.btrue } else { cx.sym.shared.bfalse }
    }

    /// `Eq.refl.{1} τ e` with `e` shared, done.
    fn ground_step(&mut self, cx: &mut SimpCx<'_, C>, ty: &str, e: Expr) -> R<SymRes> {
        let e = self.sym_share_inc(cx.sym, e)?;
        let t = self.cnst0(ty);
        let one = self.m.st().lv.one();
        let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
        let h = self.m.st().apps(er, &[t, e]);
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// Lean's `eagerReflBoolTrue`/`eagerReflBoolFalse`.
    fn eager_refl_bool(&mut self, cx: &SimpCx<'_, C>, b: bool) -> Expr {
        let bv = self.ground_bool_expr(cx, b);
        let bool_t = self.cnst0("Bool");
        let one = self.m.st().lv.one();
        let eq = self.m.st().cnst(cx.sym.ns.eq, &[one]);
        let eq = self.m.st().apps(eq, &[bool_t, bv, bv]);
        let er = self.m.st().cnst(cx.sym.ns.eq_refl, &[one]);
        let refl = self.m.st().apps(er, &[bool_t, bv]);
        let ea = self.m.n("eagerReduce");
        let ea = self.m.st().cnst(ea, &[Level(0)]);
        self.m.st().apps(ea, &[eq, refl])
    }

    /// The builtin type `α` names, as `match_expr` on it sees it.
    fn ground_type(&mut self, alpha: Expr) -> Option<String> {
        let a = self.sym_cleanup_annotations(alpha);
        let (f, args) = self.m.st_ref().app_args(a);
        let c = self.m.st_ref().const_name(f)?;
        let n = self.m.st_ref().names.display(c);
        let arity = match n.as_str() {
            "Fin" | "BitVec" => 1,
            _ => 0,
        };
        (args.len() == arity).then_some(n)
    }

    /// Whether `e` is a literal of the builtin type `ty` that is not evaluated natively.
    fn other_literal(&mut self, cx: &SimpCx<'_, C>, ty: &str, e: Expr) -> bool {
        match ty {
            "Rat" => self.sym_int_value(cx.sym, e).is_some() || {
                let hdiv = cx.sym.ns.hdiv;
                self.match_app(e, hdiv, 6).is_some()
            },
            "Fin" => self.sym_fin_value(cx.sym, e).is_some(),
            "BitVec" => self.sym_bitvec_value(cx.sym, e).is_some(),
            "UInt8" | "UInt16" | "UInt32" | "UInt64" => self.sym_nat_value(cx.sym, e).is_some(),
            "Int8" | "Int16" | "Int32" | "Int64" => self.sym_int_value(cx.sym, e).is_some(),
            "String" => self.sym_string_value(e).is_some(),
            "Char" => self.sym_char_value(cx.sym, e).is_some(),
            _ => false,
        }
    }

    fn unsupported<T>(&self, op: &str, ty: &str) -> R<T> {
        err(format!("cbv: ground evaluation of `{op}` at `{ty}` is not supported natively yet"))
    }

    fn val_of(&mut self, cx: &SimpCx<'_, C>, ty: &str, e: Expr) -> Option<Val> {
        match ty {
            "Nat" => self.sym_nat_value(cx.sym, e).map(Val::Nat),
            "Int" => self.sym_int_value(cx.sym, e).map(Val::Int),
            _ => None,
        }
    }

    /// A binary operation of `α` on literals.
    fn ground_bin(&mut self, cx: &mut SimpCx<'_, C>, op: &str, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let allowed: &[&str] = match op {
            "+" | "-" | "*" | "/" | "%" => &["Nat", "Int", "Rat", "Fin", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64"],
            _ => &["Nat", "Fin", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64"],
        };
        if !allowed.contains(&ty.as_str()) || (ty == "Rat" && op == "%") {
            return Ok(SymRes::RFL);
        }
        if ty != "Nat" && ty != "Int" {
            if self.other_literal(cx, &ty, a) && self.other_literal(cx, &ty, b) {
                return self.unsupported(op, &ty);
            }
            return Ok(SymRes::RFL);
        }
        let (Some(x), Some(y)) = (self.val_of(cx, &ty, a), self.val_of(cx, &ty, b)) else { return Ok(SymRes::RFL) };
        let r = match (x, y) {
            (Val::Nat(x), Val::Nat(y)) => Val::Nat(match op {
                "+" => x + y,
                "-" => if x >= y { x - y } else { BigUint::zero() },
                "*" => x * y,
                "/" => if y.is_zero() { BigUint::zero() } else { x / y },
                "%" => if y.is_zero() { x } else { x % y },
                "&&&" => x & y,
                "|||" => x | y,
                _ => x ^ y,
            }),
            (Val::Int(x), Val::Int(y)) => Val::Int(match op {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => int_ediv(&x, &y),
                _ => int_emod(&x, &y),
            }),
            _ => return Ok(SymRes::RFL),
        };
        let e = self.val_to_expr(&r);
        self.ground_step(cx, &ty, e)
    }

    /// Lean's `evalPow`.
    fn ground_pow(&mut self, cx: &mut SimpCx<'_, C>, alpha: Expr, beta: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let (Some(ta), Some(tb)) = (self.ground_type(alpha), self.ground_type(beta)) else { return Ok(SymRes::RFL) };
        if tb == "Int" {
            if ta == "Rat" && self.other_literal(cx, "Rat", a) && self.sym_int_value(cx.sym, b).is_some() {
                return self.unsupported("^", "Rat");
            }
            return Ok(SymRes::RFL);
        }
        if tb != "Nat" {
            return Ok(SymRes::RFL);
        }
        let Some(n) = self.sym_nat_value(cx.sym, b) else { return Ok(SymRes::RFL) };
        let ok = ["Nat", "Int", "Rat", "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64"];
        if !ok.contains(&ta.as_str()) {
            return Ok(SymRes::RFL);
        }
        if ta != "Nat" && ta != "Int" {
            if self.other_literal(cx, &ta, a) && n <= BigUint::from(MAX_EXPONENT) {
                return self.unsupported("^", &ta);
            }
            return Ok(SymRes::RFL);
        }
        let Some(x) = self.val_of(cx, &ta, a) else { return Ok(SymRes::RFL) };
        if n > BigUint::from(MAX_EXPONENT) {
            return Ok(SymRes::RFL);
        }
        let k = n.to_u32().expect("an exponent at most 255");
        let r = match x {
            Val::Nat(x) => Val::Nat(num_traits::pow(x, k as usize)),
            Val::Int(x) => Val::Int(num_traits::pow(x, k as usize)),
        };
        let e = self.val_to_expr(&r);
        self.ground_step(cx, &ta, e)
    }

    /// Lean's `evalShift`.
    fn ground_shift(&mut self, cx: &mut SimpCx<'_, C>, left: bool, alpha: Expr, beta: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let op = if left { "<<<" } else { ">>>" };
        let (Some(ta), Some(tb)) = (self.ground_type(alpha), self.ground_type(beta)) else { return Ok(SymRes::RFL) };
        if alpha == beta {
            if ta == "Nat" {
                let (Some(x), Some(y)) = (self.sym_nat_value(cx.sym, a), self.sym_nat_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
                let Some(k) = y.to_usize() else { return Ok(SymRes::RFL) };
                let r = if left { x << k } else { x >> k };
                let e = self.sym_mk_nat_lit(r);
                return self.ground_step(cx, "Nat", e);
            }
            let ok = ["Fin", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "Int8", "Int16", "Int32", "Int64"];
            if ok.contains(&ta.as_str()) && self.other_literal(cx, &ta, a) && self.other_literal(cx, &ta, b) {
                return self.unsupported(op, &ta);
            }
            return Ok(SymRes::RFL);
        }
        if tb == "Nat" && ta == "Int" {
            let (Some(x), Some(y)) = (self.sym_int_value(cx.sym, a), self.sym_nat_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
            let Some(k) = y.to_usize() else { return Ok(SymRes::RFL) };
            let r = if left { x << k } else { x >> k };
            let e = self.int_to_expr(&r);
            return self.ground_step(cx, "Int", e);
        }
        if (tb == "Nat" && ta == "BitVec" && self.other_literal(cx, "BitVec", a) && self.sym_nat_value(cx.sym, b).is_some())
            || (tb == "BitVec" && ta == "BitVec" && self.other_literal(cx, "BitVec", a) && self.other_literal(cx, "BitVec", b))
        {
            return self.unsupported(op, "BitVec");
        }
        Ok(SymRes::RFL)
    }

    /// Lean's `evalBinPred` with Sym's lemmas `Lean.Sym.τ.name_eq_true`/`…_eq_false`.
    fn ground_pred(&mut self, cx: &mut SimpCx<'_, C>, lemma: &str, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let (x, y) = match ty.as_str() {
            "Nat" | "Int" => match (self.val_of(cx, &ty, a), self.val_of(cx, &ty, b)) {
                (Some(x), Some(y)) => (x, y),
                _ => return Ok(SymRes::RFL),
            },
            "Bool" if lemma == "eq" => {
                let (Some(x), Some(y)) = (self.sym_bool_value(cx.sym, a), self.sym_bool_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
                return self.ground_pred_result(cx, &ty, lemma, a, b, x == y);
            }
            "Rat" | "Fin" | "BitVec" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "Int8" | "Int16" | "Int32" | "Int64" | "Char" | "String" => {
                if lemma == "dvd" {
                    return Ok(SymRes::RFL);
                }
                if ty == "String" && lemma == "eq" {
                    let (Some(x), Some(y)) = (self.sym_string_value(a), self.sym_string_value(b)) else { return Ok(SymRes::RFL) };
                    if x == y {
                        let st = self.cnst0("String");
                        let one = self.m.st().lv.one();
                        let es = self.m.n("eq_self");
                        let es = self.m.st().cnst(es, &[one]);
                        let h = self.m.st().apps(es, &[st, a]);
                        return Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false });
                    }
                    return self.unsupported("=", "String");
                }
                if self.other_literal(cx, &ty, a) && self.other_literal(cx, &ty, b) {
                    return self.unsupported(lemma, &ty);
                }
                return Ok(SymRes::RFL);
            }
            _ => return Ok(SymRes::RFL),
        };
        let r = match (lemma, x, y) {
            ("lt", Val::Nat(x), Val::Nat(y)) => x < y,
            ("le", Val::Nat(x), Val::Nat(y)) => x <= y,
            ("eq", Val::Nat(x), Val::Nat(y)) => x == y,
            ("dvd", Val::Nat(x), Val::Nat(y)) => if x.is_zero() { y.is_zero() } else { (y % x).is_zero() },
            ("lt", Val::Int(x), Val::Int(y)) => x < y,
            ("le", Val::Int(x), Val::Int(y)) => x <= y,
            ("eq", Val::Int(x), Val::Int(y)) => x == y,
            ("dvd", Val::Int(x), Val::Int(y)) => if x.is_zero() { y.is_zero() } else { (y % x).is_zero() },
            _ => return Ok(SymRes::RFL),
        };
        self.ground_pred_result(cx, &ty, lemma, a, b, r)
    }

    fn ground_pred_result(&mut self, cx: &mut SimpCx<'_, C>, ty: &str, lemma: &str, a: Expr, b: Expr, r: bool) -> R<SymRes> {
        let thm = format!("Lean.Sym.{ty}.{lemma}_eq_{}", if r { "true" } else { "false" });
        let thm = self.cnst0(&thm);
        let refl = self.eager_refl_bool(cx, r);
        let h = self.m.st().apps(thm, &[a, b, refl]);
        let e = if r { cx.sym.shared.true_ } else { cx.sym.shared.false_ };
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// Lean's `evalBinBoolPred` (`==`, `!=`).
    fn ground_bool_pred(&mut self, cx: &mut SimpCx<'_, C>, ne: bool, alpha: Expr, a: Expr, b: Expr) -> R<SymRes> {
        let Some(ty) = self.ground_type(alpha) else { return Ok(SymRes::RFL) };
        let r = match ty.as_str() {
            "Bool" => {
                let (Some(x), Some(y)) = (self.sym_bool_value(cx.sym, a), self.sym_bool_value(cx.sym, b)) else { return Ok(SymRes::RFL) };
                x == y
            }
            "Nat" | "Int" => {
                let (Some(x), Some(y)) = (self.val_of(cx, &ty, a), self.val_of(cx, &ty, b)) else { return Ok(SymRes::RFL) };
                match (x, y) {
                    (Val::Nat(x), Val::Nat(y)) => x == y,
                    (Val::Int(x), Val::Int(y)) => x == y,
                    _ => return Ok(SymRes::RFL),
                }
            }
            "Rat" | "Fin" | "BitVec" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "Int8" | "Int16" | "Int32" | "Int64" => {
                if self.other_literal(cx, &ty, a) && self.other_literal(cx, &ty, b) {
                    return self.unsupported(if ne { "!=" } else { "==" }, &ty);
                }
                return Ok(SymRes::RFL);
            }
            _ => return Ok(SymRes::RFL),
        };
        let r = r != ne;
        let e = self.ground_bool_expr(cx, r);
        let e = self.sym_share_inc(cx.sym, e)?;
        let h = self.eager_refl_bool(cx, r);
        Ok(SymRes::Step { e, proof: h, done: true, cd: false })
    }

    /// A function of `Nat`s or `Int`s to a `Nat` or `Int` result.
    fn ground_fn(&mut self, cx: &mut SimpCx<'_, C>, name: &str, args: &[Expr]) -> R<SymRes> {
        let nat = |me: &mut Self, cx: &SimpCx<'_, C>, e: Expr| me.sym_nat_value(cx.sym, e);
        let int = |me: &mut Self, cx: &SimpCx<'_, C>, e: Expr| me.sym_int_value(cx.sym, e);
        let (r, ty) = match name {
            "Nat.gcd" => {
                let (Some(x), Some(y)) = (nat(self, cx, args[0]), nat(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                (Val::Nat(x.gcd(&y)), "Nat")
            }
            "Nat.succ" => {
                let Some(x) = nat(self, cx, args[0]) else { return Ok(SymRes::RFL) };
                (Val::Nat(x + 1u32), "Nat")
            }
            "Nat.log2" => {
                let Some(x) = nat(self, cx, args[0]) else { return Ok(SymRes::RFL) };
                if x > BigUint::one() << (MAX_EXPONENT as usize) {
                    return Ok(SymRes::RFL);
                }
                let l = if x.is_zero() { 0 } else { x.bits() - 1 };
                (Val::Nat(BigUint::from(l)), "Nat")
            }
            "Int.gcd" => {
                let (Some(x), Some(y)) = (int(self, cx, args[0]), int(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                (Val::Nat(x.magnitude().gcd(y.magnitude())), "Nat")
            }
            "Int.bmod" | "Int.bdiv" => {
                let (Some(x), Some(m)) = (int(self, cx, args[0]), nat(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                let mi = BigInt::from(m.clone());
                let r = int_emod(&x, &mi);
                let half = (mi.clone() + 1) / 2;
                let v = if name == "Int.bmod" {
                    if r < half { r } else { r - mi }
                } else if m.is_zero() {
                    BigInt::zero()
                } else {
                    let q = int_ediv(&x, &mi);
                    if r < half { q } else { q + 1 }
                };
                (Val::Int(v), "Int")
            }
            _ => {
                let (Some(x), Some(y)) = (int(self, cx, args[0]), int(self, cx, args[1])) else { return Ok(SymRes::RFL) };
                let v = match name {
                    "Int.tdiv" => if y.is_zero() { BigInt::zero() } else { &x / &y },
                    "Int.tmod" => if y.is_zero() { x.clone() } else { &x % &y },
                    "Int.fdiv" => if y.is_zero() { BigInt::zero() } else { x.div_floor(&y) },
                    _ => if y.is_zero() { x.clone() } else { x.mod_floor(&y) },
                };
                (Val::Int(v), "Int")
            }
        };
        let e = self.val_to_expr(&r);
        self.ground_step(cx, ty, e)
    }

    /// Lean's `evalGround`.
    pub(super) fn cbv_eval_ground(&mut self, cx: &mut SimpCx<'_, C>, e: Expr) -> R<SymRes> {
        let e0 = self.sym_cleanup_annotations(e);
        let (f, args) = self.m.st_ref().app_args(e0);
        let Some(c) = self.m.st_ref().const_name(f) else {
            return Ok(SymRes::RFL);
        };
        let name = self.m.st_ref().names.display(c);
        let n = args.len();
        match (name.as_str(), n) {
            ("HAdd.hAdd", 6) => self.ground_bin(cx, "+", args[0], args[4], args[5]),
            ("HSub.hSub", 6) => self.ground_bin(cx, "-", args[0], args[4], args[5]),
            ("HMul.hMul", 6) => self.ground_bin(cx, "*", args[0], args[4], args[5]),
            ("HDiv.hDiv", 6) => {
                if self.ground_type(args[0]).as_deref() == Some("Rat") {
                    return if self.other_literal(cx, "Rat", args[4]) && self.other_literal(cx, "Rat", args[5]) { self.unsupported("/", "Rat") } else { Ok(SymRes::RFL) };
                }
                self.ground_bin(cx, "/", args[0], args[4], args[5])
            }
            ("HMod.hMod", 6) => self.ground_bin(cx, "%", args[0], args[4], args[5]),
            ("HPow.hPow", 6) => self.ground_pow(cx, args[0], args[1], args[4], args[5]),
            ("HAnd.hAnd", 6) => self.ground_bin(cx, "&&&", args[0], args[4], args[5]),
            ("HXor.hXor", 6) => self.ground_bin(cx, "^^^", args[0], args[4], args[5]),
            ("HOr.hOr", 6) => self.ground_bin(cx, "|||", args[0], args[4], args[5]),
            ("HShiftLeft.hShiftLeft", 6) => self.ground_shift(cx, true, args[0], args[1], args[4], args[5]),
            ("HShiftRight.hShiftRight", 6) => self.ground_shift(cx, false, args[0], args[1], args[4], args[5]),
            ("Inv.inv", 3) => {
                if self.ground_type(args[0]).as_deref() == Some("Rat") && self.other_literal(cx, "Rat", args[2]) {
                    return self.unsupported("⁻¹", "Rat");
                }
                Ok(SymRes::RFL)
            }
            ("Neg.neg", 3) => {
                let Some(ty) = self.ground_type(args[0]) else { return Ok(SymRes::RFL) };
                match ty.as_str() {
                    "Int" => {
                        let Some(x) = self.sym_int_value(cx.sym, args[2]) else { return Ok(SymRes::RFL) };
                        let r = self.int_to_expr(&-x);
                        let r = self.ground_step(cx, "Int", r)?;
                        // `skipIfUnchanged`.
                        Ok(match r {
                            SymRes::Step { e: e2, .. } if e2 == e => SymRes::RFL,
                            r => r,
                        })
                    }
                    "Rat" | "Fin" | "BitVec" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "Int8" | "Int16" | "Int32" | "Int64" => {
                        if self.other_literal(cx, &ty, args[2]) { self.unsupported("-", &ty) } else { Ok(SymRes::RFL) }
                    }
                    _ => Ok(SymRes::RFL),
                }
            }
            ("Complement.complement", 3) => {
                let Some(ty) = self.ground_type(args[0]) else { return Ok(SymRes::RFL) };
                match ty.as_str() {
                    "Int" => {
                        let Some(x) = self.sym_int_value(cx.sym, args[2]) else { return Ok(SymRes::RFL) };
                        let r = self.int_to_expr(&(-x - 1));
                        self.ground_step(cx, "Int", r)
                    }
                    "BitVec" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "Int8" | "Int16" | "Int32" | "Int64" => {
                        if self.other_literal(cx, &ty, args[2]) { self.unsupported("~~~", &ty) } else { Ok(SymRes::RFL) }
                    }
                    _ => Ok(SymRes::RFL),
                }
            }
            ("Nat.gcd", 2) | ("Int.gcd", 2) | ("Int.tdiv", 2) | ("Int.fdiv", 2) | ("Int.bdiv", 2) | ("Int.tmod", 2) | ("Int.fmod", 2) | ("Int.bmod", 2) => {
                self.ground_fn(cx, &name, &args)
            }
            ("Nat.succ", 1) | ("Nat.log2", 1) => self.ground_fn(cx, &name, &args),
            ("LE.le", 4) => self.ground_pred(cx, "le", args[0], args[2], args[3]),
            ("LT.lt", 4) => self.ground_pred(cx, "lt", args[0], args[2], args[3]),
            ("Dvd.dvd", 4) => self.ground_pred(cx, "dvd", args[0], args[2], args[3]),
            ("Eq", 3) => {
                if args[1] == args[2] {
                    let u = self.sym_level(cx.sym, args[0])?;
                    let es = self.m.n("eq_self");
                    let es = self.m.st().cnst(es, &[u]);
                    let h = self.m.st().apps(es, &[args[0], args[1]]);
                    return Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false });
                }
                self.ground_pred(cx, "eq", args[0], args[1], args[2])
            }
            ("BEq.beq", 4) => self.ground_bool_pred(cx, false, args[0], args[2], args[3]),
            ("bne", 4) => self.ground_bool_pred(cx, true, args[0], args[2], args[3]),
            ("Not", 1) => {
                let a = self.sym_cleanup_annotations(args[0]);
                let ns = cx.sym.ns.clone();
                if self.m.st_ref().is_const_of(a, ns.true_) {
                    let h = self.cnst0("Lean.Sym.not_true_eq");
                    Ok(SymRes::Step { e: cx.sym.shared.false_, proof: h, done: true, cd: false })
                } else if self.m.st_ref().is_const_of(a, ns.false_) {
                    let h = self.cnst0("Lean.Sym.not_false_eq");
                    Ok(SymRes::Step { e: cx.sym.shared.true_, proof: h, done: true, cd: false })
                } else {
                    Ok(SymRes::RFL)
                }
            }
            ("Bool.and", 2) | ("Bool.or", 2) => {
                let (Some(x), Some(y)) = (self.sym_bool_value(cx.sym, args[0]), self.sym_bool_value(cx.sym, args[1])) else { return Ok(SymRes::RFL) };
                let r = if name == "Bool.and" { x && y } else { x || y };
                let r = self.ground_bool_expr(cx, r);
                self.ground_step(cx, "Bool", r)
            }
            ("Bool.not", 1) => {
                let Some(x) = self.sym_bool_value(cx.sym, args[0]) else { return Ok(SymRes::RFL) };
                let r = self.ground_bool_expr(cx, !x);
                self.ground_step(cx, "Bool", r)
            }
            ("HAppend.hAppend", 6) | ("GetElem.getElem", 8) => {
                if self.ground_type(args[0]).as_deref() == Some("BitVec") && self.sym_bitvec_value(cx.sym, args[if n == 6 { 4 } else { 5 }]).is_some() {
                    return self.unsupported(&name, "BitVec");
                }
                Ok(SymRes::RFL)
            }
            (other, _) if other.starts_with("BitVec.") || other.ends_with(".toBitVec") => {
                // The `BitVec` operations evaluate when their `BitVec` and `Nat` arguments are literals.
                let lit = args.iter().any(|&a| self.sym_bitvec_value(cx.sym, a).is_some());
                if lit { self.unsupported(other, "BitVec") } else { Ok(SymRes::RFL) }
            }
            _ => Ok(SymRes::RFL),
        }
    }
}

/// Lean's `Int.ediv`: Euclidean division (the remainder is nonnegative), `0` for a zero divisor.
fn int_ediv(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return BigInt::zero();
    }
    (x - int_emod(x, y)) / y
}

/// Lean's `Int.emod`: the nonnegative remainder of Euclidean division, `x` for a zero divisor.
fn int_emod(x: &BigInt, y: &BigInt) -> BigInt {
    if y.is_zero() {
        return x.clone();
    }
    x.mod_floor(&y.abs())
}
