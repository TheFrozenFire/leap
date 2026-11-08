//! Lean's `simp +arith` on natural numbers (`Meta/Tactic/Simp/Arith/Nat`, over `Init/Data/Nat/Internal/Linear`):
//! linear constraints and terms reflected as `Nat.Internal.Linear` expressions over sorted atoms, normalized by the
//! same functions Lean's kernel evaluates in the proof, and rewritten with `eq_of_toNormPoly_eq` and friends.
//! Coefficients are machine words; a constraint whose normalization would overflow one is left as it is.
use super::Elab;
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;

/// `Nat.Internal.Linear.fixedVar`: the variable of numerals.
const FIXED_VAR: u64 = 100_000_000;

/// `Nat.Internal.Linear.Expr`.
#[derive(Clone, PartialEq)]
enum LExpr {
    Num(u64),
    Var(u64),
    Add(Box<LExpr>, Box<LExpr>),
    MulL(u64, Box<LExpr>),
    MulR(Box<LExpr>, u64),
}

/// `Nat.Internal.Linear.Poly`.
type Poly = Vec<(u64, u64)>;

/// `Nat.Internal.Linear.ExprCnstr`.
#[derive(Clone, PartialEq)]
struct LCnstr {
    eq: bool,
    lhs: LExpr,
    rhs: LExpr,
}

impl LExpr {
    fn inc(self) -> LExpr {
        LExpr::Add(Box::new(self), Box::new(LExpr::Num(1)))
    }

    /// `Expr.toPoly`.
    fn to_poly(&self) -> Option<Poly> {
        fn go(coeff: u64, e: &LExpr, out: &mut Poly) -> Option<()> {
            match e {
                LExpr::Num(k) => {
                    if *k != 0 {
                        out.push((coeff.checked_mul(*k)?, FIXED_VAR));
                    }
                }
                LExpr::Var(i) => out.push((coeff, *i)),
                LExpr::Add(a, b) => {
                    go(coeff, a, out)?;
                    go(coeff, b, out)?;
                }
                LExpr::MulL(k, a) | LExpr::MulR(a, k) => {
                    if *k != 0 {
                        go(coeff.checked_mul(*k)?, a, out)?;
                    }
                }
            }
            Some(())
        }
        let mut out = Vec::new();
        go(1, self, &mut out)?;
        Some(out)
    }

    fn apply_perm(&self, perm: &[u64]) -> LExpr {
        match self {
            LExpr::Num(v) => LExpr::Num(*v),
            LExpr::Var(i) => LExpr::Var(perm.get(*i as usize).copied().unwrap_or(*i)),
            LExpr::Add(a, b) => LExpr::Add(Box::new(a.apply_perm(perm)), Box::new(b.apply_perm(perm))),
            LExpr::MulL(k, a) => LExpr::MulL(*k, Box::new(a.apply_perm(perm))),
            LExpr::MulR(a, k) => LExpr::MulR(Box::new(a.apply_perm(perm)), *k),
        }
    }
}

/// `Poly.insert`.
fn poly_insert(k: u64, v: u64, p: &[(u64, u64)]) -> Option<Poly> {
    let mut out = Vec::with_capacity(p.len() + 1);
    for (i, &(k2, v2)) in p.iter().enumerate() {
        if v < v2 {
            out.push((k, v));
            out.extend_from_slice(&p[i..]);
            return Some(out);
        }
        if v == v2 {
            out.push((k.checked_add(k2)?, v2));
            out.extend_from_slice(&p[i + 1..]);
            return Some(out);
        }
        out.push((k2, v2));
    }
    out.push((k, v));
    Some(out)
}

/// `Poly.norm`.
fn poly_norm(p: &[(u64, u64)]) -> Option<Poly> {
    let mut r = Vec::new();
    for &(k, v) in p {
        r = poly_insert(k, v, &r)?;
    }
    Some(r)
}

/// `Poly.cancel`.
fn poly_cancel(p1: &[(u64, u64)], p2: &[(u64, u64)]) -> (Poly, Poly) {
    let (mut r1, mut r2) = (Vec::new(), Vec::new());
    let (mut i, mut j) = (0, 0);
    while i < p1.len() && j < p2.len() {
        let ((k1, v1), (k2, v2)) = (p1[i], p2[j]);
        if v1 < v2 {
            r1.push((k1, v1));
            i += 1;
        } else if v2 < v1 {
            r2.push((k2, v2));
            j += 1;
        } else {
            if k1 < k2 {
                r2.push((k2 - k1, v1));
            } else if k2 < k1 {
                r1.push((k1 - k2, v1));
            }
            i += 1;
            j += 1;
        }
    }
    r1.extend_from_slice(&p1[i..]);
    r2.extend_from_slice(&p2[j..]);
    (r1, r2)
}

fn poly_is_zero(p: &[(u64, u64)]) -> bool {
    p.is_empty()
}

/// `Poly.isNonZero`.
fn poly_is_non_zero(p: &[(u64, u64)]) -> bool {
    for &(k, v) in p {
        if v == FIXED_VAR {
            return k > 0;
        }
    }
    false
}

/// `monomialToExpr`.
fn monomial(k: u64, v: u64) -> LExpr {
    if v == FIXED_VAR {
        LExpr::Num(k)
    } else if k == 1 {
        LExpr::Var(v)
    } else {
        LExpr::MulL(k, Box::new(LExpr::Var(v)))
    }
}

/// `Poly.toExpr`.
fn poly_to_expr(p: &[(u64, u64)]) -> LExpr {
    let Some((&(k, v), rest)) = p.split_first() else { return LExpr::Num(0) };
    let mut e = monomial(k, v);
    for &(k, v) in rest {
        e = LExpr::Add(Box::new(e), Box::new(monomial(k, v)));
    }
    e
}

impl<C: Core> Elab<C> {
    /// Lean's `simpArith` on `Nat` (with `arith := true`): a linear constraint or a linear term (whose parent is
    /// not one, so that the largest is normalized) rewritten to its normal form.
    pub(super) fn simp_arith(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        if !ctx.cfg.arith {
            return Ok(None);
        }
        if self.is_linear_cnstr(e) {
            return Ok(self.simp_nat_cnstr(e)?.map(|(r, h)| Step::Visit(SRes { expr: r, proof: Some(h) })));
        }
        if let Some(ty) = self.linear_term_type(e) {
            if ctx.parent.is_some_and(|p| self.linear_term_type(p).is_some() || self.is_linear_cnstr(p)) {
                return Ok(None);
            }
            if self.is_const_named(ty, "Nat")
                && let Some((r, h)) = self.simp_nat_expr(e)?
            {
                return Ok(Some(Step::Visit(SRes { expr: r, proof: Some(h) })));
            }
        }
        Ok(None)
    }

    fn is_const_named(&self, e: Expr, n: &str) -> bool {
        self.m.st_ref().const_name(e).is_some_and(|c| self.m.st_ref().names.display(c) == n)
    }

    fn arith_head(&self, e: Expr) -> (String, Vec<Expr>) {
        let (f, args) = self.m.st_ref().app_args(e);
        let name = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).unwrap_or_default();
        (name, args.to_vec())
    }

    fn is_supported_type(&self, t: Expr) -> bool {
        self.is_const_named(t, "Nat") || self.is_const_named(t, "Int")
    }

    /// Lean's `isLinearCnstr`.
    fn is_linear_cnstr(&self, e: Expr) -> bool {
        let (h, args) = self.arith_head(e);
        if h == "Not" && args.len() == 1 {
            return self.is_linear_pos_cnstr(args[0]);
        }
        self.is_linear_pos_cnstr(e)
    }
    fn is_linear_pos_cnstr(&self, e: Expr) -> bool {
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("Eq" | "Ne", 3) | ("LE.le" | "LT.lt" | "GT.gt" | "GE.ge", 4) => self.is_supported_type(args[0]),
            _ => false,
        }
    }

    /// Lean's `isLinearTerm?`: the type of a linear term.
    fn linear_term_type(&mut self, e: Expr) -> Option<Expr> {
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("HAdd.hAdd", 6) => self.is_supported_type(args[0]).then_some(args[0]),
            ("HMul.hMul", 6) => ((self.is_numeral(args[4]) || self.is_numeral(args[5])) && self.is_supported_type(args[0])).then_some(args[0]),
            ("HSub.hSub", 6) => self.is_const_named(args[0], "Int").then_some(args[0]),
            ("Neg.neg", 3) => self.is_const_named(args[0], "Int").then_some(args[0]),
            ("Nat.succ", 1) => Some(self.mk_const_app("Nat", &[], &[])),
            _ => None,
        }
    }

    fn is_numeral(&self, e: Expr) -> bool {
        if matches!(self.m.st_ref().get(e), E::Nat(_) | E::BigNat(_)) {
            return true;
        }
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => matches!(self.m.st_ref().get(args[1]), E::Nat(_) | E::BigNat(_)),
            ("Neg.neg", 3) => {
                let (h2, a2) = self.arith_head(args[2]);
                h2 == "OfNat.ofNat" && a2.len() == 3 && matches!(self.m.st_ref().get(a2[1]), E::Nat(_) | E::BigNat(_))
            }
            _ => false,
        }
    }

    /// Whether `i` is the `Nat` instance named `inst` (Lean's `DefEq.isInst…Nat`): structurally, else by
    /// definitional equality at instance transparency.
    fn is_nat_inst(&mut self, i: Expr, inst: Expr) -> bool {
        if i == inst {
            return true;
        }
        let s = self.m.save();
        let r = self.m.with_transparency(crate::meta::Transparency::Instances, |m| m.is_def_eq(i, inst)).unwrap_or(false);
        if !r {
            self.m.restore(s);
        }
        r
    }

    fn nat_inst(&mut self, which: &str) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let zero = crate::level::LevelStore::ZERO;
        match which {
            "add" => self.mk_const_app("instAddNat", &[], &[]),
            "hadd" => {
                let a = self.mk_const_app("instAddNat", &[], &[]);
                self.mk_const_app("instHAdd", &[zero], &[nat, a])
            }
            "mul" => self.mk_const_app("instMulNat", &[], &[]),
            "hmul" => {
                let a = self.mk_const_app("instMulNat", &[], &[]);
                self.mk_const_app("instHMul", &[zero], &[nat, a])
            }
            "le" => self.mk_const_app("instLENat", &[], &[]),
            "lt" => self.mk_const_app("instLTNat", &[], &[]),
            _ => unreachable!(),
        }
    }

    /// `ToLinear.addAsVar`: the atom's index, an equal (up to definitional equality) atom's when there is one.
    fn add_as_var(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        for (i, &a) in atoms.iter().enumerate() {
            if a == e {
                return LExpr::Var(i as u64);
            }
        }
        for (i, &a) in atoms.clone().iter().enumerate() {
            let (ha, _) = self.m.st_ref().app_args(a);
            let (he, _) = self.m.st_ref().app_args(e);
            if ha == he || (self.m.st_ref().const_name(ha).is_some() && self.m.st_ref().const_name(ha) == self.m.st_ref().const_name(he)) {
                let s = self.m.save();
                if self.m.is_def_eq(a, e).unwrap_or(false) {
                    return LExpr::Var(i as u64);
                }
                self.m.restore(s);
            }
        }
        atoms.push(e);
        LExpr::Var((atoms.len() - 1) as u64)
    }

    /// `ToLinear.toLinearExpr`.
    fn to_linear_expr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        match self.m.st_ref().get(e) {
            E::Nat(n) => return LExpr::Num(n),
            E::MData(_, x) => return self.to_linear_expr(x, atoms),
            E::Const(..) if self.is_const_named(e, "Nat.zero") => return LExpr::Num(0),
            E::App(..) | E::MVar(_) => {}
            _ => return self.add_as_var(e, atoms),
        }
        let (h, args) = self.arith_head(e);
        match (h.as_str(), args.len()) {
            ("OfNat.ofNat", 3) => {
                let n = args[1];
                let inst = self.mk_const_app("instOfNatNat", &[], &[n]);
                if self.is_nat_inst(args[2], inst) {
                    return self.to_linear_expr(n, atoms);
                }
                self.add_as_var(e, atoms)
            }
            ("Nat.succ", 1) => self.to_linear_expr(args[0], atoms).inc(),
            ("Nat.add", 2) => LExpr::Add(Box::new(self.to_linear_expr(args[0], atoms)), Box::new(self.to_linear_expr(args[1], atoms))),
            ("Add.add", 4) => {
                let i = self.nat_inst("add");
                if self.is_nat_inst(args[1], i) {
                    return LExpr::Add(Box::new(self.to_linear_expr(args[2], atoms)), Box::new(self.to_linear_expr(args[3], atoms)));
                }
                self.add_as_var(e, atoms)
            }
            ("HAdd.hAdd", 6) => {
                let i = self.nat_inst("hadd");
                if self.is_nat_inst(args[3], i) {
                    return LExpr::Add(Box::new(self.to_linear_expr(args[4], atoms)), Box::new(self.to_linear_expr(args[5], atoms)));
                }
                self.add_as_var(e, atoms)
            }
            ("Nat.mul", 2) => self.linear_mul(e, args[0], args[1], atoms),
            ("Mul.mul", 4) => {
                let i = self.nat_inst("mul");
                if self.is_nat_inst(args[1], i) {
                    return self.linear_mul(e, args[2], args[3], atoms);
                }
                self.add_as_var(e, atoms)
            }
            ("HMul.hMul", 6) => {
                let i = self.nat_inst("hmul");
                if self.is_nat_inst(args[3], i) {
                    return self.linear_mul(e, args[4], args[5], atoms);
                }
                self.add_as_var(e, atoms)
            }
            _ => self.add_as_var(e, atoms),
        }
    }

    fn linear_mul(&mut self, e: Expr, a: Expr, b: Expr, atoms: &mut Vec<Expr>) -> LExpr {
        let small = |v: Option<num_bigint::BigUint>| v.and_then(|v| u64::try_from(v).ok());
        if let Some(k) = small(self.m.eval_nat(a)) {
            return LExpr::MulL(k, Box::new(self.to_linear_expr(b, atoms)));
        }
        if let Some(k) = small(self.m.eval_nat(b)) {
            return LExpr::MulR(Box::new(self.to_linear_expr(a, atoms)), k);
        }
        self.add_as_var(e, atoms)
    }

    /// `ToLinear.toLinearCnstr?`.
    fn to_linear_cnstr(&mut self, e: Expr, atoms: &mut Vec<Expr>) -> Option<LCnstr> {
        let (h, args) = self.arith_head(e);
        let mk = |me: &mut Self, eq: bool, a: Expr, b: Expr, inc: bool, atoms: &mut Vec<Expr>| {
            let l = me.to_linear_expr(a, atoms);
            let r = me.to_linear_expr(b, atoms);
            LCnstr { eq, lhs: if inc { l.inc() } else { l }, rhs: r }
        };
        match (h.as_str(), args.len()) {
            ("Eq", 3) if self.is_const_named(args[0], "Nat") => Some(mk(self, true, args[1], args[2], false, atoms)),
            ("Nat.le", 2) => Some(mk(self, false, args[0], args[1], false, atoms)),
            ("Nat.lt", 2) => Some(mk(self, false, args[0], args[1], true, atoms)),
            ("LE.le", 4) => {
                let i = self.nat_inst("le");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[2], args[3], false, atoms))
            }
            ("LT.lt", 4) => {
                let i = self.nat_inst("lt");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[2], args[3], true, atoms))
            }
            ("GE.ge", 4) => {
                let i = self.nat_inst("le");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[3], args[2], false, atoms))
            }
            ("GT.gt", 4) => {
                let i = self.nat_inst("lt");
                self.is_nat_inst(args[1], i).then(|| mk(self, false, args[3], args[2], true, atoms))
            }
            _ => None,
        }
    }

    /// Lean's `sortExprs`: the atoms in `Expr.lt` order and the permutation from old to new indices.
    fn sort_atoms(&mut self, atoms: Vec<Expr>) -> (Vec<Expr>, Vec<u64>) {
        let mut idx: Vec<usize> = (0..atoms.len()).collect();
        idx.sort_by(|&i, &j| {
            if self.ac_expr_lt_pub(atoms[i], atoms[j]) {
                std::cmp::Ordering::Less
            } else if self.ac_expr_lt_pub(atoms[j], atoms[i]) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let mut perm = vec![0u64; atoms.len()];
        for (new, &old) in idx.iter().enumerate() {
            perm[old] = new as u64;
        }
        (idx.iter().map(|&i| atoms[i]).collect(), perm)
    }

    fn raw_nat(&mut self, k: u64) -> Expr {
        self.m.st().nat_lit(k)
    }

    /// `LinearExpr.toExpr`: the reflected `Nat.Internal.Linear.Expr`.
    fn lexpr_to_expr(&mut self, e: &LExpr) -> Expr {
        match e {
            LExpr::Num(v) => {
                let v = self.raw_nat(*v);
                self.mk_const_app("Nat.Internal.Linear.Expr.num", &[], &[v])
            }
            LExpr::Var(i) => {
                let i = self.raw_nat(*i);
                self.mk_const_app("Nat.Internal.Linear.Expr.var", &[], &[i])
            }
            LExpr::Add(a, b) => {
                let (a, b) = (self.lexpr_to_expr(a), self.lexpr_to_expr(b));
                self.mk_const_app("Nat.Internal.Linear.Expr.add", &[], &[a, b])
            }
            LExpr::MulL(k, a) => {
                let (k, a) = (self.raw_nat(*k), self.lexpr_to_expr(a));
                self.mk_const_app("Nat.Internal.Linear.Expr.mulL", &[], &[k, a])
            }
            LExpr::MulR(a, k) => {
                let (a, k) = (self.lexpr_to_expr(a), self.raw_nat(*k));
                self.mk_const_app("Nat.Internal.Linear.Expr.mulR", &[], &[a, k])
            }
        }
    }

    fn lcnstr_to_expr(&mut self, c: &LCnstr) -> Expr {
        let b = self.mk_const_app(if c.eq { "Bool.true" } else { "Bool.false" }, &[], &[]);
        let (l, r) = (self.lexpr_to_expr(&c.lhs), self.lexpr_to_expr(&c.rhs));
        self.mk_const_app("Nat.Internal.Linear.ExprCnstr.mk", &[], &[b, l, r])
    }

    /// `LinearExpr.toArith`: the term over the atoms (`mkNatAdd`, `mkNatMul`, raw literals).
    fn lexpr_to_arith(&mut self, atoms: &[Expr], e: &LExpr) -> Expr {
        match e {
            LExpr::Num(v) => self.mk_nat_lit_pub(*v),
            LExpr::Var(i) => atoms[*i as usize],
            LExpr::Add(a, b) => {
                let (a, b) = (self.lexpr_to_arith(atoms, a), self.lexpr_to_arith(atoms, b));
                self.mk_nat_op("HAdd.hAdd", "hadd", a, b)
            }
            LExpr::MulL(k, a) => {
                let (k, a) = (self.mk_nat_lit_pub(*k), self.lexpr_to_arith(atoms, a));
                self.mk_nat_op("HMul.hMul", "hmul", k, a)
            }
            LExpr::MulR(a, k) => {
                let (a, k) = (self.lexpr_to_arith(atoms, a), self.mk_nat_lit_pub(*k));
                self.mk_nat_op("HMul.hMul", "hmul", a, k)
            }
        }
    }

    /// Lean's `mkNatLit`: `OfNat.ofNat Nat n (instOfNatNat n)`.
    fn mk_nat_lit_pub(&mut self, n: u64) -> Expr {
        self.mk_nat_lit(n)
    }

    fn mk_nat_op(&mut self, op: &str, inst: &str, a: Expr, b: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.nat_inst(inst);
        self.mk_const_app(op, &[crate::level::LevelStore::ZERO, crate::level::LevelStore::ZERO, crate::level::LevelStore::ZERO], &[nat, nat, nat, i, a, b])
    }

    fn lcnstr_to_arith(&mut self, atoms: &[Expr], c: &LCnstr) -> Expr {
        let (l, r) = (self.lexpr_to_arith(atoms, &c.lhs), self.lexpr_to_arith(atoms, &c.rhs));
        let nat = self.mk_const_app("Nat", &[], &[]);
        if c.eq {
            let one = self.m.st().lv.one();
            self.mk_const_app("Eq", &[one], &[nat, l, r])
        } else {
            let i = self.nat_inst("le");
            self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[nat, i, l, r])
        }
    }

    /// Lean's `toContextExpr`: the atoms as a balanced `Lean.RArray Nat`.
    fn context_expr(&mut self, atoms: &[Expr]) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        if atoms.is_empty() {
            let z = self.raw_nat(0);
            return self.mk_const_app("Lean.RArray.leaf", &[crate::level::LevelStore::ZERO], &[nat, z]);
        }
        self.rarray(atoms, 0, atoms.len(), nat)
    }
    fn rarray(&mut self, xs: &[Expr], lb: usize, ub: usize, ty: Expr) -> Expr {
        if lb + 1 == ub {
            return self.mk_const_app("Lean.RArray.leaf", &[crate::level::LevelStore::ZERO], &[ty, xs[lb]]);
        }
        let mid = (lb + ub) / 2;
        let (l, r) = (self.rarray(xs, lb, mid, ty), self.rarray(xs, mid, ub, ty));
        let p = self.raw_nat(mid as u64);
        self.mk_const_app("Lean.RArray.branch", &[crate::level::LevelStore::ZERO], &[ty, p, l, r])
    }

    /// `eagerReflBoolTrue`.
    fn eager_refl_true(&mut self) -> Expr {
        let one = self.m.st().lv.one();
        let b = self.mk_const_app("Bool", &[], &[]);
        let t = self.mk_const_app("Bool.true", &[], &[]);
        let eq = self.mk_const_app("Eq", &[one], &[b, t, t]);
        let rfl = self.mk_const_app("Eq.refl", &[one], &[b, t]);
        self.mk_const_app("eagerReduce", &[crate::level::LevelStore::ZERO], &[eq, rfl])
    }

    /// `mkExpectedPropHint p (lhs = rhs)` with `lhs = rhs` an equation of propositions.
    fn prop_hint(&mut self, p: Expr, lhs: Expr, rhs: Expr) -> Expr {
        let one = self.m.st().lv.one();
        let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
        let eq = self.mk_const_app("Eq", &[one], &[prop, lhs, rhs]);
        self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, p])
    }

    /// Lean's `Nat.simpCnstrPos?`.
    fn simp_nat_cnstr_pos(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let Some(c) = self.to_linear_cnstr(e, &mut atoms) else { return Ok(None) };
        let (atoms, c) = if atoms.len() <= 1 {
            (atoms, c)
        } else {
            let (atoms, perm) = self.sort_atoms(atoms);
            (atoms, LCnstr { eq: c.eq, lhs: c.lhs.apply_perm(&perm), rhs: c.rhs.apply_perm(&perm) })
        };
        let lhs = self.lcnstr_to_arith(&atoms, &c);
        let (Some(pl), Some(pr)) = (c.lhs.to_poly(), c.rhs.to_poly()) else { return Ok(None) };
        let (Some(nl), Some(nr)) = (poly_norm(&pl), poly_norm(&pr)) else { return Ok(None) };
        let (l2, r2) = poly_cancel(&nl, &nr);
        let unsat = if c.eq { (poly_is_zero(&l2) && poly_is_non_zero(&r2)) || (poly_is_non_zero(&l2) && poly_is_zero(&r2)) } else { poly_is_non_zero(&l2) && poly_is_zero(&r2) };
        let valid = if c.eq { poly_is_zero(&l2) && poly_is_zero(&r2) } else { poly_is_zero(&l2) };
        let cx = self.context_expr(&atoms);
        let ce = self.lcnstr_to_expr(&c);
        let refl = self.eager_refl_true();
        if unsat || valid {
            let (r, thm) = if unsat { ("False", "Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat") } else { ("True", "Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid") };
            let r = self.mk_const_app(r, &[], &[]);
            let p = self.mk_const_app(thm, &[], &[cx, ce, refl]);
            let h = self.prop_hint(p, lhs, r);
            return Ok(Some((r, h)));
        }
        let c2 = LCnstr { eq: c.eq, lhs: poly_to_expr(&l2), rhs: poly_to_expr(&r2) };
        let r = self.lcnstr_to_arith(&atoms, &c2);
        if r == lhs {
            return Ok(None);
        }
        let ce2 = self.lcnstr_to_expr(&c2);
        let p = self.mk_const_app("Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq", &[], &[cx, ce, ce2, refl]);
        let h = self.prop_hint(p, lhs, r);
        Ok(Some((r, h)))
    }

    /// Lean's `Nat.simpCnstr?`: a negated constraint first turned into a positive one.
    fn simp_nat_cnstr(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let (h, args) = self.arith_head(e);
        if h != "Not" || args.len() != 1 {
            return self.simp_nat_cnstr_pos(e);
        }
        let (h2, a) = self.arith_head(args[0]);
        if a.len() != 4 || !self.is_const_named(a[0], "Nat") {
            return Ok(None);
        }
        let one = self.mk_nat_lit_pub(1);
        let (x, y) = (a[2], a[3]);
        let (e_new, thm) = match h2.as_str() {
            "LE.le" => {
                let s = self.nat_add_pub(y, one);
                (self.nat_le(s, x), "Nat.not_le_eq")
            }
            "GE.ge" => {
                let s = self.nat_add_pub(x, one);
                (self.nat_le(s, y), "Nat.not_ge_eq")
            }
            "LT.lt" => (self.nat_le(y, x), "Nat.not_lt_eq"),
            "GT.gt" => (self.nat_le(x, y), "Nat.not_gt_eq"),
            _ => return Ok(None),
        };
        let h1 = self.mk_const_app(thm, &[], &[x, y]);
        match self.simp_nat_cnstr_pos(e_new)? {
            None => Ok(Some((e_new, h1))),
            Some((e2, h2)) => {
                let one = self.m.st().lv.one();
                let prop = self.m.st().sort(crate::level::LevelStore::ZERO);
                let h = self.mk_const_app("Eq.trans", &[one], &[prop, e, e_new, e2, h1, h2]);
                Ok(Some((e2, h)))
            }
        }
    }

    fn nat_le(&mut self, a: Expr, b: Expr) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let i = self.nat_inst("le");
        self.mk_const_app("LE.le", &[crate::level::LevelStore::ZERO], &[nat, i, a, b])
    }
    fn nat_add_pub(&mut self, a: Expr, b: Expr) -> Expr {
        self.mk_nat_op("HAdd.hAdd", "hadd", a, b)
    }

    /// Lean's `Nat.simpExpr?`.
    fn simp_nat_expr(&mut self, input: Expr) -> R<Option<(Expr, Expr)>> {
        let mut atoms = Vec::new();
        let e = self.to_linear_expr(input, &mut atoms);
        let (atoms, e) = if atoms.len() == 1 {
            (atoms, e)
        } else {
            let (atoms, perm) = self.sort_atoms(atoms);
            (atoms, e.apply_perm(&perm))
        };
        let Some(p) = e.to_poly() else { return Ok(None) };
        let Some(p2) = poly_norm(&p) else { return Ok(None) };
        let e2 = poly_to_expr(&p2);
        if e2 == e {
            return Ok(None);
        }
        let cx = self.context_expr(&atoms);
        let (le, le2) = (self.lexpr_to_expr(&e), self.lexpr_to_expr(&e2));
        let refl = self.eager_refl_true();
        let p = self.mk_const_app("Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq", &[], &[cx, le, le2, refl]);
        let l = self.lexpr_to_arith(&atoms, &e);
        let r = self.lexpr_to_arith(&atoms, &e2);
        let nat = self.mk_const_app("Nat", &[], &[]);
        let one = self.m.st().lv.one();
        let eq = self.mk_const_app("Eq", &[one], &[nat, l, r]);
        let h = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[eq, p]);
        Ok(Some((r, h)))
    }
}
