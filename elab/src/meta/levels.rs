//! Universe level unification (Lean's `LevelDefEq.lean`).
use super::{Meta, R};
use crate::level::{LNode, Level};

#[derive(PartialEq, Eq, Clone, Copy)]
enum LB {
    True,
    False,
    Undef,
}

fn lb(b: bool) -> LB {
    if b { LB::True } else { LB::False }
}

impl Meta {
    fn level_occurs(&self, m: Level, l: Level) -> bool {
        if m == l {
            return true;
        }
        match self.st.lv.get(l) {
            LNode::Succ(a) => self.level_occurs(m, a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.level_occurs(m, a) || self.level_occurs(m, b),
            _ => false,
        }
    }
    fn strict_occurs_max(&self, m: Level, l: Level) -> bool {
        fn visit(me: &Meta, m: Level, l: Level) -> bool {
            match me.st.lv.get(l) {
                LNode::Max(a, b) => visit(me, m, a) || visit(me, m, b),
                _ => l != m && me.level_occurs(m, l),
            }
        }
        match self.st.lv.get(l) {
            LNode::Max(a, b) => visit(self, m, a) || visit(self, m, b),
            _ => false,
        }
    }
    fn max_args_diff(&mut self, m: u32, l: Level, acc: Level) -> Level {
        match self.st.lv.get(l) {
            LNode::Max(a, b) => {
                let acc = self.max_args_diff(m, a, acc);
                self.max_args_diff(m, b, acc)
            }
            LNode::MVar(i) if i == m => acc,
            _ => self.st.lv.max(acc, l),
        }
    }
    /// `dec l`, assigning a metavariable `?m := ?n + 1` if needed.
    pub fn dec_level(&mut self, l: Level) -> Option<Level> {
        let s = self.save();
        let r = self.dec_aux(l, true);
        if r.is_none() {
            self.restore(s);
        }
        r
    }
    fn dec_aux(&mut self, l: Level, can_assign: bool) -> Option<Level> {
        match self.st.lv.get(l) {
            LNode::Zero | LNode::Param(_) => None,
            LNode::MVar(m) => match self.lassignment(m) {
                Some(v) => self.dec_aux(v, can_assign),
                None => {
                    if !self.is_lassignable(m) || !can_assign {
                        return None;
                    }
                    let u = self.new_lmvar();
                    let su = self.st.lv.succ(u);
                    self.lassign_set(m, su);
                    Some(u)
                }
            },
            LNode::Succ(a) => Some(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                let a = self.dec_aux(a, false)?;
                let b = self.dec_aux(b, false)?;
                Some(self.st.lv.max(a, b))
            }
        }
    }
    /// Lean's `solve`.
    fn lsolve(&mut self, u: Level, v: Level) -> R<LB> {
        Ok(match (self.st.lv.get(u), self.st.lv.get(v)) {
            (LNode::MVar(m), _) => {
                if !self.is_lassignable(m) {
                    return Ok(LB::Undef);
                }
                if let LNode::MVar(m2) = self.st.lv.get(v)
                    && self.lmvars[m2 as usize].depth > self.lmvars[m as usize].depth
                {
                    self.lassign_set(m2, u);
                    return Ok(LB::True);
                }
                if !self.level_occurs(u, v) {
                    self.lassign_set(m, v);
                    return Ok(LB::True);
                }
                if matches!(self.st.lv.get(v), LNode::Max(..)) && !self.strict_occurs_max(u, v) {
                    let n = self.new_lmvar();
                    let v2 = self.max_args_diff(m, v, n);
                    self.lassign_set(m, v2);
                    return Ok(LB::True);
                }
                LB::Undef
            }
            (_, LNode::MVar(_)) => LB::Undef,
            (LNode::Zero, LNode::Max(a, b)) => {
                let z = Level(0);
                lb(self.is_level_defeq(z, a)? && self.is_level_defeq(z, b)?)
            }
            (LNode::Zero, LNode::IMax(_, b)) => lb(self.is_level_defeq(Level(0), b)?),
            (LNode::Zero, LNode::Succ(_)) => LB::False,
            (LNode::Succ(a), _) => {
                if matches!(self.st.lv.get(v), LNode::Param(_)) {
                    return Ok(LB::False);
                }
                if matches!(self.st.lv.get(a), LNode::MVar(_)) && self.level_occurs(a, v) {
                    return Ok(LB::Undef);
                }
                match self.dec_level(v) {
                    Some(v2) => lb(self.is_level_defeq(a, v2)?),
                    None => LB::Undef,
                }
            }
            _ => {
                if self.cfg.univ_approx && (self.try_approx_self_max(u, v) || self.try_approx_max_max(u, v)) {
                    return Ok(LB::True);
                }
                LB::Undef
            }
        })
    }
    /// Lean's `tryApproxSelfMax`: `u =?= max u ?m` as `?m := u` (the first pattern that fits decides).
    fn try_approx_self_max(&mut self, u: Level, v: Level) -> bool {
        let LNode::Max(v1, v2) = self.st.lv.get(v) else { return false };
        let (other, m) = match (self.st.lv.get(v2), self.st.lv.get(v1)) {
            (LNode::MVar(m), _) => (v1, m),
            (_, LNode::MVar(m)) => (v2, m),
            _ => return false,
        };
        if u != other {
            return false;
        }
        self.lassign_set(m, u);
        true
    }
    /// Lean's `tryApproxMaxMax`: `max u₁ u₂ =?= max u₁ ?w` as `?w := u₂` (the first pattern that fits decides).
    fn try_approx_max_max(&mut self, u: Level, v: Level) -> bool {
        let LNode::Max(u1, u2) = self.st.lv.get(u) else { return false };
        let LNode::Max(v1, v2) = self.st.lv.get(v) else { return false };
        let (other, m) = match (self.st.lv.get(v2), self.st.lv.get(v1)) {
            (LNode::MVar(m), _) => (v1, m),
            (_, LNode::MVar(m)) => (v2, m),
            _ => return false,
        };
        if u1 == other {
            self.lassign_set(m, u2);
        } else if u2 == other {
            self.lassign_set(m, u1);
        } else {
            return false;
        }
        true
    }
    fn has_assignable_lmvar(&self, l: Level) -> bool {
        if !self.st.lv.has_mvar(l) {
            return false;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => self.is_lassignable(m),
            LNode::Succ(a) => self.has_assignable_lmvar(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.has_assignable_lmvar(a) || self.has_assignable_lmvar(b),
            _ => false,
        }
    }
    /// Lean's `isLevelDefEqAuxImpl`. With `isDefEqStuckEx`, a constraint on a metavariable that cannot be assigned
    /// here is stuck.
    pub fn is_level_defeq(&mut self, lhs: Level, rhs: Level) -> R<bool> {
        if lhs == rhs {
            return Ok(true);
        }
        if let (LNode::Succ(a), LNode::Succ(b)) = (self.st.lv.get(lhs), self.st.lv.get(rhs)) {
            return self.is_level_defeq(a, b);
        }
        let (lb, lk) = self.st.lv.offset(lhs);
        let (rb, rk) = self.st.lv.offset(rhs);
        if lb == rb {
            return Ok(lk == rk);
        }
        let l2 = self.normalize_level(lhs);
        let r2 = self.normalize_level(rhs);
        if l2 != lhs || r2 != rhs {
            return self.is_level_defeq(l2, r2);
        }
        match self.lsolve(lhs, rhs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.lsolve(rhs, lhs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        if !self.has_assignable_lmvar(lhs) && !self.has_assignable_lmvar(rhs) {
            let is_mvar = |me: &Self, l: Level| matches!(me.st.lv.get(l), LNode::MVar(_));
            if self.cfg.stuck_ex && (is_mvar(self, lhs) || is_mvar(self, rhs)) {
                return Err(crate::meta::Ex::Stuck);
            }
            return Ok(false);
        }
        self.add_postponed(lhs, rhs);
        Ok(true)
    }
    pub fn is_levels_defeq(&mut self, us: &[Level], vs: &[Level]) -> R<bool> {
        if us.len() != vs.len() {
            return Ok(false);
        }
        for (&u, &v) in us.iter().zip(vs) {
            if !self.is_level_defeq(u, v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Retry postponed level constraints; with `may_postpone`, constraints
    /// still stuck stay postponed, otherwise they fail.
    pub fn process_postponed(&mut self, may_postpone: bool) -> R<bool> {
        loop {
            let ps = self.take_postponed();
            if ps.is_empty() {
                return Ok(true);
            }
            let n = ps.len();
            for p in ps {
                let start = self.postponed.len();
                if !self.is_level_defeq(p.lhs, p.rhs)? {
                    return Ok(false);
                }
                if let Some(origin) = p.origin {
                    for entry in &mut self.postponed[start..] {
                        entry.origin = Some(origin.clone());
                    }
                }
            }
            if self.postponed.len() >= n {
                // No progress.
                if may_postpone {
                    return Ok(true);
                }
                // Lean tries to solve `?u =?= max ...` by approximations
                // only with `univApprox`; report failure.
                return Ok(false);
            }
        }
    }
}
