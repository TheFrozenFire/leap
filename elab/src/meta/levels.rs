//! Universe level unification (Lean's `LevelDefEq.lean`).
use super::Meta;
use crate::level::{LNode, Level};

#[derive(PartialEq, Eq, Clone, Copy)]
enum LB {
    True,
    False,
    Undef,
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
            // Lean's `decAux?`: a `max` decrements both sides as the caller may, an `imax` without assigning.
            LNode::Max(a, b) => {
                let a = self.dec_aux(a, can_assign)?;
                let b = self.dec_aux(b, can_assign)?;
                Some(self.st.lv.max(a, b))
            }
            LNode::IMax(a, b) => {
                let a = self.dec_aux(a, false)?;
                let b = self.dec_aux(b, false)?;
                Some(self.st.lv.max(a, b))
            }
        }
    }
    fn lsolve(&mut self, u: Level, v: Level) -> LB {
        match (self.st.lv.get(u), self.st.lv.get(v)) {
            (LNode::MVar(m), _) => {
                if !self.is_lassignable(m) {
                    return LB::Undef;
                }
                if let LNode::MVar(m2) = self.st.lv.get(v)
                    && self.lmvars[m2 as usize].depth > self.lmvars[m as usize].depth
                {
                    self.lassign_set(m2, u);
                    return LB::True;
                }
                if !self.level_occurs(u, v) {
                    self.lassign_set(m, v);
                    return LB::True;
                }
                if matches!(self.st.lv.get(v), LNode::Max(..)) && !self.strict_occurs_max(u, v) {
                    let n = self.new_lmvar();
                    let v2 = self.max_args_diff(m, v, n);
                    self.lassign_set(m, v2);
                    return LB::True;
                }
                LB::Undef
            }
            (_, LNode::MVar(_)) => LB::Undef,
            (LNode::Zero, LNode::Max(a, b)) => {
                let z = Level(0);
                if self.is_level_defeq(z, a) && self.is_level_defeq(z, b) { LB::True } else { LB::False }
            }
            (LNode::Zero, LNode::IMax(_, b)) => {
                if self.is_level_defeq(Level(0), b) {
                    LB::True
                } else {
                    LB::False
                }
            }
            (LNode::Zero, LNode::Succ(_)) => LB::False,
            (LNode::Succ(a), _) => {
                if matches!(self.st.lv.get(v), LNode::Param(_)) {
                    return LB::False;
                }
                if matches!(self.st.lv.get(a), LNode::MVar(_)) && self.level_occurs(a, v) {
                    return LB::Undef;
                }
                match self.dec_level(v) {
                    Some(v2) => {
                        if self.is_level_defeq(a, v2) {
                            LB::True
                        } else {
                            LB::False
                        }
                    }
                    None => LB::Undef,
                }
            }
            _ => {
                // univApprox: `u =?= max u ?m` and `max u₁ u₂ =?= max u₁ ?w`.
                if self.cfg.univ_approx && let LNode::Max(v1, v2) = self.st.lv.get(v) {
                    for (vp, mv) in [(v1, v2), (v2, v1)] {
                        if let LNode::MVar(m) = self.st.lv.get(mv)
                            && self.is_lassignable(m)
                        {
                            if u == vp {
                                self.lassign_set(m, u);
                                return LB::True;
                            }
                            if let LNode::Max(u1, u2) = self.st.lv.get(u) {
                                if u1 == vp {
                                    self.lassign_set(m, u2);
                                    return LB::True;
                                }
                                if u2 == vp {
                                    self.lassign_set(m, u1);
                                    return LB::True;
                                }
                            }
                        }
                    }
                }
                LB::Undef
            }
        }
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
    pub fn is_level_defeq(&mut self, lhs: Level, rhs: Level) -> bool {
        if lhs == rhs {
            return true;
        }
        if let (LNode::Succ(a), LNode::Succ(b)) = (self.st.lv.get(lhs), self.st.lv.get(rhs)) {
            return self.is_level_defeq(a, b);
        }
        let (lb, lk) = self.st.lv.offset(lhs);
        let (rb, rk) = self.st.lv.offset(rhs);
        if lb == rb {
            return lk == rk;
        }
        let l2 = self.normalize_level(lhs);
        let r2 = self.normalize_level(rhs);
        if l2 != lhs || r2 != rhs {
            return self.is_level_defeq(l2, r2);
        }
        match self.lsolve(lhs, rhs) {
            LB::True => return true,
            LB::False => return false,
            LB::Undef => {}
        }
        match self.lsolve(rhs, lhs) {
            LB::True => return true,
            LB::False => return false,
            LB::Undef => {}
        }
        if !self.has_assignable_lmvar(lhs) && !self.has_assignable_lmvar(rhs) {
            return false;
        }
        self.add_postponed(lhs, rhs);
        true
    }
    pub fn is_levels_defeq(&mut self, us: &[Level], vs: &[Level]) -> bool {
        us.len() == vs.len() && us.iter().zip(vs).all(|(&u, &v)| self.is_level_defeq(u, v))
    }
    /// Retry postponed level constraints; with `may_postpone`, constraints
    /// still stuck stay postponed, otherwise they fail.
    pub fn process_postponed(&mut self, may_postpone: bool) -> bool {
        loop {
            let ps = self.take_postponed();
            if ps.is_empty() {
                return true;
            }
            let n = ps.len();
            for p in ps {
                if !self.is_level_defeq(p.lhs, p.rhs) {
                    return false;
                }
            }
            if self.postponed.len() >= n {
                // No progress.
                if may_postpone {
                    return true;
                }
                // Lean tries to solve `?u =?= max ...` by approximations
                // only with `univApprox`; report failure.
                return false;
            }
        }
    }
}
