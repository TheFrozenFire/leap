use crate::term::{Level, Name, Terms, Univ};
use std::collections::BTreeMap;
type Polynomial = BTreeMap<Option<Name>, u32>;
fn merge(mut a: Polynomial, b: Polynomial) -> Polynomial {
    for (k, v) in b {
        a.entry(k).and_modify(|x| *x = (*x).max(v)).or_insert(v);
    }
    a
}
impl Terms {
    fn polynomial(&self, l: Level, choices: &BTreeMap<Name, bool>) -> Result<Polynomial, Name> {
        let mut p = BTreeMap::new();
        match self.levels[l as usize] {
            Univ::Zero => {
                p.insert(None, 0);
            }
            Univ::Param(n) => match choices.get(&n) {
                Some(false) => {
                    p.insert(None, 0);
                }
                Some(true) => {
                    p.insert(Some(n), 1);
                    p.insert(None, 1);
                }
                None => {
                    p.insert(Some(n), 0);
                    p.insert(None, 0);
                }
            },
            Univ::Succ(a) => {
                p = self.polynomial(a, choices)?;
                for v in p.values_mut() {
                    *v += 1;
                }
            }
            Univ::Max(a, b) => {
                p = merge(self.polynomial(a, choices)?, self.polynomial(b, choices)?)
            }
            Univ::IMax(a, b) => {
                let rhs = self.polynomial(b, choices)?;
                if rhs.values().any(|&v| v > 0) {
                    p = merge(self.polynomial(a, choices)?, rhs);
                } else if let Some(n) = rhs.keys().flatten().next() {
                    return Err(*n);
                } else {
                    p.insert(None, 0);
                }
            }
        }
        Ok(p)
    }
    pub fn level_le(&self, a: Level, b: Level) -> bool {
        fn compare(t: &Terms, a: Level, b: Level, c: &mut BTreeMap<Name, bool>) -> bool {
            match (t.polynomial(a, c), t.polynomial(b, c)) {
                (Ok(a), Ok(b)) => a.iter().all(|(k, &v)| match k {
                    None => b.values().any(|&w| v <= w),
                    Some(_) => b.get(k).is_some_and(|&w| v <= w),
                }),
                (Err(n), _) | (_, Err(n)) => {
                    c.insert(n, false);
                    let zero = compare(t, a, b, c);
                    c.insert(n, true);
                    let pos = zero && compare(t, a, b, c);
                    c.remove(&n);
                    pos
                }
            }
        }
        a == b || compare(self, a, b, &mut BTreeMap::new())
    }
    pub fn level_eq(&self, a: Level, b: Level) -> bool {
        a == b || (self.level_le(a, b) && self.level_le(b, a))
    }
    pub fn level_allowed(&self, l: Level, params: &[Name]) -> bool {
        match self.levels[l as usize] {
            Univ::Zero => true,
            Univ::Param(n) => params.contains(&n),
            Univ::Succ(a) => self.level_allowed(a, params),
            Univ::Max(a, b) | Univ::IMax(a, b) => {
                self.level_allowed(a, params) && self.level_allowed(b, params)
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn conditional_universes() {
        let mut t = Terms::new();
        let u = t.level(Univ::Param(1));
        let v = t.level(Univ::Param(2));
        let one = t.succ(0);
        let x = t.imax(u, v);
        assert!(!t.level_eq(x, u));
        let a = t.imax(one, u);
        assert!(t.level_eq(a, u));
        let su = t.succ(u);
        let b = t.imax(v, su);
        let c = t.max(v, su);
        assert!(t.level_eq(b, c));
        let z = t.imax(u, 0);
        assert!(t.level_eq(z, 0));
        assert!(!t.level_le(one, u));
        assert!(t.level_le(u, su));
    }
}
