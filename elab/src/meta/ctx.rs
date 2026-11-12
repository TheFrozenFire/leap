use super::Ctx;
use std::cell::Cell;

const BITS: u32 = 14;

/// Membership in immutable context nodes, discarded when their declaration ends.
pub(super) struct Membership {
    entries: Box<[Cell<(u64, u32)>; 1 << BITS]>,
    epoch: u32,
}

impl Default for Membership {
    fn default() -> Self {
        Self { entries: vec![Cell::new((0, 0)); 1 << BITS].into_boxed_slice().try_into().unwrap(), epoch: 2 }
    }
}

impl Membership {
    fn key(c: Ctx, x: u32) -> u64 {
        c.0 as u64 | (x as u64) << 32
    }

    fn slot(key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - BITS)) as usize
    }

    pub(super) fn get(&self, c: Ctx, x: u32) -> Option<bool> {
        let key = Self::key(c, x);
        let (k, tag) = self.entries[Self::slot(key)].get();
        (k == key && tag & !1 == self.epoch).then_some(tag & 1 != 0)
    }

    pub(super) fn put(&self, c: Ctx, x: u32, value: bool) {
        let key = Self::key(c, x);
        self.entries[Self::slot(key)].set((key, self.epoch | value as u32));
    }

    pub(super) fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(2);
        if self.epoch == 0 {
            self.entries.fill(Cell::new((0, 0)));
            self.epoch = 2;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::BI;
    use crate::meta::Meta;
    use crate::name::Name;

    #[test]
    fn membership_distinguishes_erased_and_branched_contexts_and_reset() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let prop = m.st.prop();
        let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let ca = m.lctx;
        let b = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let cb = m.lctx;
        let (a, b) = (m.fvar_id(a), m.fvar_id(b));
        let erased = m.ctx_erase(cb, &[a]);
        for _ in 0..2 {
            assert!(m.ctx_contains(cb, a));
            assert!(m.ctx_contains(cb, b));
            assert!(!m.ctx_contains(ca, b));
            assert!(!m.ctx_contains(erased, a));
            assert!(m.ctx_contains(erased, b));
        }
        m.clear_ctx_membership();
        assert!(m.ctx_contains(cb, a));
        m.reset();
        let prop = m.st.prop();
        let x = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let x = m.fvar_id(x);
        assert!(m.ctx_contains(m.lctx, x));
        assert!(!m.ctx_contains(Ctx(0), x));
        m.lctx = Ctx(0);
        let y = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        assert_eq!(m.lctx, cb);
        assert!(!m.ctx_contains(m.lctx, x));
        assert!(m.ctx_contains(m.lctx, m.fvar_id(y)));
    }

    #[test]
    fn membership_epoch_wrap_cannot_reuse_entries() {
        let mut m = Membership::default();
        m.epoch = u32::MAX - 1;
        m.put(Ctx(1), 2, false);
        assert_eq!(m.get(Ctx(1), 2), Some(false));
        m.clear();
        assert_eq!(m.get(Ctx(1), 2), None);
    }
}
