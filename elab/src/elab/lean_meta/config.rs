//! Lean's key for the `Meta.Config` flags relevant to definitional equality and weak-head reduction.
use super::*;
use lean_rt::views::MetaConfig;

fn key_in(c: Ref<MetaConfig>) -> u64 {
    // Config's twenty fields, in declaration order.
    const SHIFTS: [u8; 20] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 17, 16, 12, 13, 19, 14, 15, 22, 21, 23];
    let values = [
        u64::from(c.fo_approx()),
        u64::from(c.ctx_approx()),
        u64::from(c.quasi_pattern_approx()),
        u64::from(c.const_approx()),
        u64::from(c.is_def_eq_stuck_ex()),
        u64::from(c.unification_hints()),
        u64::from(c.proof_irrelevance()),
        u64::from(c.assign_synthetic_opaque()),
        u64::from(c.offset_cnstrs()),
        u64::from(c.transparency()),
        u64::from(c.eta_struct()),
        u64::from(c.univ_approx()),
        u64::from(c.iota()),
        u64::from(c.beta()),
        u64::from(c.proj()),
        u64::from(c.zeta()),
        u64::from(c.zeta_delta()),
        u64::from(c.zeta_unused()),
        u64::from(c.zeta_have()),
        u64::from(c.can_unfold_predicate_config() != 0),
    ];
    values.into_iter().zip(SHIFTS).fold(0, |key, (value, shift)| key | value << shift)
}

lean_rt::prim! {
    /// `Config.toKey (c : @&)`.
    fn key[C: Core](rt: MetaHost<C>, c: Ref<MetaConfig>) -> u64 {
        Ok(key_in(c))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("_private.Lean.Meta.Basic.0.Lean.Meta.Config.toKey", key::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn configuration_keys_match_lean_for_all_modes_and_flag_bits() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = fun(rt, "_private.Lean.Meta.Basic.0.Lean.Meta.Config.toKey");
            for transparency in 0..6 {
                for eta in 0..3 {
                    for proj in 0..4 {
                        for pattern in 0..=20 {
                            let config = unsafe { alloc_ctor(0, 0, 20) };
                            let bytes = unsafe { std::slice::from_raw_parts_mut(ctor_scalar(config, 0, 0), 20) };
                            for (i, value) in bytes.iter_mut().enumerate() {
                                *value = u8::from(pattern == 20 || i == pattern);
                            }
                            bytes[9] = transparency; bytes[10] = eta; bytes[14] = proj;
                            let expected = rt.call_ir(f, &[config as u64]).unwrap();
                            assert_eq!(key_in(unsafe { Ref::from_raw(config).cast() }), expected);
                            dec(config);
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
