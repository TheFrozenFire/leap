//! Lean's key for the `Meta.Config` flags relevant to definitional equality and weak-head reduction.
use super::*;

fn key_in<C: Core>(_: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    // Config's twenty scalar fields, in declaration order; single-field structures have their field's ABI.
    const SHIFTS: [u8; 20] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 17, 16, 12, 13, 19, 14, 15, 22, 21, 23];
    let bytes = unsafe { std::slice::from_raw_parts(ctor_scalar(a[0] as O, 0, 0), SHIFTS.len()) };
    Ok(bytes.iter().zip(SHIFTS).fold(0, |key, (&value, shift)| key | (value as u64) << shift))
}

lean_rt::prim! {
    /// `Config.toKey (c : @&)`.
    fn key[C: Core](rt: MetaHost<C>, c: Ref) -> u64 {
        key_in(rt, &[c.raw() as u64])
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
                            assert_eq!(key_in(rt, &[config as u64]).unwrap(), expected);
                            dec(config);
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
