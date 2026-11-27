use super::super::*;
use super::*;

fn object(fields: &[O]) -> O {
    unsafe {
        let o = alloc_ctor(0, fields.len(), 0);
        for (i, &field) in fields.iter().enumerate() {
            inc(field);
            ctor_set(o, i, field);
        }
        o
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn fresh_names_match_lean_shared_states_and_large_counters() {
    std::thread::Builder::new()
        .stack_size(crate::stack::STACK_BYTES)
        .spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            for base in [
                CORE_ID,
                FVAR_ID,
                "Lean.Compiler.LCNF.mkFreshBinderName",
                REFRESH,
            ] {
                let full = fun(rt, base);
                let reduced = if base == FVAR_ID {
                    full
                } else {
                    fun(rt, &format!("{base}._redArg"))
                };
                let functions = if base == FVAR_ID {
                    vec![full]
                } else {
                    vec![full, reduced]
                };
                for &f in &functions {
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
                for &f in &functions {
                    for large in [false, true] {
                        for shared in [false, true] {
                            for kind in 0..3 {
                                let prefix = mk_name("freshTest");
                                let numbered = lean_rt::name::mk_name_num(mk_name("numbered"), 37);
                                let input = if kind == 2 { numbered } else { prefix };
                                let index = if large {
                                    lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(1u8) << 70)
                                } else {
                                    bx(41)
                                };
                                let core = matches!(base, CORE_ID | FVAR_ID);
                                let generator = object(&[prefix, index]);
                                let initial = if core {
                                    let mut fields = [bx(0); 9];
                                    fields[2] = generator;
                                    object(&fields)
                                } else {
                                    object(&[prefix, index])
                                };
                                let expected_ref = unsafe { alloc_cell(REF, initial, bx(0)) };
                                inc(initial);
                                let actual_ref = unsafe { alloc_cell(REF, initial, bx(0)) };
                                if shared {
                                    unsafe {
                                        set_cell_context(expected_ref, ESCAPED_CONTEXT);
                                        set_cell_context(actual_ref, ESCAPED_CONTEXT);
                                    }
                                }
                                let mut retained = Vec::new();
                                for _ in 0..4 {
                                    let (expected_before, actual_before) =
                                        unsafe { (*cell_val(expected_ref), *cell_val(actual_ref)) };
                                    if shared {
                                        inc(expected_before);
                                        inc(actual_before);
                                        retained.push((expected_before, actual_before));
                                    }
                                    let args = |reference: O| {
                                        if f == reduced && base != FVAR_ID {
                                            if core {
                                                vec![reference as u64, 0]
                                            } else if base == REFRESH {
                                                vec![
                                                    input as u64,
                                                    u64::from(kind != 0),
                                                    reference as u64,
                                                    0,
                                                ]
                                            } else {
                                                vec![input as u64, reference as u64, 0]
                                            }
                                        } else if core {
                                            vec![
                                                0,
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                reference as u64,
                                                0,
                                            ]
                                        } else if base == REFRESH {
                                            vec![
                                                0,
                                                input as u64,
                                                u64::from(kind != 0),
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                reference as u64,
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                0,
                                            ]
                                        } else {
                                            vec![
                                                input as u64,
                                                bx(0) as u64,
                                                reference as u64,
                                                bx(0) as u64,
                                                bx(0) as u64,
                                                0,
                                            ]
                                        }
                                    };
                                    let expected =
                                        rt.call_borrowing(f, &args(expected_ref)).unwrap() as O;
                                    let actual = unsafe {
                                        let name = Ref::from_raw(input).cast();
                                        if core {
                                            core_id_in(rt, Ref::from_raw(actual_ref).cast())
                                        } else if base == REFRESH {
                                            refresh_in(
                                                rt,
                                                name.to_owned(),
                                                u8::from(kind != 0),
                                                Ref::from_raw(actual_ref).cast(),
                                            )
                                        } else {
                                            binder_in(
                                                rt,
                                                name.to_owned(),
                                                Ref::from_raw(actual_ref).cast(),
                                            )
                                        }
                                    }
                                    .unwrap()
                                    .into_raw();
                                    assert!(
                                        unsafe {
                                            lean_rt::name::name_eq(
                                                Ref::from_raw(ctor_get(actual, 0)),
                                                Ref::from_raw(ctor_get(expected, 0)),
                                            )
                                        },
                                        "{base}"
                                    );
                                    let (mut es, mut actual_state) =
                                        unsafe { (*cell_val(expected_ref), *cell_val(actual_ref)) };
                                    if core {
                                        es = unsafe { ctor_get(es, 2) };
                                        actual_state = unsafe { ctor_get(actual_state, 2) };
                                    }
                                    assert_eq!(
                                        lean_rt::prims::num::big(unsafe { ctor_get(es, 1) }),
                                        lean_rt::prims::num::big(unsafe {
                                            ctor_get(actual_state, 1)
                                        })
                                    );
                                    for &(old_expected, old_actual) in &retained {
                                        let old_expected = if core {
                                            unsafe { ctor_get(old_expected, 2) }
                                        } else {
                                            old_expected
                                        };
                                        let old_actual = if core {
                                            unsafe { ctor_get(old_actual, 2) }
                                        } else {
                                            old_actual
                                        };
                                        assert_eq!(
                                            lean_rt::prims::num::big(unsafe {
                                                ctor_get(old_expected, 1)
                                            }),
                                            lean_rt::prims::num::big(unsafe {
                                                ctor_get(old_actual, 1)
                                            })
                                        );
                                    }
                                    dec(expected);
                                    dec(actual);
                                }
                                for (a, b) in retained {
                                    dec(a);
                                    dec(b);
                                }
                                dec(expected_ref);
                                dec(actual_ref);
                                dec(generator);
                                dec(index);
                                dec(prefix);
                                dec(numbered);
                            }
                        }
                    }
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
