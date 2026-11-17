//! Lean.Data.Trie's UTF-8 byte traversal and path copying, in Lean's child order.
use super::{MetaHost, env::State};
use crate::core::Core;
use lean_rt::{interp::{Own, R, Rt}, obj::*};

type H<C> = MetaHost<C>;

fn ctor(tag: u8, fields: &[O], scalar: usize) -> O {
    unsafe {
        let out = alloc_ctor(tag, fields.len(), scalar);
        for (i, &field) in fields.iter().enumerate() {
            inc(field);
            ctor_set(out, i, field);
        }
        out
    }
}

fn node1(value: O, byte: u8, child: O) -> O {
    let out = ctor(1, &[value, child], 1);
    unsafe { *ctor_scalar(out, 2, 0) = byte; }
    out
}

unsafe fn position(bytes: O, byte: u8) -> Option<usize> {
    unsafe { std::slice::from_raw_parts(sarray_data(bytes), array_size(bytes)) }.iter().position(|&b| b == byte)
}

fn find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let a0 = a.len() - 2;
    let (mut tree, key) = (a[a0] as O, unsafe { str_bytes(a[a0 + 1] as O) });
    for &byte in key {
        tree = unsafe {
            match tag(tree) {
                0 => return Ok(bx(0) as u64),
                1 if *ctor_scalar(tree, 2, 0) == byte => ctor_get(tree, 1),
                1 => return Ok(bx(0) as u64),
                _ => {
                    let Some(i) = position(ctor_get(tree, 1), byte) else { return Ok(bx(0) as u64); };
                    let children = ctor_get(tree, 2);
                    // Public Trie constructors can contain unequal byte/child arrays. Lean's get! reports that.
                    if i >= array_size(children) { return rt.fallback(a); }
                    array_get(children, i)
                }
            }
        };
    }
    let value = unsafe { ctor_get(tree, 0) };
    inc(value);
    Ok(value as u64)
}

/// A missing key's suffix. The callback is called exactly once, on none, as insertEmpty does.
fn suffix<C: Core>(rt: &mut Rt<H<C>>, key: &[u8], f: O) -> R<State> {
    inc(f);
    let value = State(rt.apply(f, &[bx(0)])?);
    let some = State(ctor(1, &[value.0], 0));
    let mut tree = State(ctor(0, &[some.0], 0));
    for &byte in key.iter().rev() { tree = State(node1(bx(0), byte, tree.0)); }
    Ok(tree)
}

fn replace(tree: O, field: usize, value: O) -> State {
    unsafe {
        let out = copy_ctor(tree);
        dec(ctor_get(out, field));
        inc(value);
        ctor_set(out, field, value);
        State(out)
    }
}

fn child(tree: O, index: usize, value: O) -> State {
    unsafe {
        let children = ctor_get(tree, 2);
        inc(children);
        let children = State(lean_rt::prims::array::exclusive(children, usize::from(index == array_size(children))));
        if index < array_size(children.0) { dec(array_get(children.0, index)); }
        else { set_array_size(children.0, index + 1); }
        inc(value);
        *array_data(children.0).add(index) = value;
        replace(tree, 2, children.0)
    }
}

fn upsert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let a0 = a.len() - 3;
    let (mut tree, key, f) = (a[a0] as O, unsafe { str_bytes(a[a0 + 1] as O) }, a[a0 + 2] as O);
    let mut parents = Vec::new();
    let mut i = 0;
    let mut result = loop {
        if i == key.len() {
            let value = unsafe { ctor_get(tree, 0) };
            inc(f); inc(value);
            let value = State(rt.apply(f, &[value])?);
            let some = State(ctor(1, &[value.0], 0));
            break replace(tree, 0, some.0);
        }
        unsafe {
            let byte = key[i];
            match tag(tree) {
                0 => {
                    let tail = suffix(rt, &key[i + 1..], f)?;
                    break State(node1(ctor_get(tree, 0), byte, tail.0));
                }
                1 => {
                    let old = *ctor_scalar(tree, 2, 0);
                    if byte == old {
                        parents.push((tree, 0));
                        tree = ctor_get(tree, 1);
                    } else {
                        let tail = suffix(rt, &key[i + 1..], f)?;
                        let bytes = State(alloc_sarray(1, 2, 2));
                        *sarray_data(bytes.0) = byte;
                        *sarray_data(bytes.0).add(1) = old;
                        let old_child = ctor_get(tree, 1);
                        inc(tail.0); inc(old_child);
                        let children = State(lean_rt::prims::array::mk_array(&[tail.0, old_child]));
                        break State(ctor(2, &[ctor_get(tree, 0), bytes.0, children.0], 0));
                    }
                }
                _ => {
                    let bytes = ctor_get(tree, 1);
                    let children = ctor_get(tree, 2);
                    if let Some(index) = position(bytes, byte) {
                        // Array.modify leaves an out-of-bounds index unchanged, without calling its callback.
                        if index >= array_size(children) { break State::retain(tree); }
                        parents.push((tree, index));
                        tree = array_get(children, index);
                    } else {
                        let tail = suffix(rt, &key[i + 1..], f)?;
                        let len = array_size(bytes);
                        let new_bytes = State(alloc_sarray(1, len + 1, len + 1));
                        std::ptr::copy_nonoverlapping(sarray_data(bytes), sarray_data(new_bytes.0), len);
                        *sarray_data(new_bytes.0).add(len) = byte;
                        let result = child(tree, array_size(children), tail.0);
                        break replace(result.0, 1, new_bytes.0);
                    }
                }
            }
        }
        i += 1;
    };
    for (parent, index) in parents.into_iter().rev() {
        result = if unsafe { tag(parent) } == 1 { replace(parent, 1, result.0) } else { child(parent, index, result.0) };
    }
    let out = result.0;
    inc(out);
    Ok(out as u64)
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for name in ["Lean.Data.Trie.find?", "Lean.Data.Trie.find?._redArg"] { rt.over(name, find, Own::Borrow); }
    for name in ["Lean.Data.Trie.upsert", "Lean.Data.Trie.upsert._redArg"] { rt.over(name, upsert, Own::Borrow); }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::{images::mk_name, interp::Kind, ir::{DeclHead, Param, Ty}};

    unsafe fn same(a: O, b: O) -> bool {
        unsafe {
            if tag(a) != tag(b) { return false; }
            let (av, bv) = (ctor_get(a, 0), ctor_get(b, 0));
            if is_scalar(av) != is_scalar(bv) { return false; }
            if is_scalar(av) { if av != bv { return false; } }
            else if ctor_get(av, 0) != ctor_get(bv, 0) { return false; }
            match tag(a) {
                0 => true,
                1 => *ctor_scalar(a, 2, 0) == *ctor_scalar(b, 2, 0) && same(ctor_get(a, 1), ctor_get(b, 1)),
                _ => {
                    let (ab, bb) = (ctor_get(a, 1), ctor_get(b, 1));
                    if std::slice::from_raw_parts(sarray_data(ab), array_size(ab)) != std::slice::from_raw_parts(sarray_data(bb), array_size(bb)) { return false; }
                    let (ac, bc) = (ctor_get(a, 2), ctor_get(b, 2));
                    array_size(ac) == array_size(bc) && (0..array_size(ac)).all(|i| same(array_get(ac, i), array_get(bc, i)))
                }
            }
        }
    }

    fn update<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
        let value = a[0] as O;
        Ok(bx(if is_scalar(value) { 1 } else { (unsafe { unbx(ctor_get(value, 0)) }) + 1 }) as u64)
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_string_tries_match_lean_for_utf8_branches_prefixes_and_shared_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let upsert_ir = rt.find(mk_name("Lean.Data.Trie.upsert._redArg")).unwrap();
            let find_ir = rt.find(mk_name("Lean.Data.Trie.find?._redArg")).unwrap();
            let callback = rt.fun_id(mk_name("trieTestUpdate"));
            rt.fns[callback as usize].head = Some(DeclHead {
                name: rt.fns[callback as usize].name,
                params: vec![Param { x: 0, borrow: true, ty: Ty::Object }],
                ret: Ty::Object, ext: None, body: bx(0),
            }.into());
            rt.fns[callback as usize].kind = Kind::Prim(update, Own::Borrow);
            let callback = State(unsafe { alloc_closure(callback as usize, 1, 0) });
            let mut actual = State(ctor(0, &[bx(0)], 0));
            let mut expected = State::retain(actual.0);
            let mut keys = vec!["".to_owned(), "a".into(), "ab".into(), "abc".into(), "αβ".into(), "\0".into()];
            keys.extend((0..100).map(|i| format!("{}{}{}", char::from(b'a' + (i % 25) as u8), i % 11, ["", "β", "α.x"][i % 3])));
            for pass in 0..3 {
                for key in keys.iter().rev() {
                    let key = State(mk_string(key));
                    inc(expected.0); inc(key.0); inc(callback.0);
                    expected = State(rt.call_ir(upsert_ir, &[expected.0 as u64, key.0 as u64, callback.0 as u64]).unwrap() as O);
                    actual = State(upsert(rt, &[actual.0 as u64, key.0 as u64, callback.0 as u64]).unwrap() as O);
                    assert!(unsafe { same(expected.0, actual.0) }, "pass {pass}");
                    for query in [unsafe { str_ref(key.0) }, "missing", "α", "", "ab"] {
                        let query = State(mk_string(query));
                        inc(expected.0); inc(query.0);
                        let want = State(rt.call_ir(find_ir, &[expected.0 as u64, query.0 as u64]).unwrap() as O);
                        let got = State(find(rt, &[actual.0 as u64, query.0 as u64]).unwrap() as O);
                        assert_eq!(is_scalar(want.0), is_scalar(got.0));
                        if !is_scalar(want.0) { assert_eq!(unsafe { ctor_get(want.0, 0) }, unsafe { ctor_get(got.0, 0) }); }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
