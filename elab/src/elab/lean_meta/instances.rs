//! Local instance entries added by an extension scope, skipping the maps' shared branches.
use super::{MetaHost, env::State};
use crate::core::Core;
use lean_rt::{interp::{Own, R, Rt}, obj::*};

type H<C> = MetaHost<C>;

fn added_names(top: O, below: O) -> O {
    let mut changes = Vec::new();
    let mut removed = false;
    unsafe {
        super::phm::phm_diff(Some(below), top, &|a, b| lean_rt::name::name_eq(a, b), &mut changes, &mut removed);
        let mut pairs = Vec::new();
        for (name, entry, old) in changes {
            if old.is_some() || *ctor_scalar(entry, 5, 0) != 1 { continue; }
            let priority = ctor_get(entry, 2);
            let pair = alloc_ctor(0, 2, 0);
            inc(name); inc(priority);
            ctor_set(pair, 0, name); ctor_set(pair, 1, priority);
            pairs.push(pair);
        }
        lean_rt::prims::array::mk_array(&pairs)
    }
}

pub(super) fn changed<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<bool> {
    if env == env0 { return Ok(false); }
    let extension = State(rt.call(rt.host.fns.local_instance_helpers[0], &[])? as O);
    let ext = unsafe { ctor_get(ctor_get(extension.0, 1), 0) };
    super::env::extension_changed(rt, ext, env0, env)
}

fn local_instances<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let [extension, get_state] = rt.host.fns.local_instance_helpers;
    let extension = State(rt.call(extension, &[])? as O);
    unsafe {
        let persistent = ctor_get(extension.0, 1);
        let mode = ctor_get(ctor_get(persistent, 0), 2);
        let state = State(rt.call_borrowing(get_state, &[bx(0) as u64, persistent as u64, a[0], mode as u64, bx(0) as u64])? as O);
        let stack = ctor_get(state.0, 0);
        if is_scalar(stack) { return Ok(lean_rt::prims::array::mk_array(&[]) as u64); }
        let rest = ctor_get(stack, 1);
        if is_scalar(rest) { return Ok(lean_rt::prims::array::mk_array(&[]) as u64); }
        let top = ctor_get(ctor_get(ctor_get(stack, 0), 0), 1);
        let below = ctor_get(ctor_get(ctor_get(rest, 0), 0), 1);
        Ok(added_names(top, below) as u64)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Leap.addedLocalInstances", local_instances, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::images::mk_name;

    struct NameKeys;
    impl super::super::phm::Keys for NameKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: O) -> Result<u64, Self::Error> { Ok(unsafe { lean_rt::name::name_hash(key) }) }
        fn equal(&mut self, a: O, b: O) -> Result<bool, Self::Error> { Ok(unsafe { lean_rt::name::name_eq(a, b) }) }
    }

    fn object(fields: &[O], bytes: usize) -> O {
        unsafe {
            let out = alloc_ctor(0, fields.len(), bytes);
            for (i, &value) in fields.iter().enumerate() { inc(value); ctor_set(out, i, value); }
            out
        }
    }

    fn cons(head: O, tail: O) -> O {
        let out = object(&[head, tail], 0);
        unsafe { (*out).tag = 1; }
        out
    }

    fn insert(root: State, i: usize, kind: u8) -> State {
        let name = mk_name(&format!("LocalInstances.entry{i}"));
        let array = State(lean_rt::prims::array::mk_array(&[]));
        let entry = object(&[array.0, bx(0), bx(i + 10), bx(0), array.0], 1);
        unsafe {
            *ctor_scalar(entry, 5, 0) = kind;
            let hash = lean_rt::name::name_hash(name);
            inc(root.0);
            State(super::super::phm::phm_insert(&mut NameKeys, root.0, hash, 1, name, entry).unwrap())
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_local_instance_differences_match_lean_in_fold_order() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let env = State(super::super::env::environment(rt, crate::name::Name::ANON).unwrap());
            let extension = State(rt.call(rt.host.fns.local_instance_helpers[0], &[]).unwrap() as O);
            let get_state = rt.host.fns.local_instance_helpers[1];
            let set_state = super::super::fun(rt, "Lean.PersistentEnvExtension.setState._redArg");
            let pure = rt.host.fns.local_instances;
            let persistent = unsafe { ctor_get(extension.0, 1) };
            let mode = unsafe { ctor_get(ctor_get(persistent, 0), 2) };
            let state = State(rt.call_borrowing(get_state, &[bx(0) as u64, persistent as u64, env.0 as u64, mode as u64, bx(0) as u64]).unwrap() as O);
            let empty = State(rt.call(rt.host.fns.phm_empty, &[bx(0) as u64; 4]).unwrap() as O);
            let mut below = State::retain(empty.0);
            for i in 0..300 { below = insert(below, i, (i % 3) as u8); }
            let mut top = State::retain(below.0);
            for i in (100..500).step_by(3) { top = insert(top, i, (i % 3) as u8); }
            let independent = insert(State::retain(empty.0), 1, 1);
            for (top, below) in [(empty.0, empty.0), (below.0, below.0), (top.0, below.0), (below.0, top.0), (top.0, independent.0)] {
                for depth in 0..=3 {
                    let mut stack = State(bx(0));
                    for index in (0..depth).rev() {
                        let map = if index == 0 { top } else { below };
                        let instances = State(object(&[bx(0), map, empty.0], 0));
                        let frame = State(object(&[instances.0, empty.0], 1));
                        stack = State(cons(frame.0, stack.0));
                    }
                    let payload = unsafe { copy_ctor(state.0) };
                    unsafe { dec(ctor_get(payload, 0)); inc(stack.0); ctor_set(payload, 0, stack.0); }
                    let payload = State(payload);
                    let env0 = State::retain(env.0);
                    let env = State(rt.call_borrowing(set_state, &[persistent as u64, env.0 as u64, payload.0 as u64]).unwrap() as O);
                    if !rt.fns[pure as usize].head.as_ref().unwrap().params[0].borrow { unsafe { inc(env.0); } }
                    let registry_changed = super::super::env::changed_extensions(rt, env0.0, env.0).unwrap()
                        .iter().any(|c| c.0 == "Lean.Meta.instanceExtension");
                    assert_eq!(changed(rt, env0.0, env.0).unwrap(), registry_changed);
                    let expected = State(rt.call_ir(pure, &[env.0 as u64]).unwrap() as O);
                    let actual = State(local_instances(rt, &[env.0 as u64]).unwrap() as O);
                    unsafe {
                        assert_eq!(array_size(expected.0), array_size(actual.0));
                        for i in 0..array_size(expected.0) {
                            let (a, b) = (array_get(expected.0, i), array_get(actual.0, i));
                            assert!(lean_rt::name::name_eq(ctor_get(a, 0), ctor_get(b, 0)));
                            assert_eq!(ctor_get(a, 1), ctor_get(b, 1));
                        }
                    }
                }
            }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
