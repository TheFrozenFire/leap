use super::*;
use crate::elab::Elab;
use crate::env::{Env, Store};
use crate::info::Info;

fn declaration(m: O) -> O {
    let mut entries = Vec::new();
    let mut removed = false;
    unsafe { super::super::phm::phm_diff(None, ctor_get(m, mctx::DECLS), &|x, y| lean_rt::name::name_eq(x, y), &mut entries, &mut removed) };
    assert_eq!(entries.len(), 1);
    entries[0].1
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn fresh_and_retyped_goal_tags_survive_round_trip() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_goal_tags).unwrap().join().unwrap();
}

fn check_goal_tags() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.host.elab = &mut elab;
    let rt = &mut layer.rt;
    let ty = elab.m.st.prop();
    let level = elab.m.st.lv.succ(crate::level::Level(0));
    let other_ty = elab.m.st.sort(level);
    let name = lean_rt::images::mk_name("tagTest.goal");
    mark_persistent(name);
    let tag = lean_rt::images::mk_name("branch.x");
    mark_persistent(tag);
    let base = initial(rt, &[]).unwrap();
    let f = rt.host.sync.f;
    let lctx = lean_lctx(rt, elab.m.lctx()).unwrap();
    let insts = lean_insts(rt, elab.m.lctx()).unwrap();
    inc(base);
    inc(lctx);
    inc(insts);
    let ty_obj = expr(&mut rt.host, ty);
    let fresh = call(rt, f.add_mvar_decl, &[base as u64, name as u64, tag as u64, lctx as u64, insts as u64, ty_obj as u64, kind_byte(MKind::SyntheticOpaque), bx(0) as u64]).unwrap();
    sync(rt, fresh).unwrap();
    let first = rt.host.hs.mvar_of[&NameKey(name)];
    let x = elab.n("branch.x");
    assert_eq!(elab.m.mdecl(first).user_name, x);
    assert_eq!(elab.m.mdecl(first).ty, ty);
    let first_version = rt.host.sync.versions.len() - 1;

    // Replace the type at the same Lean name and declaration index, as a restored context may do.
    let changed = unsafe { copy_ctor(fresh) };
    let decl = unsafe { copy_ctor(declaration(fresh)) };
    let y_obj = lean_rt::images::mk_name("branch.y");
    mark_persistent(y_obj);
    let other_obj = expr(&mut rt.host, other_ty);
    unsafe {
        dec(ctor_get(decl, 0));
        ctor_set(decl, 0, y_obj);
        dec(ctor_get(decl, 2));
        ctor_set(decl, 2, other_obj);
    }
    let map = unsafe { ctor_get(changed, mctx::DECLS) };
    inc(map);
    let beq = call(rt, f.beq_mvar, &[]).unwrap();
    let hash = call(rt, f.hash_mvar, &[]).unwrap();
    let map2 = call(rt, f.phm_insert, &[bx(0) as u64, bx(0) as u64, beq as u64, hash as u64, map as u64, name as u64, decl as u64]).unwrap();
    unsafe {
        dec(ctor_get(changed, mctx::DECLS));
        ctor_set(changed, mctx::DECLS, map2);
    }
    sync(rt, changed).unwrap();
    let second = rt.host.hs.mvar_of[&NameKey(name)];
    assert_ne!(second, first);
    let y = elab.n("branch.y");
    assert_eq!(elab.m.mdecl(second).user_name, y);
    assert_eq!(elab.m.mdecl(second).ty, other_ty);

    // Re-emit native declarations into a new Lean context, rather than reusing Lean's original records.
    let goal = elab.m.st.mvar(second);
    let round_trip = initial(rt, &[goal]).unwrap();
    assert_eq!(lean_rt::name::name_string(unsafe { ctor_get(declaration(round_trip), 0) }), "branch.y");
    restore_version(rt, first_version);
    assert_eq!(rt.host.hs.mvar_of[&NameKey(name)], first);
    assert_eq!(elab.m.mdecl(first).user_name, x);
    dec(round_trip);
    dec(changed);
    dec(fresh);
    dec(base);
    rt.host.sync.end_declaration();
    rt.host.hs.end_declaration();
    rt.host.elab = std::ptr::null_mut();
}
