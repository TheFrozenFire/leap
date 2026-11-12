use super::*;
use crate::elab::Elab;
use crate::env::{Const, Env, Store};
use crate::expr::BI;
use crate::info::Info;
use crate::modules::Exported;

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn grind_attributes_admit_visible_realizations_only() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_attribute_declarations).unwrap().join().unwrap();
}

fn check_attribute_declarations() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    elab.in_file = true;
    layer.rt.host.elab = &mut elab;
    let rt = &mut layer.rt;
    let parent = elab.n("AttributeFixture.identity");
    let theorem = elab.n("AttributeFixture.identity.congr_simp");
    let prop = elab.m.st().prop();
    let p = elab.n("p");
    let h = elab.n("h");
    let zero = elab.m.st().bvar(0);
    let one = elab.m.st().bvar(1);
    let arrow = elab.m.st().pi(h, BI::Default, zero, one);
    let ty = elab.m.st().pi(p, BI::Default, prop, arrow);
    let body = elab.m.st().lam(h, BI::Default, zero, zero);
    let value = elab.m.st().lam(p, BI::Default, prop, body);
    let ty = elab.m.st().persist(ty).unwrap();
    let value = elab.m.st().persist(value).unwrap();
    elab.m.add_const(Const { name: parent, lparams: vec![], ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: false }, Exported::AsIs);
    let cv = mk(0, &[lean_name(&mut rt.host, theorem), bx(0), expr(&mut rt.host, ty)], 0);
    let val = mk(0, &[cv, expr(&mut rt.host, value), bx(0)], 0);
    let decl = mk(2, &[val], 0);
    let env = environment(rt, Name(0)).unwrap();
    inc(env);
    let state = unsafe { alloc_cell(REF, mk(0, &[env], 0), bx(0)) };
    let args = [decl as u64, bx(0) as u64, bx(0) as u64, state as u64, bx(0) as u64];
    rt.host.adds_native = Some("grind".into());
    rt.host.command = true;
    // Neither an ordinary attribute addition nor a realization for a hidden current declaration is admitted.
    for context in [vec![], vec![None], vec![Some(parent), None]] {
        rt.host.realizing = context;
        let result = add_decl(rt, &args).unwrap() as O;
        assert_eq!(unsafe { tag(result) }, 1);
        dec(result);
        assert!(elab.m.find(theorem).is_none());
        assert!(elab.effects.consts.is_empty());
        assert_eq!(rt.host.exts.epoch, 0);
    }
    rt.host.realizing = vec![Some(parent)];
    let result = add_decl(rt, &args).unwrap() as O;
    assert_eq!(unsafe { tag(result) }, 0);
    dec(result);
    assert!(matches!(elab.m.find(theorem).unwrap().kind, Kind::Thm { value: proof } if proof == value));
    assert_eq!(elab.effects.consts.len(), 1);
    assert_eq!(elab.effects.consts[0].name, theorem);
    assert_eq!(rt.host.exts.added_at.get(&theorem.0), Some(&1));
    let current = unsafe { ctor_get(*cell_val(state), 0) };
    let name = lean_name(&mut rt.host, theorem);
    assert_eq!(contains(rt, &[current as u64, name as u64, 0]).unwrap(), 1);
    dec(state);
    dec(decl);
    rt.host.hs.end_declaration();
    rt.host.elab = std::ptr::null_mut();
}
