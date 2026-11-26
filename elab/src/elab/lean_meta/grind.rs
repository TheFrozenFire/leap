//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
use super::{MetaHost, owned, terms};
use crate::core::Core;
use lean_rt::{interp::{Own, R, Rt}, obj::*, typed::Erased};

type H<C> = MetaHost<C>;

mod congruence;
mod maps;
mod nodes;
mod timestamps;

/// The completed grind simproc table, keyed by its immutable environment inputs. Its keys and closed procedures
/// contain no declaration-local expressions, so the table can be shared by declarations of the module.
#[derive(Default)]
pub(super) struct Simprocs {
    helpers: Option<[u32; 3]>,
    last: Option<SimprocTable>,
    reading: Option<Vec<ConstantRead>>,
}

struct SimprocTable {
    inputs: [O; 4],
    constants: Vec<ConstantRead>,
    result: O,
}

struct ConstantRead {
    name: O,
    value: Option<O>,
}

impl Drop for ConstantRead {
    fn drop(&mut self) {
        dec(self.name);
        if let Some(value) = self.value { dec(value); }
    }
}

impl Drop for SimprocTable {
    fn drop(&mut self) {
        for o in self.inputs { dec(o); }
        dec(self.result);
    }
}

impl Simprocs {
    pub fn clear(&mut self) { self.last = None; }

    /// The closed simprocs' construction reads constant bindings through `Environment.find?`.
    pub fn read_constant(&mut self, name: O, value: Option<O>) {
        if let Some(reads) = &mut self.reading {
            if reads.iter().any(|read| unsafe { lean_rt::name::name_eq(Ref::from_raw(read.name), Ref::from_raw(name)) }) { return; }
            inc(name);
            if let Some(value) = value { inc(value); }
            reads.push(ConstantRead { name, value });
        }
    }
}

lean_rt::prim! {
    /// `getSimprocs._redArg (ctx) (coreRef) (world)`.
    fn get_simprocs[C: Core](rt: H<C>, ctx: Ref, core_ref: Ref, _w: Erased) -> Obj {
        owned(get_simprocs_in(rt, &[ctx.raw() as u64, core_ref.raw() as u64, bx(0) as u64]))
    }
}

fn get_simprocs_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let helpers = match rt.host.grind_simprocs.helpers {
        Some(fs) => fs,
        None => {
            let fs = ["Lean.Meta.Simp.getSEvalSimprocs", "Lean.Meta.Simp.simprocDeclExt", "Lean.Meta.Simp.builtinSimprocDeclsRef"].map(|n| super::fun(rt, n));
            rt.host.grind_simprocs.helpers = Some(fs);
            fs
        }
    };
    let seval = rt.call_borrowing(helpers[0], a)? as O;
    unsafe {
        if tag(seval) != 0 { return Ok(seval as u64); }
        let compute = (|| {
            let env = ctor_get(*cell_val(a[1] as O), 0);
            let decl_ext = rt.call(helpers[1], &[])? as O;
            let Some(declarations) = super::env::built_state(rt, ctor_get(decl_ext, 0), env)? else {
                return rt.fallback(a);
            };
            let builtin_ref = rt.call(helpers[2], &[])? as O;
            let builtin = *cell_val(builtin_ref);
            let options = ctor_get(ctor_get(a[0] as O, 0), 2);
            let inputs = [ctor_get(seval, 0), declarations.0, builtin, options];
            let previous = rt.host.grind_simprocs.last.take();
            if let Some(table) = previous {
                let mut same = table.inputs == inputs;
                if same {
                    for read in &table.constants {
                        if super::env::lookup_constant(rt, env, read.name)?.as_ref().map(|c| c.0) != read.value { same = false; break; }
                    }
                }
                if same {
                    inc(table.result);
                    let out = lean_rt::prims::sys::io_ok(table.result);
                    rt.host.grind_simprocs.last = Some(table);
                    return Ok(out as u64);
                }
            }
            rt.host.grind_simprocs.reading = Some(Vec::new());
            let out = rt.fallback(a);
            let constants = rt.host.grind_simprocs.reading.take().expect("simproc constant reads");
            let out = out? as O;
            if tag(out) == 0 {
                let result = ctor_get(out, 0);
                for o in inputs { inc(o); }
                inc(result);
                rt.host.grind_simprocs.last = Some(SimprocTable { inputs, constants, result });
            }
            Ok(out as u64)
        })();
        dec(seval);
        compute
    }
}

fn call<C: Core>(rt: &mut Rt<H<C>>, index: usize, values: &[u64], context: &[u64]) -> R<O> {
    let mut args = [0; 14];
    args[..values.len()].copy_from_slice(values);
    args[values.len()..values.len() + context.len()].copy_from_slice(context);
    rt.call_borrowing(rt.host.fns.ematch[index], &args[..values.len() + context.len()]).map(|o| o as O)
}

fn some_choice(c: O) -> u64 {
    unsafe {
        inc(c);
        let some = alloc_ctor(1, 1, 0);
        ctor_set(some, 0, c);
        lean_rt::prims::sys::io_ok(some) as u64
    }
}

fn constraint(c: O, kind: u8, gen_info: Option<O>, p: O, k: Option<O>, e: O) -> u64 {
    unsafe {
        let gen_info = match gen_info {
            None => bx(0),
            Some(info) => {
                let some = alloc_ctor(1, 1, 0);
                inc(info); ctor_set(some, 0, info); some
            }
        };
        let cnstr = alloc_ctor(kind, if kind == 0 { 3 } else { 4 }, 0);
        ctor_set(cnstr, 0, gen_info);
        inc(p); ctor_set(cnstr, 1, p);
        if let Some(k) = k { inc(k); ctor_set(cnstr, 2, k); }
        inc(e); ctor_set(cnstr, if kind == 0 { 2 } else { 3 }, e);
        let result = copy_ctor(c);
        let cons = alloc_ctor(1, 2, 0);
        ctor_set(cons, 0, cnstr);
        ctor_set(cons, 1, ctor_get(result, 0));
        ctor_set(result, 0, cons);
        let out = some_choice(result);
        dec(result);
        out
    }
}

fn match_ground<C: Core>(rt: &mut Rt<H<C>>, c: O, p: O, e: O, gen_info: Option<O>, context: &[u64]) -> R<u64> {
    let out = call(rt, 6, &[p as u64, e as u64], context)?;
    if unsafe { tag(out) } != 0 { return Ok(out as u64); }
    let matched = unsafe { unbx(ctor_get(out, 0)) } != 0;
    dec(out);
    if !matched { return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64); }
    match gen_info {
        None => Ok(some_choice(c)),
        Some(info) => call(rt, 7, &[info as u64, c as u64, e as u64], context).map(|out| out as u64),
    }
}

fn after_source<C: Core>(rt: &mut Rt<H<C>>, c: O, a: &[u64]) -> R<u64> {
    let (p, e, context) = (a[1] as O, a[2] as O, &a[3..]);
    if terms::tag_of(rt, unsafe { Ref::from_raw(p) })? == 0 {
        let idx = terms::field(rt, unsafe { Ref::from_raw(p) }, 0)?.raw();
        return call(rt, 5, &[c as u64, idx as u64, e as u64], context).map(|out| out as u64);
    }
    let mut owned = Vec::new();
    let out = (|| {
        let ground = call(rt, 1, &[p as u64], &[])?;
        owned.push(ground);
        if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, None, context); }
        let offset = call(rt, 2, &[p as u64], &[])?;
        owned.push(offset);
        if !is_scalar(offset) {
            let pair = unsafe { ctor_get(offset, 0) };
            let (inner, k) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            let nested = call(rt, 2, &[inner as u64], &[])?;
            let invalid = !is_scalar(nested);
            dec(nested);
            if invalid || rt.call_borrowing(rt.host.fns.ematch[0], &[inner as u64])? != 0 { return rt.fallback(a); }
            return Ok(constraint(c, 1, None, inner, Some(k), e));
        }
        let generated = call(rt, 3, &[p as u64], &[])?;
        owned.push(generated);
        if !is_scalar(generated) {
            let pair = unsafe { ctor_get(generated, 0) };
            let (info, p) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            if terms::tag_of(rt, unsafe { Ref::from_raw(p) })? == 0 {
                let idx = terms::field(rt, unsafe { Ref::from_raw(p) }, 0)?.raw();
                let assigned = call(rt, 5, &[c as u64, idx as u64, e as u64], context)?;
                if unsafe { tag(assigned) } != 0 || is_scalar(unsafe { ctor_get(assigned, 0) }) { return Ok(assigned as u64); }
                let choice = unsafe { ctor_get(ctor_get(assigned, 0), 0) };
                let out = call(rt, 7, &[info as u64, choice as u64, e as u64], context);
                dec(assigned);
                return out.map(|out| out as u64);
            }
            let ground = call(rt, 1, &[p as u64], &[])?;
            owned.push(ground);
            if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, Some(info), context); }
            let offset = call(rt, 2, &[p as u64], &[])?;
            owned.push(offset);
            if !is_scalar(offset) {
                let pair = unsafe { ctor_get(offset, 0) };
                return Ok(constraint(c, 1, Some(info), unsafe { ctor_get(pair, 0) }, Some(unsafe { ctor_get(pair, 1) }), e));
            }
            return Ok(constraint(c, 0, Some(info), p, None, e));
        }
        Ok(constraint(c, 0, None, p, None, e))
    })();
    for o in owned { dec(o); }
    out
}

/// The arguments of `matchArg?` and `matchArgs?`: the choice, pattern and term (owned), ten borrowed context
/// values and the world.
macro_rules! ematch_args {
    ($c:ident, $p:ident, $e:ident, $x:ident) => {
        [$c.borrow().raw() as u64, $p.borrow().raw() as u64, $e.borrow().raw() as u64, $x[0].raw() as u64, $x[1].raw() as u64, $x[2].raw() as u64, $x[3].raw() as u64,
            $x[4].raw() as u64, $x[5].raw() as u64, $x[6].raw() as u64, $x[7].raw() as u64, $x[8].raw() as u64, $x[9].raw() as u64, bx(0) as u64]
    };
}

lean_rt::prim! {
    fn match_arg[C: Core](rt: H<C>, c: Obj, p: Obj, e: Obj, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj {
        let x = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9];
        owned(match_arg_in(rt, &ematch_args!(c, p, e, x)))
    }
}

lean_rt::prim! {
    fn match_args[C: Core](rt: H<C>, c: Obj, p: Obj, e: Obj, x0: Ref, x1: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, x7: Ref, x8: Ref, x9: Ref, _w: Erased) -> Obj {
        let x = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9];
        owned(match_args_in(rt, &ematch_args!(c, p, e, x)))
    }
}

fn match_arg_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if rt.call_borrowing(rt.host.fns.ematch[0], &[a[1]])? != 0 { return Ok(some_choice(a[0] as O)); }
    let saved = call(rt, 4, &[a[0], a[2]], &a[3..])?;
    if unsafe { tag(saved) } != 0 { return Ok(saved as u64); }
    let out = after_source(rt, unsafe { ctor_get(saved, 0) }, a);
    dec(saved);
    out
}

/// Lean matches the last argument first, carrying each choice to the next argument.
fn match_args_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (mut pattern, mut term) = (a[1] as O, a[2] as O);
    let mut choice = a[0] as O;
    inc(choice);
    let result = (|| {
        let mut args = a.to_vec();
        while terms::tag_of(rt, unsafe { Ref::from_raw(pattern) })? == 5 {
            args[0] = choice as u64;
            if terms::tag_of(rt, unsafe { Ref::from_raw(term) })? != 5 {
                // Lean's app projections supply the diagnostic for a malformed application spine.
                args[1] = pattern as u64; args[2] = term as u64;
                return rt.fallback(&args);
            }
            args[1] = terms::field(rt, unsafe { Ref::from_raw(pattern) }, 1)?.raw() as u64;
            args[2] = terms::field(rt, unsafe { Ref::from_raw(term) }, 1)?.raw() as u64;
            let out = rt.call_borrowing(rt.host.fns.ematch[8], &args)? as O;
            if unsafe { tag(out) } != 0 || is_scalar(unsafe { ctor_get(out, 0) }) { return Ok(out as u64); }
            let next = unsafe { ctor_get(ctor_get(out, 0), 0) };
            inc(next); dec(out); dec(choice); choice = next;
            pattern = terms::field(rt, unsafe { Ref::from_raw(pattern) }, 0)?.raw();
            term = terms::field(rt, unsafe { Ref::from_raw(term) }, 0)?.raw();
        }
        Ok(some_choice(choice))
    })();
    dec(choice);
    result
}

struct ExprKeys;

impl super::phm::Keys<Any> for ExprKeys {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: Ref) -> R<u64> { Ok((key.addr() >> 3) as u64) }
    fn equal(&mut self, key: Ref, other: Ref) -> R<bool> { Ok(key.same(other)) }
}

/// Lean's `ParentSet.insert`: retain its list order and its expression equality.
fn parent_insert<C: Core>(rt: &mut Rt<H<C>>, parents: O, parent: O) -> R<O> {
    let mut cursor = parents;
    while !is_scalar(cursor) {
        if terms::eq(rt, unsafe { Ref::from_raw(parent).cast() }, unsafe { Ref::from_raw(unsafe { ctor_get(cursor, 0) }).cast() }, false)? {
            inc(parents);
            return Ok(parents);
        }
        cursor = unsafe { ctor_get(cursor, 1) };
    }
    unsafe {
        let cons = alloc_ctor(1, 2, 0);
        inc(parent); ctor_set(cons, 0, parent);
        inc(parents); ctor_set(cons, 1, parents);
        Ok(cons)
    }
}

unsafe fn unique(o: O) -> O {
    unsafe {
        if is_exclusive(o) { o } else { let copy = copy_ctor(o); dec(o); copy }
    }
}

lean_rt::prim! {
    /// `GoalM`'s reduced argument form: parent, child, goal reference, world.
    fn register_parent[C: Core](rt: H<C>, parent: Obj, child: Obj, goal_ref: Ref, _w: Erased) -> Obj {
    unsafe {
        let goal_ref = goal_ref.raw();
        let goal = *cell_val(goal_ref);
        let found = rt.call_borrowing(rt.host.fns.grind_root, &[goal as u64, child.borrow().raw() as u64])? as O;
        let root = if is_scalar(found) { child.borrow().raw() } else { ctor_get(found, 0) };
        let state = ctor_get(goal, 0);
        let map = ctor_get(state, 3);
        let hash = (root as usize >> 3) as u64;
        let parents = super::phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(map).cast() }, hash, |other| Ok::<_, lean_rt::interp::Trap>(root == other.raw()))?.map_or(bx(0), |(_, value)| value.raw());
        let parents = match parent_insert(rt, parents, parent.borrow().raw()) {
            Ok(value) => value,
            Err(err) => { dec(found); return Err(err); }
        };
        // `Ref.take` transfers the goal; retained versions force copies at each shared node.
        *cell_val(goal_ref) = bx(0);
        let goal = unique(goal);
        let state = unique(ctor_get(goal, 0));
        ctor_set(goal, 0, state);
        inc(root);
        let map = super::phm::phm_insert::<Any, Any, _>(&mut ExprKeys, Obj::from_raw(ctor_get(state, 3)).cast(), hash, 1, Obj::from_raw(root), Obj::from_raw(parents)).map(Obj::into_raw)?;
        ctor_set(state, 3, map);
        *cell_val(goal_ref) = goal;
        dec(found);
        Ok(Obj::from_raw(lean_rt::prims::sys::io_ok(bx(0))))
    }
    }
}

/// The grind annotations tested by its expression traversals are exact application spines; metadata
/// is not transparent to `Expr.isAppOfArity`.
fn annotation_of<C: Core, const KIND: u8>(rt: &mut Rt<H<C>>, e: O) -> R<bool> {
    let (name, arity): (&[u8], _) = match KIND {
        0 => (b"simpMatchDiscrsOnly", 2),
        1 => (b"PreMatchCond", 1),
        2 => (b"MatchCond", 1),
        _ => unreachable!(),
    };
    let mut head = e;
    let mut matches = true;
    for _ in 0..arity {
        if terms::tag_of(rt, unsafe { Ref::from_raw(head) })? != 5 { matches = false; break; }
        head = terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?.raw();
    }
    if matches {
        matches = terms::tag_of(rt, unsafe { Ref::from_raw(head) })? == 4;
        if matches {
            matches = congruence::named(terms::field(rt, unsafe { Ref::from_raw(head) }, 0)?, &[name, b"Grind", b"Lean"]);
        }
    }
    Ok(matches)
}

lean_rt::prim! {
    fn annotation[C: Core, const KIND: u8](rt: H<C>, e: Ref) -> bool {
        annotation_of::<C, KIND>(rt, e.raw())
    }
}

lean_rt::prim! {
    fn annotation_boxed[C: Core, const KIND: u8](rt: H<C>, e: Obj) -> Obj {
        Ok(Obj::scalar(usize::from(annotation_of::<C, KIND>(rt, e.borrow().raw())?)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    congruence::register(rt);
    maps::register(rt);
    nodes::register(rt);
    timestamps::register(rt);
    rt.over_typed("Lean.Meta.Grind.isSimpMatchDiscrsOnly", annotation::<C, 0>());
    rt.over_typed("Lean.Meta.Grind.isSimpMatchDiscrsOnly._boxed", annotation_boxed::<C, 0>());
    rt.over_typed("Lean.Meta.Grind.isPreMatchCond", annotation::<C, 1>());
    rt.over_typed("Lean.Meta.Grind.isPreMatchCond._boxed", annotation_boxed::<C, 1>());
    rt.over_typed("Lean.Meta.Grind.isMatchCond", annotation::<C, 2>());
    rt.over_typed("Lean.Meta.Grind.isMatchCond._boxed", annotation_boxed::<C, 2>());
    rt.over_typed("Lean.Meta.Grind.getSimprocs._redArg", get_simprocs::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?", match_arg::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?", match_args::<C>());
    rt.over_typed("Lean.Meta.Grind.registerParent._redArg", register_parent::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::env::State;

    unsafe fn same(a: O, b: O) {
        unsafe {
            if a == b { return; }
            assert!(!is_scalar(a) && !is_scalar(b));
            assert_eq!(tag(a), tag(b));
            if tag(a) == ARRAY {
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) { same(array_get(a, j), array_get(b, j)); }
            } else if tag(a) == CLOSURE {
                assert_eq!(closure_fun(a), closure_fun(b));
                assert_eq!(closure_arity(a), closure_arity(b));
                assert_eq!(closure_fixed(a), closure_fixed(b));
                for j in 0..closure_fixed(a) { same(*closure_args(a).add(j), *closure_args(b).add(j)); }
            } else if tag(a) == STRING {
                assert_eq!(str_bytes(a), str_bytes(b));
            } else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                assert_eq!(ctor_num_objs(a), ctor_num_objs(b));
                for j in 0..ctor_num_objs(a) { same(ctor_get(a, j), ctor_get(b, j)); }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn annotation_predicates_match_lean_on_exact_partial_and_metadata_spines() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let names = ["isSimpMatchDiscrsOnly", "isPreMatchCond", "isMatchCond"];
            let callbacks: [[lean_rt::typed::Typed<H<Native>>; 2]; 3] = [
                [annotation::<Native, 0>(), annotation_boxed::<Native, 0>()],
                [annotation::<Native, 1>(), annotation_boxed::<Native, 1>()],
                [annotation::<Native, 2>(), annotation_boxed::<Native, 2>()],
            ];
            let functions = names.map(|name| ["", "._boxed"].map(|suffix|
                super::super::fun(rt, &format!("Lean.Meta.Grind.{name}{suffix}"))));
            let argument = super::super::env::State(rt.call(rt.host.hs.expr_ctor[0], &[bx(0) as u64]).unwrap() as O);
            for name in ["Lean.Grind.simpMatchDiscrsOnly", "Lean.Grind.PreMatchCond", "Lean.Grind.MatchCond",
                "Other.Grind.PreMatchCond", "Lean.Other.MatchCond", "Lean.Grind.PreMatchCond.child"] {
                let name = lean_rt::images::mk_name(name);
                let mut nodes = vec![super::super::env::State(rt.call(rt.host.hs.expr_ctor[4], &[name as u64, bx(0) as u64]).unwrap() as O)];
                for _ in 0..5 {
                    let head = nodes.last().unwrap().0;
                    nodes.push(super::super::env::State(rt.call_borrowing(rt.host.hs.expr_ctor[5], &[head as u64, argument.0 as u64]).unwrap() as O));
                }
                for node in nodes {
                    let metadata = super::super::env::State(rt.call_borrowing(rt.host.hs.expr_ctor[10], &[bx(0) as u64, node.0 as u64]).unwrap() as O);
                    for input in [node.0, metadata.0] {
                        for i in 0..3 { for j in 0..2 {
                            let f = functions[i][j];
                            if !rt.fns[f as usize].head.as_ref().unwrap().params[0].borrow { inc(input); }
                            let expected = rt.call_ir(f, &[input as u64]).unwrap();
                            let callback = callbacks[i][j];
                            if callback.sig.params[0] == lean_rt::typed::Pass::Owned { inc(input); }
                            assert_eq!((callback.imp)(rt, &[input as u64]).unwrap(), expected, "{}", names[i]);
                        } }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn argument_spine_matching_preserves_choices_and_reference_counts() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?");
            let dontcare = lean_rt::images::mk_name("[grind_dontcare]");
            let dontcare = rt.call(rt.host.hs.expr_ctor[4], &[dontcare as u64, bx(0) as u64]).unwrap() as O;
            let choice = unsafe { alloc_ctor(0, 4, 0) };
            unsafe { for i in 0..4 { ctor_set(choice, i, bx(0)); } }
            let mut pattern = dontcare;
            inc(pattern);
            let mut term = rt.call(rt.host.hs.expr_ctor[3], &[bx(0) as u64]).unwrap() as O;
            for _ in 0..64 {
                let mut args = vec![bx(0) as u64; rt.arity(f).unwrap()];
                args[0] = choice as u64; args[1] = pattern as u64; args[2] = term as u64;
                let actual = rt.call_borrowing(f, &args).unwrap() as O;
                for (p, &arg) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                }
                let expected = rt.call_ir(f, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), 0); assert_eq!(tag(expected), 0);
                    assert_eq!(ctor_get(ctor_get(actual, 0), 0), choice);
                    assert_eq!(ctor_get(ctor_get(expected, 0), 0), choice);
                }
                dec(actual); dec(expected);
                unsafe { assert_eq!((*choice).rc, 1); }
                inc(dontcare);
                pattern = rt.call(rt.host.hs.expr_ctor[5], &[pattern as u64, dontcare as u64]).unwrap() as O;
                inc(dontcare);
                term = rt.call(rt.host.hs.expr_ctor[5], &[term as u64, dontcare as u64]).unwrap() as O;
            }
            dec(pattern); dec(term); dec(dontcare); dec(choice);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn completed_simprocs_match_lean_and_follow_environment_inputs() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.Meta.Grind.getSimprocs._redArg");
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            unsafe {
                let state = alloc_ctor(0, 9, 0);
                for i in 0..9 { ctor_set(state, i, bx(0)); }
                inc(env); ctor_set(state, 0, env);
                let core_state = alloc_cell(REF, state, bx(0));
                let cold = alloc_ctor(0, 12, 0);
                for i in 0..12 { ctor_set(cold, i, bx(0)); }
                ctor_set(cold, 2, options); ctor_set(cold, 3, bx(1000));
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                let args = [ctx as u64, core_state as u64, 0];
                let expected = rt.call_ir(f, &args).unwrap() as O;
                assert_eq!(tag(expected), 0);
                let first = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, first);
                let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                assert_eq!(ctor_get(first, 0), ctor_get(repeated, 0));
                dec(repeated);
                rt.host.hs.end_declaration();
                rt.host.exts.end_declaration();
                let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                assert_eq!(ctor_get(first, 0), ctor_get(repeated, 0));
                dec(repeated);
                let mut previous = first;
                for change in 0..4 {
                    match change {
                        0 => { let old = ctor_get(cold, 2); ctor_set(cold, 2, copy_ctor(old)); dec(old); }
                        1 => { let old = ctor_get(state, 0); ctor_set(state, 0, copy_ctor(old)); dec(old); }
                        2 => {
                            let helper = rt.host.grind_simprocs.helpers.unwrap()[2];
                            let cell = rt.call(helper, &[]).unwrap() as O;
                            let old = *cell_val(cell); *cell_val(cell) = copy_ctor(old); dec(old);
                        }
                        _ => {
                            let old = rt.host.grind_simprocs.last.as_ref().unwrap().inputs[1];
                            let copy = copy_ctor(old); mark_persistent(copy);
                            let idx = *rt.host.exts.base.iter().find(|(_, value)| value.0 == old).unwrap().0;
                            rt.host.exts.base.insert(idx, State(copy));
                        }
                    }
                    let next = rt.call_borrowing(f, &args).unwrap() as O;
                    same(expected, next);
                    if change == 1 { assert_eq!(ctor_get(previous, 0), ctor_get(next, 0), "identical constant bindings"); }
                    else { assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "input {change}"); }
                    let repeated = rt.call_borrowing(f, &args).unwrap() as O;
                    assert_eq!(ctor_get(next, 0), ctor_get(repeated, 0));
                    dec(repeated); dec(previous); previous = next;
                }
                let read = rt.host.grind_simprocs.last.as_ref().unwrap().constants.iter().find(|read| read.value.is_none()).expect("builtin simproc without a native declaration").name;
                let name = super::super::syntax::native_name(&mut rt.host, read);
                let ty = rt.elab().m.st.prop();
                rt.elab().m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                super::super::env::added_constants(rt, &[name], core_state);
                let next = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, next);
                assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "a queried constant binding changed");
                dec(previous); previous = next;
                let state = *cell_val(core_state);
                let recent = ctor_get(state, 0);
                inc(env); ctor_set(state, 0, env); dec(recent);
                let next = rt.call_borrowing(f, &args).unwrap() as O;
                same(expected, next);
                assert_ne!(ctor_get(previous, 0), ctor_get(next, 0), "the environment hides the new binding");
                dec(previous); previous = next;
                rt.host.grind_simprocs.clear();
                dec(previous); dec(expected); dec(ctx); dec(core_state);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parent_registration_preserves_lean_maps_lists_and_shared_goals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.Meta.Grind.registerParent._redArg");
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = super::super::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
            let goal = rt.call(init, &[]).unwrap() as O;
            unsafe {
                inc(goal);
                let expected = alloc_cell(REF, goal, bx(0));
                let actual = alloc_cell(REF, goal, bx(0));
                let mut pool = Vec::new();
                for i in 0..64 {
                    let name = lean_rt::images::mk_name(&format!("Parents.x{}", i % 17));
                    pool.push(rt.call(rt.host.hs.expr_ctor[1], &[name as u64]).unwrap() as O);
                }
                let mut versions = Vec::new();
                for i in 0..800 {
                    let parent = pool[(i * 7 + i / 13) % pool.len()];
                    let child = pool[(i * 11 + i / 7) % pool.len()];
                    let result = rt.call_borrowing(f, &[parent as u64, child as u64, expected as u64, 0]).unwrap() as O;
                    dec(result);
                    inc(parent); inc(child);
                    let result = (register_parent::<Native>().imp)(rt, &[parent as u64, child as u64, actual as u64, 0]).unwrap() as O;
                    dec(result);
                    same(*cell_val(expected), *cell_val(actual));
                    if i % 31 == 0 {
                        let (a, b) = (*cell_val(expected), *cell_val(actual));
                        inc(a); inc(b); versions.push((a, b));
                    }
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                for p in pool { dec(p); }
                dec(actual); dec(expected);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
