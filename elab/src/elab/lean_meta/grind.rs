//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
use super::{MetaHost, owned, terms};
use crate::core::Core;
use lean_rt::{interp::{R, Rt}, obj::*, typed::{Erased, Fun}, view::{IoResult, List, Opt, StRef}, views::{self as lean, ExprView}};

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
            let builtin = super::env::State::reference_value(builtin_ref);
            let options = ctor_get(ctor_get(a[0] as O, 0), 2);
            let inputs = [ctor_get(seval, 0), declarations.0, builtin.0, options];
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
    if let ExprView::Bvar(v) = unsafe { Ref::from_raw(p).cast::<lean::Expr>() }.view(rt)? {
        let idx = v.de_bruijn_index(rt)?.raw();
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
            if let ExprView::Bvar(v) = unsafe { Ref::from_raw(p).cast::<lean::Expr>() }.view(rt)? {
                let idx = v.de_bruijn_index(rt)?.raw();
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
    let (mut pattern, mut term) = unsafe {
        (Ref::from_raw(a[1] as O).cast::<lean::Expr>(), Ref::from_raw(a[2] as O).cast::<lean::Expr>())
    };
    let mut choice = a[0] as O;
    inc(choice);
    let result = (|| {
        let mut args = a.to_vec();
        while let ExprView::App(p) = pattern.view(rt)? {
            args[0] = choice as u64;
            let ExprView::App(t) = term.view(rt)? else {
                // Lean's app projections supply the diagnostic for a malformed application spine.
                args[1] = pattern.raw() as u64;
                args[2] = term.raw() as u64;
                return rt.fallback(&args);
            };
            args[1] = p.arg(rt)?.raw() as u64;
            args[2] = t.arg(rt)?.raw() as u64;
            let out = rt.call_borrowing(rt.host.fns.ematch[8], &args)? as O;
            if unsafe { tag(out) } != 0 || is_scalar(unsafe { ctor_get(out, 0) }) { return Ok(out as u64); }
            let next = unsafe { ctor_get(ctor_get(out, 0), 0) };
            inc(next); dec(out); dec(choice); choice = next;
            pattern = p.fn_(rt)?;
            term = t.fn_(rt)?;
        }
        Ok(some_choice(choice))
    })();
    dec(choice);
    result
}

struct ExprKeys;

impl<T> super::phm::Keys<T> for ExprKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<T>) -> Result<u64, Self::Error> { Ok((key.addr() >> 3) as u64) }
    fn equal(&mut self, key: Ref<T>, other: Ref<T>) -> Result<bool, Self::Error> { Ok(key.same(other)) }
}

/// Lean's `ParentSet.insert`: retain its list order and its expression equality.
fn parent_insert<C: Core>(rt: &mut Rt<H<C>>, parents: Ref<List<lean::Expr>>, parent: Ref<lean::Expr>) -> R<Obj<List<lean::Expr>>> {
    for existing in parents.iter() {
        if terms::eq(rt, parent, existing, false)? { return Ok(parents.to_owned()); }
    }
    Ok(Obj::<List<lean::Expr>>::cons(parent.to_owned(), parents.to_owned()))
}

lean_rt::prim! {
    /// `GoalM`'s reduced argument form: parent, child, goal reference, world.
    fn register_parent[C: Core](rt: H<C>, parent: Obj<lean::Expr>, child: Obj<lean::Expr>, goal_ref: Ref<StRef<lean::GrindGoal>>, _w: Erased) -> Obj<IoResult<Any>> {
        let goal = goal_ref.get(rt).to_owned();
        let root_fn: Fun<(Ref<lean::GrindGoal>, Ref<lean::Expr>), Obj<Opt<lean::Expr>>> = rt.typed_fn(rt.host.fns.grind_root);
        let found = rt.call_fn(root_fn, (goal.borrow(), child.borrow()))?;
        let root = found.borrow().get().unwrap_or(child.borrow()).to_owned();
        let map = goal.borrow().to_goal_state().parents();
        let hash = (root.borrow().addr() >> 3) as u64;
        let old = super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(root.borrow().same(other)))
            .unwrap().map(|(_, value)| value.to_owned()).unwrap_or_else(|| Obj::<List<lean::Expr>>::list_of(std::iter::empty()));
        let parents = parent_insert(rt, old.borrow(), parent.borrow())?;
        goal_ref.modify(rt, |goal| {
            let mut goal = goal.into_mut();
            let mut state = goal.take_to_goal_state().into_mut();
            let map = super::phm::phm_insert(&mut ExprKeys, state.take_parents(), hash, 1, root, parents).unwrap();
            state.set_parents(map);
            goal.set_to_goal_state(state.into_obj());
            (goal.into_obj(), ())
        })?;
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

/// The grind annotations tested by its expression traversals are exact application spines; metadata
/// is not transparent to `Expr.isAppOfArity`.
fn annotation_of<C: Core, const KIND: u8>(rt: &mut Rt<H<C>>, mut head: Ref<lean::Expr>) -> R<bool> {
    let (name, arity): (&[u8], _) = match KIND {
        0 => (b"simpMatchDiscrsOnly", 2),
        1 => (b"PreMatchCond", 1),
        2 => (b"MatchCond", 1),
        _ => unreachable!(),
    };
    for _ in 0..arity {
        let ExprView::App(app) = head.view(rt)? else { return Ok(false); };
        head = app.fn_(rt)?;
    }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(false); };
    Ok(congruence::named(constant.decl_name(rt)?, &[name, b"Grind", b"Lean"]))
}

lean_rt::prim! {
    fn annotation[C: Core, const KIND: u8](rt: H<C>, e: Ref<lean::Expr>) -> bool {
        annotation_of::<C, KIND>(rt, e)
    }
}

lean_rt::prim! {
    fn annotation_boxed[C: Core, const KIND: u8](rt: H<C>, e: Obj<lean::Expr>) -> Obj {
        Ok(Obj::scalar(usize::from(annotation_of::<C, KIND>(rt, e.borrow())?)))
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
mod tests;
