//! Grind's nested-subsingleton traversal, with Lean's pointer map and binder/preprocessing helpers.
use super::*;
use super::raw::*;
use lean_rt::interp::Own;
use lean_rt::typed::arg;

/// Insert `e ↦ value` into the pointer map the `ST.Ref` `cell` holds.
fn cache<C: Core>(rt: &mut Rt<H<C>>, cell: Ref, e: Ref, value: Obj) {
    let map = cell.cell_replace(rt, Obj::scalar(0));
    cell.cell_replace(rt, sharing::pointer_insert(map, e.to_owned(), value));
}

pub(super) fn visit<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, map) = unsafe { (arg(a, 0), arg(a, 1)) };
    let fs = rt.host.fns.grind_mark;
    if rt.call_borrowing(fs[0], &[e.raw() as u64])? != 0 { return done(io_ok(e.to_owned())); }
    if let Some(value) = sharing::pointer_find(map.cell(rt), e) {
        return done(io_ok(value.to_owned()));
    }
    let mut args = [0; 12];
    args.copy_from_slice(a);
    let mut classify_args = [0; 6];
    classify_args[0] = e.raw() as u64;
    classify_args[1..].copy_from_slice(&a[7..]);
    let classified = owned(rt.call_borrowing(fs[1], &classify_args))?;
    if classified.borrow().tag() != 0 { return done(classified); }
    let classification = classified.borrow().field(0);
    let kind = classification.obj_tag();
    if kind != 0 {
        args[0] = classification.field(0).raw() as u64;
        let preprocessed = rt.call_borrowing(fs[2], &args);
        drop(classified);
        let preprocessed = owned(preprocessed)?;
        if preprocessed.borrow().tag() != 0 { return done(preprocessed); }
        let constant = owned(rt.call_borrowing(fs[if kind == 1 { 5 } else { 6 }], &[]))?;
        let argument = preprocessed.borrow().field(0);
        let f = apply(rt, term_obj(constant), &[term(argument), term(e)])?.erase();
        cache(rt, map, e, f.clone());
        return done(io_ok(f));
    }
    drop(classified);
    let t = tag_of(rt, e)?;
    let value = match t {
        APP => {
            let mut head = e;
            let mut children = Vec::new();
            while tag_of(rt, head)? == APP {
                children.push(field(rt, head, 1)?);
                head = field(rt, head, 0)?;
            }
            let mut values = Vec::with_capacity(children.len());
            let mut changed = false;
            for &child in children.iter().rev() {
                args[0] = child.raw() as u64;
                let result = owned(visit(rt, &args))?;
                if result.borrow().tag() != 0 { return done(result); }
                let value = result.borrow().field(0).to_owned();
                drop(result);
                changed |= !child.same(value.borrow());
                values.push(value);
            }
            let result = if changed {
                let values: Vec<E> = values.iter().map(|v| term(v.borrow())).collect();
                apply(rt, term_obj(head.to_owned()), &values).map(Obj::erase)
            } else { Ok(e.to_owned()) };
            drop(values);
            result?
        }
        PROJ | MDATA => {
            let index = if t == PROJ { 2 } else { 1 };
            let child = field(rt, e, index)?;
            args[0] = child.raw() as u64;
            let result = owned(visit(rt, &args))?;
            if result.borrow().tag() != 0 { return done(result); }
            let value = result.borrow().field(0);
            let rebuilt = if value.same(child) { Ok(e.to_owned()) } else {
                let mut fields = smallvec::SmallVec::<[Obj; 3]>::new();
                for i in 0..index { fields.push(field(rt, e, i)?.to_owned()); }
                fields.push(value.to_owned());
                build(rt, t, fields, &[])
            };
            drop(result);
            rebuilt?
        }
        FORALL | LAM => {
            let result = owned(rt.call_borrowing(fs[if t == FORALL { 3 } else { 4 }], a))?;
            if result.borrow().tag() != 0 { return done(result); }
            result.borrow().field(0).to_owned()
        }
        _ => return done(io_ok(e.to_owned())),
    };
    cache(rt, map, e, value.clone());
    done(io_ok(value))
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.markNestedSubsingletons.visit", visit, Own::Borrow);
}
