//! Transfer native reduction events into Lean's Meta.Diagnostics at the end of a Meta call or scope.
use super::*;
use crate::meta::diagnostics::Reduction;

fn counters<C: Core>(rt: &mut Rt<MetaHost<C>>, counts: rustc_hash::FxHashMap<Name, u64>) -> Obj {
    Obj::array(counts.into_iter().map(|(name, count)| {
        let name = syntax::lean_name(&mut rt.host, name);
        let name = unsafe { Ref::from_raw(name) }.to_owned();
        let count = unsafe { Obj::from_raw(lean_rt::prims::num::mk_nat_u64(count)) };
        Obj::ctor(0, [name, count], 0)
    }))
}

pub(super) fn publish<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: O, reduction: Reduction) -> lean_rt::interp::R<()> {
    if reduction.is_empty() { return Ok(()); }
    let unfolded = counters(rt, reduction.unfolded);
    let axioms = counters(rt, reduction.axioms);
    let f = fun(rt, "Leap.addNativeReductionDiagnostics");
    let st = unsafe { *cell_val(cell) };
    let updated = rt.call_borrowing(f, &[st as u64, unfolded.borrow().raw() as u64, axioms.borrow().raw() as u64])?;
    unsafe { *cell_val(cell) = updated as O; }
    dec(st);
    Ok(())
}

/// A fresh interpreted frame carries its unreported reductions back to the enclosing native state.
pub(super) fn collect<C: Core>(rt: &mut Rt<MetaHost<C>>, reduction: O) {
    if is_scalar(reduction) { return; }
    unsafe {
        let pair = ctor_get(reduction, 0);
        let decode = |rt: &mut Rt<MetaHost<C>>, array: O| {
            (0..array_size(array)).map(|i| {
                let p = array_get(array, i);
                let name = syntax::native_name(&mut rt.host, ctor_get(p, 0));
                (name, lean_rt::prims::num::nat_u64(ctor_get(p, 1)))
            }).collect::<Vec<_>>()
        };
        let unfolded = decode(rt, ctor_get(pair, 0));
        let axioms = decode(rt, ctor_get(pair, 1));
        let native = rt.host.elab().m.reduction_diagnostics();
        for (name, count) in unfolded {
            *native.unfolded.entry(name).or_default() += count;
        }
        for (name, count) in axioms {
            *native.axioms.entry(name).or_default() += count;
        }
    }
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn report_reduction_diagnostics(&mut self) -> R<()> {
        if !self.m.opts().diagnostics || self.m.reduction_diagnostics().is_empty() { return Ok(()); }
        let reduction = std::mem::take(self.m.reduction_diagnostics());
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let meta = Meta::<C>::get().ok_or_else(|| crate::meta::Ex::error("reduction diagnostics require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let caller = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
            let unfolded = counters(rt, reduction.unfolded);
            let axioms = counters(rt, reduction.axioms);
            let f = fun(rt, "Leap.reportNativeReductionDiagnostics");
            rt.call_borrowing(f, &[spec as u64, unfolded.borrow().raw() as u64, axioms.borrow().raw() as u64, bx(0) as u64])
        });
        rt.host.elab = caller;
        result.map(drop).map_err(|Trap(msg)| crate::meta::Ex::error(msg))
    }
}
