//! Run source-defined do element handlers with the enclosing term elaborator's state.
use super::{Elab, InternalException, Meta, MetaHost, StructuredMessage, boundary, env, frame, register_pending, syntax};
use crate::core::Core;
use crate::elab::do_elab::ControlInfo;
use crate::expr::Expr;
use crate::meta::{Ex, R};
use crate::syntax::Syntax;
use lean_rt::interp::{R as RuntimeResult, Rt, Trap};
use lean_rt::obj::*;

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn registered_do_control_info(&mut self, stx: &Syntax) -> R<ControlInfo> {
        self.run_do_handler(stx, &[], |rt, spec| {
            let f = rt.find_str("Leap.runDoControlInfo").ok_or_else(|| Trap("missing do control info entry point".into()))?;
            rt.call_borrowing(f, &[spec as u64, bx(0) as u64])
        }, |rt, value| unsafe {
            let reassigns = boundary::objs(ctor_get(value, 1)).iter().map(|&n| syntax::native_name(&mut rt.host, n)).collect();
            Ok(ControlInfo {
                num_regular_exits: {
                    let count = ctor_get(value, 0);
                    if is_scalar(count) { unbx(count).min(2) as u8 } else { 2 }
                },
                reassigns,
                breaks: *ctor_scalar(value, 2, 0) != 0,
                continues: *ctor_scalar(value, 2, 1) != 0,
                returns_early: *ctor_scalar(value, 2, 2) != 0,
                no_fallthrough: *ctor_scalar(value, 2, 3) != 0,
            })
        })
    }

    fn run_do_handler<T>(&mut self, reference: &Syntax, roots: &[Expr],
        run: impl FnOnce(&mut Rt<MetaHost<C>>, O) -> RuntimeResult<u64>,
        decode: impl FnOnce(&mut Rt<MetaHost<C>>, O) -> RuntimeResult<T>,
    ) -> R<T> {
        let meta = Meta::<C>::get().ok_or_else(|| Ex::error("do element handler requires the Lean runtime"))?;
        let rt = &mut meta.rt;
        let outer_elab = std::mem::replace(&mut rt.host.elab, self);
        let versions = rt.host.sync.suspend();
        let ctx = self.m.lctx();
        let transparency = self.m.transparency();
        let core_state = rt.host.core_state;
        if let Some(cell) = core_state { frame::take_macro_scope(cell); }
        let trap = |Trap(s)| Ex::error(s);
        let result = (|| {
            let stx = syntax::to_lean(&mut rt.host, reference);
            let epoch0 = rt.host.exts.epoch;
            let spec = frame::Owned(frame::spec(rt, frame::FrameIn { lctx: ctx, roots, ref_stx: stx, command: false }).map_err(trap)?);
            let mark = rt.host.term_states.roots();
            let out = run(rt, spec.0);
            rt.host.term_states.end_roots(mark);
            let env0 = env::State::retain(unsafe { ctor_get(spec.0, frame::SPEC_ENV) });
            let ran = frame::finish(rt, &env0, out.map_err(trap)? as O, epoch0).map_err(trap)?;
            let levels = unsafe { ctor_get(ran.out.0, frame::OUT_LEVEL_NAMES) };
            self.level_names = frame::decode_levels(rt, levels);
            register_pending(rt, unsafe { ctor_get(ran.out.0, frame::OUT_PENDING) }).map_err(trap)?;
            match ran.result {
                Ok(value) => decode(rt, value).map_err(trap),
                Err(kind) => {
                    let exception = unsafe { ctor_get(ctor_get(ran.out.0, 0), 0) };
                    Err(match kind {
                        frame::Thrown::Postpone => Ex::Postpone,
                        frame::Thrown::Stuck => Ex::Stuck,
                        frame::Thrown::Abort => Ex::Abort,
                        frame::Thrown::AbortTerm => Ex::AbortTerm,
                        frame::Thrown::AbortTactic => Ex::AbortTactic,
                        frame::Thrown::AutoBound(n) => Ex::AutoBound(n),
                        frame::Thrown::Error(text) => {
                            let (reference, data) = unsafe { (ctor_get(exception, 0), ctor_get(exception, 1)) };
                            let data = StructuredMessage::retained(rt, data).map_err(trap)?;
                            let mut msg = crate::meta::ErrMsg::from(text).with_structure(data);
                            msg.set_ref(&syntax::of_lean(&mut rt.host, reference));
                            Ex::Error(msg)
                        }
                        other => Ex::Internal(InternalException {
                            name: super::thrown_message(rt, other),
                            value: env::State(env::retain_value(rt, exception).map_err(trap)?),
                        }),
                    })
                }
            }
        })();
        self.m.set_lctx(ctx);
        self.m.set_transparency(transparency);
        if let Some(cell) = core_state { frame::give_macro_scope(cell); }
        rt.host.sync.resume(versions);
        rt.host.elab = outer_elab;
        result
    }
}
