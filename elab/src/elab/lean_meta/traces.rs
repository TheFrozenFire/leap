//! Native trace sites keep Lean's contextual messages until the enclosing command logs them.
use super::*;
use crate::expr::{BI, Expr};
use crate::name::Name;
use crate::syntax::Syntax;

#[derive(Default)]
pub(in crate::elab) struct Traces(Option<Box<Captured>>);

#[derive(Default)]
struct Captured {
    entries: Vec<env::State>,
    objects: handles::Objects,
}

pub(in crate::elab) enum Part<'a> {
    Text(&'a str),
    Name(Name),
    ConstName(Name),
    Names(&'a [Name]),
    Indent(Expr),
    Syntax(&'a Syntax),
    Binder(BI),
    Defaults(Vec<(Name, bool, Expr)>),
}

impl Part<'_> {
    fn object<C: Core>(&self, host: &mut MetaHost<C>) -> O {
        let arr = lean_rt::prims::array::mk_array;
        let (tag, field) = match *self {
            Self::Text(s) => (0, mk_string(s)),
            Self::Name(n) => (1, syntax::lean_name(host, n)),
            Self::ConstName(n) => (2, syntax::lean_name(host, n)),
            Self::Names(ns) => (3, arr(&ns.iter().map(|&n| syntax::lean_name(host, n)).collect::<Vec<_>>())),
            Self::Indent(e) => (4, handles::expr(host, e)),
            Self::Syntax(s) => (5, syntax::to_lean(host, s)),
            Self::Binder(bi) => {
                let o = unsafe { alloc_ctor(6, 0, 1) };
                unsafe { *ctor_scalar(o, 0, 0) = bi as u8; }
                return o;
            }
            Self::Defaults(ref ds) => {
                let ds = ds.iter().map(|&(n, tactic, e)| {
                    let value = syntax::mk(u8::from(tactic), &[handles::expr(host, e)]);
                    syntax::mk(0, &[syntax::lean_name(host, n), value])
                }).collect::<Vec<_>>();
                (7, arr(&ds))
            }
        };
        syntax::mk(tag, &[field])
    }
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn structure_trace(&mut self, parts: &[Part<'_>]) -> crate::meta::R<()> {
        if !self.m.opts().trace_structure { return Ok(()); }
        self.capture_trace("Elab.structure", parts)
    }

    pub(in crate::elab) fn capture_trace(&mut self, class: &str, parts: &[Part<'_>]) -> crate::meta::R<()> {
        let name = self.m.n(class);
        let reference = self.get_ref().clone();
        let ctx = self.m.lctx();
        let mut roots = Vec::new();
        for p in parts {
            match p {
                Part::Indent(e) => roots.push(*e),
                Part::Defaults(ds) => roots.extend(ds.iter().map(|d| d.2)),
                _ => {}
            }
        }
        let meta = Meta::<C>::get().ok_or_else(|| crate::meta::Ex::error("tracing requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let caller = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, &reference, ctx, &roots, |rt, spec| {
            let parts = parts.iter().map(|p| p.object(&mut rt.host)).collect::<Vec<_>>();
            let parts = env::State(lean_rt::prims::array::mk_array(&parts));
            let f = fun(rt, "Leap.structureTrace");
            let name = env::State(syntax::lean_name(&mut rt.host, name));
            rt.call_borrowing(f, &[spec as u64, name.0 as u64, parts.0 as u64, bx(0) as u64])
        }).and_then(|value| {
            let captured = self.traces.0.get_or_insert_with(Default::default);
            captured.entries.push(env::State(captured.objects.copy(rt, value.0)?));
            Ok(())
        });
        rt.host.elab = caller;
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(in crate::elab) fn flush_traces(&mut self, reference: &Syntax, traces: Traces) -> crate::meta::R<()> {
        let Some(traces) = traces.0 else { return Ok(()) };
        let meta = Meta::<C>::get().expect("the layer that captured the traces");
        let rt = &mut meta.rt;
        let caller = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, reference, self.m.lctx(), &[], |rt, spec| {
            let entries = traces.entries.into_iter().map(env::State::into_object).collect::<Vec<_>>();
            let entries = env::State(lean_rt::prims::array::mk_array(&entries));
            let f = fun(rt, "Leap.flushNativeTraces");
            rt.call_borrowing(f, &[spec as u64, entries.0 as u64, bx(0) as u64])
        });
        rt.host.elab = caller;
        result.map(drop).map_err(|Trap(s)| crate::meta::Ex::error(s))
    }
}
