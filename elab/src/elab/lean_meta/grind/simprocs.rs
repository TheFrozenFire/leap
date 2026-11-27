//! Cached grind simprocs built from immutable environment inputs.
use super::*;

/// The completed grind simproc table, keyed by its immutable environment inputs. Its keys and closed procedures
/// contain no declaration-local expressions, so the table can be shared by declarations of the module.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct Simprocs {
    pub(super) helpers: Option<[u32; 3]>,
    pub(super) last: Option<SimprocTable>,
    reading: Option<Vec<ConstantRead>>,
}

pub(super) struct SimprocTable {
    pub(super) inputs: [O; 4],
    pub(super) constants: Vec<ConstantRead>,
    pub(super) result: O,
}

pub(super) struct ConstantRead {
    pub(super) name: O,
    pub(super) value: Option<O>,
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
            let fs = ["Lean.Meta.Simp.getSEvalSimprocs", "Lean.Meta.Simp.simprocDeclExt", "Lean.Meta.Simp.builtinSimprocDeclsRef"].map(|n| super::super::fun(rt, n));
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
            let Some(declarations) = super::super::env::built_state(rt, ctor_get(decl_ext, 0), env)? else {
                return rt.fallback(a);
            };
            let builtin_ref = rt.call(helpers[2], &[])? as O;
            let builtin = super::super::env::State::reference_value(builtin_ref);
            let options = ctor_get(ctor_get(a[0] as O, 0), 2);
            let inputs = [ctor_get(seval, 0), declarations.0, builtin.0, options];
            let previous = rt.host.grind_simprocs.last.take();
            if let Some(table) = previous {
                let mut same = table.inputs == inputs;
                if same {
                    for read in &table.constants {
                        if super::super::env::lookup_constant(rt, env, read.name)?.as_ref().map(|c| c.0) != read.value { same = false; break; }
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


pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.Meta.Grind.getSimprocs._redArg", get_simprocs::<C>());
}
