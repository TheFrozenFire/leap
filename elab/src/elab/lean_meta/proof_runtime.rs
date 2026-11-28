//! A proof worker's Lean runtime, linked to the command thread's initialized imports.
use super::{IMPORTS, Meta, MetaHost, STAGE0, env, lend};
use crate::elab::Elab;
use crate::meta::Meta as NativeMeta;
use lean_rt::images::Images;
use lean_rt::interp::{InitializedConstants, SharedImports, Trap};
use rustc_hash::FxHashMap;

pub(in crate::elab) struct ProofRuntime {
    path: String,
    images: Images,
    expected_extensions: FxHashMap<usize, String>,
    initialized: InitializedConstants,
    imports_directory: SharedImports<MetaHost<NativeMeta>>,
    imports: Option<Vec<String>>,
    stage0: bool,
}

impl ProofRuntime {
    /// Capture the immutable program and initialized import values while the command runtime is entered.
    pub(in crate::elab) fn capture(e: &mut Elab<NativeMeta>) -> Result<Self, String> {
        let path = super::runtime_search_path().ok_or("no Lean runtime search path")?;
        let mut meta = Meta::<NativeMeta>::enter(e).ok_or("no Lean meta layer")?;
        let rt = &mut meta.rt;
        let expected_extensions = env::extension_names(rt).map_err(|Trap(error)| error)?;
        Ok(Self {
            path,
            images: rt.host.im.clone(),
            expected_extensions,
            initialized: rt.initialized_constants(),
            imports_directory: rt.shared_imports(),
            imports: IMPORTS.with(|imports| imports.borrow().clone()),
            stage0: rt.host.stage0,
        })
    }

    /// Install one runtime on the proof thread before constructing its elaborator.
    pub(in crate::elab) fn install(self) -> Result<lend::WorkerRuntimeLifetime, String> {
        IMPORTS.with(|value| value.replace(self.imports));
        STAGE0.set(self.stage0);
        let mut meta = Meta::<NativeMeta>::from_initialized_images(
            &self.path,
            self.images,
            self.initialized,
            self.imports_directory,
        );
        let actual = env::extension_names(&mut meta.rt).map_err(|Trap(error)| error)?;
        if actual != self.expected_extensions {
            return Err("proof runtime's extension indices differ".into());
        }
        Ok(lend::install_worker_runtime(meta))
    }
}

#[cfg(test)]
mod tests {
    use super::ProofRuntime;

    #[test]
    fn proof_runtime_packet_crosses_threads() {
        fn assert_send<T: Send>() {}
        assert_send::<ProofRuntime>();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn initialized_runtime_enters_on_a_proof_thread() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::env::{Env, Store};
                use crate::info::Info;
                use crate::meta::Meta as NativeMeta;

                super::super::set_imports(&["Lean".into()]);
                let fresh = || {
                    Elab::new(NativeMeta::new(
                        Store::empty(),
                        Env::new(Vec::new()),
                        Info::default(),
                    ))
                };
                let mut main = fresh();
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let imports = {
                    let layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    layer.rt.host.im.modules().as_ptr() as usize
                };
                let worker = ProofWorker::start_native(runtime, fresh).unwrap();
                let result = worker
                    .submit(move |e| {
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        assert_eq!(layer.rt.host.im.modules().as_ptr() as usize, imports);
                        super::env::extension_names(&mut layer.rt).unwrap().len()
                    })
                    .unwrap();
                assert_ne!(result.recv().unwrap(), 0);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn local_context_round_trip_over_mapped_imports() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::branch_terms::{BranchTerms, TermRoots};
                use crate::core::Core;
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::expr::{BI, E};
                use crate::meta::{MKind, Meta as NativeMeta, branch::BranchContext};

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                let imported = main.m.env.len();
                assert_ne!(imported, 0);
                let name = main.m.st.names.of("proof.worker.local");
                let nat = main.m.st.names.of("Nat");
                let ty = main.m.st.cnst(nat, &[]);
                let local = main.m.push_local(name, ty, None, BI::Default, false);
                let fvar_id = main.m.fvar_id(local);
                let goal = main.m.new_mvar_in(ty, main.m.lctx(), MKind::Natural, name);
                let E::MVar(goal_id) = main.m.st.get(goal) else {
                    unreachable!()
                };
                main.m.assign(goal_id, local);
                let packet = BranchContext::capture(
                    &main.m,
                    TermRoots {
                        names: vec![name],
                        levels: Vec::new(),
                        exprs: vec![goal],
                    },
                );
                let graph = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    let handle = super::super::handles::expr(&mut layer.rt.host, goal);
                    let pure = lean_rt::obj::Obj::ctor(0, [lean_rt::obj::Obj::scalar(12)], 0);
                    lean_rt::obj::mark_persistent(pure.borrow().raw());
                    let root = lean_rt::obj::Obj::ctor(0, [handle, pure.clone()], 0);
                    let address = root.borrow().field(0).raw() as usize;
                    let packet = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[root.borrow().raw()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    let repeated = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[root.borrow().raw()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    assert!(repeated.reuses(pure.borrow().raw()));
                    let lasting_handle = super::super::handles::expr(&mut layer.rt.host, ty);
                    let lasting = lean_rt::obj::Obj::ctor(0, [lasting_handle], 0);
                    lean_rt::obj::mark_persistent(lasting.borrow().raw());
                    let lasting_address = lasting.borrow().field(0).raw() as usize;
                    let lasting_packet = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[lasting.borrow().raw()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    (packet, repeated, address, pure.borrow().raw() as usize, lasting_packet, lasting_address)
                };
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let worker =
                    ProofWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot)))
                        .unwrap();
                let result = worker
                    .submit(move |e| {
                        assert_eq!(e.m.env.len(), imported);
                        let roots = packet.replay(&mut e.m);
                        assert_eq!(e.m.st.names.display(roots.names[0]), "proof.worker.local");
                        assert_eq!(e.m.massign[goal_id as usize], Some(e.m.st.fvar(fvar_id)));
                        let (graph, repeated_graph, source_handle, pure, lasting_graph, lasting_handle) = graph;
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        let copied = graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        let child = copied[0].borrow().field(0);
                        assert_ne!(child.raw() as usize, source_handle);
                        let repeated = repeated_graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        assert_eq!(repeated[0].borrow().field(1).raw() as usize, pure);
                        assert_ne!(repeated[0].borrow().field(0).raw() as usize, source_handle);
                        let (_, copied_id) = super::super::handles::handle_id(child).unwrap();
                        let lasting = lasting_graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        let lasting_child = lasting[0].borrow().field(0);
                        assert_ne!(lasting_child.raw() as usize, lasting_handle);
                        let (_, lasting_id) = super::super::handles::handle_id(lasting_child).unwrap();
                        drop(layer);
                        assert_eq!(e.m.st.get(crate::expr::Expr(copied_id)), E::MVar(goal_id));
                        assert!(matches!(e.m.st.get(crate::expr::Expr(lasting_id)), E::Const(_, _)));
                        BranchTerms::capture(&e.m.st, &roots)
                    })
                    .unwrap()
                    .recv()
                    .unwrap();
                let roots = result.replay(&mut main.m.st);
                assert_eq!(
                    main.m.st.names.display(roots.names[0]),
                    "proof.worker.local"
                );
                assert_eq!(main.m.st.get(roots.exprs[0]), E::MVar(goal_id));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn extension_states_install_with_a_checked_environment() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::meta::Meta as NativeMeta;
                use crate::name::Name;
                use lean_rt::obj::{ctor_get, task_result};

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                let states = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    super::env::BranchExtensionStates::capture(&mut layer.rt).unwrap()
                };
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let worker = ProofWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot))).unwrap();
                worker.submit(move |e| {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    states.install(&mut layer.rt).unwrap();
                    let environment = super::env::environment(&mut layer.rt, Name::ANON).unwrap();
                    let checked = unsafe { task_result(ctor_get(environment.0, 2)) };
                    assert!(!checked.is_null());
                }).unwrap().recv().unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
