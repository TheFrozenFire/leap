//! Proof-body signature transport, worker execution, and differential oracle verification.
#![forbid(unsafe_code)]
use super::branch_result::{BranchElaborated, BranchModuleDelta, BranchRealizationMemo};
use super::branch_scope::{BranchExtensionScope, BranchNativeScope};
use super::decl::{AsyncProofCommit, BranchBodyInputs, DeclBodyInputs, Elaborated};
use super::lean_meta::{self, BranchExtensionStates, BranchScopeOptions, ProofRuntime, SavedOptions};
use super::proof_worker::ProofWorker;
use super::Elab;
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::meta::{Ex, Meta as NativeMeta, ProofModuleBase, R};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::sync::Arc;
use std::time::Instant;

/// Commit metadata transported alongside a theorem body so the worker validates against the signature.
struct BranchCommitInputs {
    terms: BranchTerms,
    lparam_count: usize,
    decl: BranchSyntax,
    decl_id: BranchSyntax,
    fun_local: Option<u32>,
    fun_lctx: crate::meta::Ctx,
    info_enabled: bool,
}

impl BranchCommitInputs {
    fn capture(commit: &AsyncProofCommit, m: &NativeMeta, source: &std::rc::Rc<str>) -> Self {
        let mut names = commit.lparams.clone();
        let lparam_count = names.len();
        names.push(commit.decl_name);
        let roots = TermRoots { names, levels: Vec::new(), exprs: vec![commit.ty] };
        Self {
            terms: BranchTerms::capture(&m.st, &roots),
            lparam_count,
            decl: BranchSyntax::capture(&commit.decl, &m.st, source),
            decl_id: BranchSyntax::capture(&commit.decl_id, &m.st, source),
            fun_local: commit.fun_local,
            fun_lctx: commit.fun_lctx,
            info_enabled: commit.info_enabled,
        }
    }

    fn replay(self, m: &mut NativeMeta) -> AsyncProofCommit {
        let roots = self.terms.replay(&mut m.st);
        let lparams = roots.names[..self.lparam_count].to_vec();
        let decl_name = roots.names[self.lparam_count];
        let ty = roots.exprs[0];
        AsyncProofCommit {
            lparams,
            ty,
            decl_name,
            decl: self.decl.replay(&mut m.st),
            decl_id: self.decl_id.replay(&mut m.st),
            fun_local: self.fun_local,
            fun_lctx: self.fun_lctx,
            info_enabled: self.info_enabled,
        }
    }
}

/// Complete theorem signature and module state needed to elaborate one eligible proof body on a worker thread.
pub(super) struct BranchProofSignature {
    module: BranchModuleDelta,
    native_scope: BranchNativeScope,
    realization_memo: BranchRealizationMemo,
    extension_scope: BranchExtensionScope,
    options: BranchScopeOptions,
    extension_states: BranchExtensionStates,
    body: BranchBodyInputs,
    commit: BranchCommitInputs,
    decl_terms: BranchTerms,
    scope_level_count: usize,
    level_count: usize,
    extra_level_count: usize,
    aux_rec_fvars: Vec<u32>,
    section_fvar_count: usize,
    next_param_idx: u32,
    exporting: bool,
    in_example: bool,
}

pub(super) struct CaptureTiming {
    pub mod_delta_us: u64,
    pub ext_states_us: u64,
    pub other_us: u64,
}

impl BranchProofSignature {
    pub(super) fn capture(
        e: &mut Elab<NativeMeta>,
        body: &DeclBodyInputs,
        commit: &AsyncProofCommit,
    ) -> Result<(Self, CaptureTiming), String> {
        let t0 = Instant::now();
        let module = BranchModuleDelta::at_signature(e);
        let t1 = Instant::now();
        let native_scope = BranchNativeScope::capture(&e.scope, &e.m.st, &e.m.info, &e.file_text)?;
        let realization_memo = BranchRealizationMemo::capture(e)?;
        let t2 = Instant::now();
        let (options, extension_scope, extension_states) = lean_meta::with_proof_runtime(e, |rt| {
            let options = BranchScopeOptions::capture(rt).map_err(|lean_rt::interp::Trap(message)| message)?;
            let extension_scope = lean_meta::capture_proof_scope(rt);
            let extension_states = BranchExtensionStates::capture(rt)?;
            Ok::<_, String>((options, extension_scope, extension_states))
        }).ok_or("proof signature has no Lean runtime")??;
        let t3 = Instant::now();
        let body_pkt = BranchBodyInputs::capture(body, &e.m, &e.file_text);
        let commit_pkt = BranchCommitInputs::capture(commit, &e.m, &e.file_text);
        let mut names = vec![e.decl_name, e.decl_short];
        let scope_level_count = e.scope_level_names.len();
        names.extend(e.scope_level_names.iter().copied());
        let level_count = e.level_names.len();
        names.extend(e.level_names.iter().copied());
        let extra_level_count = e.extra_level_names.len();
        names.extend(e.extra_level_names.iter().copied());
        let mut aux_rec_fvars = Vec::with_capacity(e.aux_rec_decls.len());
        for &(fv, n) in e.aux_rec_decls.iter() {
            aux_rec_fvars.push(fv);
            names.push(n);
        }
        let section_fvar_count = e.section_fvars.len();
        let mut exprs = Vec::with_capacity(section_fvar_count + e.expr_stx.len());
        for &(n, ex) in &e.section_fvars {
            names.push(n);
            exprs.push(ex);
        }
        exprs.extend(e.expr_stx.iter().copied());
        let decl_terms = BranchTerms::capture(&e.m.st, &TermRoots { names, levels: Vec::new(), exprs });
        let timing = CaptureTiming {
            mod_delta_us: t1.duration_since(t0).as_micros() as u64,
            ext_states_us: t3.duration_since(t2).as_micros() as u64,
            other_us: (t2.duration_since(t1) + t3.elapsed()).as_micros() as u64,
        };
        Ok((Self {
            module,
            native_scope,
            realization_memo,
            extension_scope,
            options,
            extension_states,
            body: body_pkt,
            commit: commit_pkt,
            decl_terms,
            scope_level_count,
            level_count,
            extra_level_count,
            aux_rec_fvars,
            section_fvar_count,
            next_param_idx: e.next_param_idx,
            exporting: e.exporting(),
            in_example: e.in_example,
        }, timing))
    }

    fn install(self, e: &mut Elab<NativeMeta>) -> Result<(DeclBodyInputs, AsyncProofCommit, SavedOptions), String> {
        self.module.install(e)?;
        self.realization_memo.install(e)?;
        let (options, inherited) = self.options.install();
        e.scope = self.native_scope.replay(&mut e.m.st, &e.m.info, options);
        e.scope.sync(&mut e.m);
        lean_meta::with_proof_runtime(e, |rt| {
            lean_meta::install_proof_scope(rt, self.extension_scope);
            self.extension_states.install(rt)
        }).ok_or("proof worker has no Lean runtime")??;
        let body = self.body.replay(&mut e.m);
        let commit = self.commit.replay(&mut e.m);
        let roots = self.decl_terms.replay(&mut e.m.st);
        let mut ni = roots.names.into_iter();
        let mut ei = roots.exprs.into_iter();
        e.decl_name = ni.next().unwrap();
        e.decl_short = ni.next().unwrap();
        e.scope_level_names = ni.by_ref().take(self.scope_level_count).collect();
        e.level_names = ni.by_ref().take(self.level_count).collect();
        e.extra_level_names = ni.by_ref().take(self.extra_level_count).collect();
        let aux_rec: Vec<(u32, Name)> = self.aux_rec_fvars.into_iter().map(|fv| (fv, ni.next().unwrap())).collect();
        e.aux_rec_decls = std::rc::Rc::new(aux_rec);
        e.section_fvars = (0..self.section_fvar_count).map(|_| (ni.next().unwrap(), ei.next().unwrap())).collect();
        e.expr_stx = ei.collect();
        e.next_param_idx = self.next_param_idx;
        e.set_exporting(self.exporting);
        e.in_example = self.in_example;
        Ok((body, commit, inherited))
    }

    pub(super) fn run_oracle_job(self, e: &mut Elab<NativeMeta>) -> Result<BranchProofOutput, String> {
        assert!(
            e.realized_by.is_empty() && e.realized_consts.is_empty() && e.realizations_enabled.is_empty()
                && e.held_realizations.is_empty() && e.realized_for.is_empty() && e.realizations_of.is_empty()
                && e.realizations_off.is_empty() && e.realization_barriers.is_empty(),
            "proof worker needs a fresh realization memo"
        );
        let res = e.with_discarded_environment(|e| {
            let t0 = Instant::now();
            let (body, commit, inherited) = self.install(e).map_err(Ex::error)?;
            let worker_install_us = t0.elapsed().as_micros() as u64;
            let t1 = Instant::now();
            // Fable #1: clear transient caches so worker and inline start from the exact same baseline.
            e.m.clear_proof_caches();
            let hb0 = e.m.heartbeats();
            let out = inherited.with(|| {
                e.in_task_log(|me| {
                    me.elaborate_decl_body(body).and_then(|proof| {
                        me.commit_async_decl_body(proof, commit)
                    }).or_else(|ex| {
                        me.log_exception(ex)?;
                        Err(Ex::abort())
                    })
                })
            });
            let hb_used = e.m.heartbeats().saturating_sub(hb0);
            let worker_elab_us = t1.elapsed().as_micros() as u64;
            let aux_names: Vec<String> = e.aux_decls.iter().map(|a| e.m.st.names.display(a.name).to_string()).collect();
            let rendered_errors = e.command_logged_errors();
            let messages: Vec<String> = e.take_module_messages();
            let (result, uses_sorry) = match out {
                Ok(el) => {
                    let sorry = e.has_sorry(el.value);
                    (Ok(BranchElaborated::capture(el, &e.m.st, &e.file_text)), sorry)
                }
                Err(ex) => (Err(format!("{ex:?}")), false),
            };
            Ok(BranchProofOutput {
                result,
                aux_names,
                messages,
                rendered_errors,
                heartbeats_used: hb_used,
                uses_sorry,
                worker_install_us,
                worker_elab_us,
            })
        });
        e.module_records.clear();
        e.eqn_thm_owner.clear();
        e.realized_by.clear();
        e.realized_consts.clear();
        e.realizations_enabled.clear();
        e.held_realizations.clear();
        e.realized_for.clear();
        e.realizations_of.clear();
        e.realizations_off.clear();
        e.realization_barriers.clear();
        e.dropped_realized.clear();
        e.branch_only_realized.clear();
        e.private_realizations.clear();
        e.unsafe_cliques.clear();
        e.superseded.clear();
        e.proof_branches.clear();
        res.map_err(|ex| format!("{ex:?}"))
    }
}

pub(super) struct BranchProofOutput {
    pub result: Result<BranchElaborated, String>,
    pub aux_names: Vec<String>,
    pub messages: Vec<String>,
    pub rendered_errors: Vec<String>,
    pub heartbeats_used: u64,
    pub uses_sorry: bool,
    pub worker_install_us: u64,
    pub worker_elab_us: u64,
}

#[derive(Default)]
struct OracleStats {
    eligible: usize,
    reentered: usize,
    captured: usize,
    capture_refused: usize,
    ok: usize,
    err: usize,
    divergences: usize,
    spawn_us: u64,
    capture_mod_us: u64,
    capture_ext_us: u64,
    capture_other_us: u64,
    worker_install_us: u64,
    worker_elab_us: u64,
    inline_us: u64,
    max_hb_drift: u64,
    refusal_reasons: FxHashMap<String, usize>,
}

/// Per-module differential oracle session (`LEAP_PROOF_ORACLE=1`).
pub(crate) struct ProofOracleSession {
    base: ProofModuleBase,
    rec_eqn_infos: FxHashMap<Name, Arc<super::predef::fun_ind::RecEqnInfo>>,
    project_options: Vec<(String, String)>,
    module_name: String,
    is_module: bool,
    file_name: String,
    file_text: String,
    settings: Option<String>,
    worker: Option<ProofWorker>,
    stats: OracleStats,
}

impl ProofOracleSession {
    pub(crate) fn enabled() -> bool {
        std::env::var("LEAP_PROOF_ORACLE").ok().is_some_and(|v| !v.is_empty() && v != "0")
    }

    pub(crate) fn prepare(
        e: &mut Elab<NativeMeta>,
        module_name: &str,
        is_module: bool,
        file: &std::path::Path,
        text: &str,
        settings: Option<&str>,
    ) -> Self {
        e.m.st.ex.rewind();
        e.m.st.lv.rewind();
        let base = e.m.snapshot_for_proof_worker();
        Self {
            base,
            rec_eqn_infos: e.rec_eqn_infos.clone(),
            project_options: e.project_options.clone(),
            module_name: module_name.to_owned(),
            is_module,
            file_name: file.to_string_lossy().into_owned(),
            file_text: text.to_owned(),
            settings: settings.map(str::to_owned),
            worker: None,
            stats: OracleStats::default(),
        }
    }

    fn ensure_worker(&mut self, e: &mut Elab<NativeMeta>) -> Result<&ProofWorker, String> {
        if self.worker.is_none() {
            let t0 = Instant::now();
            let runtime = ProofRuntime::capture(e)?;
            let base = self.base.clone();
            let rec_eqn_infos = self.rec_eqn_infos.clone();
            let project_options = self.project_options.clone();
            let module_name = self.module_name.clone();
            let is_module = self.is_module;
            let file_name = self.file_name.clone();
            let file_text = self.file_text.clone();
            let settings = self.settings.clone();
            let worker = ProofWorker::start(move || {
                let lifetime = runtime.install()?;
                let m = base.install();
                let mut elab = Elab::new(m);
                elab.rec_eqn_infos = rec_eqn_infos;
                elab.project_options = project_options;
                let (view, order) = (elab.m.module_view(), elab.m.module_import_order());
                lean_meta::enter_module(&elab, &view, &order);
                let mod_n = elab.m.st.names.of(&module_name);
                elab.new_file(mod_n, is_module);
                elab.file_text = std::rc::Rc::from(file_text.as_str());
                elab.file_lines = crate::parse::engine::line_starts(&file_text);
                lean_meta::begin_proof_module(&mut elab, &file_name, &file_text, settings.as_deref())?;
                elab.m.project_opts = crate::meta::Opts::default();
                for (k, v) in &elab.project_options { elab.m.project_opts.set(k, v); }
                elab.m.opts = elab.m.project_opts;
                Ok((elab, lifetime))
            })?;
            self.stats.spawn_us = t0.elapsed().as_micros() as u64;
            self.worker = Some(worker);
        }
        Ok(self.worker.as_ref().expect("spawned oracle proof worker"))
    }

    pub(crate) fn finish_and_report(mut self, module: &str) -> Result<(), String> {
        drop(self.worker.take());
        let s = &self.stats;
        let cap_ms = (s.capture_mod_us + s.capture_ext_us + s.capture_other_us) as f64 / 1000.0;
        eprintln!(
            "proof-oracle {module}: eligible={} (reentered={} captured={} refused={}) ok={} err={} divergences={} \
             spawn={:.1}ms capture={:.1}ms(mod={:.1},ext={:.1},oth={:.1}) worker_inst={:.1}ms worker_elab={:.1}ms inline={:.1}ms max_hb_drift={}",
            s.eligible, s.reentered, s.captured, s.capture_refused, s.ok, s.err, s.divergences,
            s.spawn_us as f64 / 1000.0,
            cap_ms,
            s.capture_mod_us as f64 / 1000.0,
            s.capture_ext_us as f64 / 1000.0,
            s.capture_other_us as f64 / 1000.0,
            s.worker_install_us as f64 / 1000.0,
            s.worker_elab_us as f64 / 1000.0,
            s.inline_us as f64 / 1000.0,
            s.max_hb_drift,
        );
        if !s.refusal_reasons.is_empty() {
            for (reason, count) in &s.refusal_reasons {
                eprintln!("  proof-oracle refusal (x{count}): {reason}");
            }
        }
        if s.divergences > 0 {
            Err(format!("proof-oracle detected {} divergence(s) in {module}", s.divergences))
        } else {
            Ok(())
        }
    }
}

/// Run an eligible theorem body through both the proof worker and inline baseline, comparing outcomes.
pub(super) fn run_oracle_eligible_body(
    e: &mut Elab<NativeMeta>,
    inputs: DeclBodyInputs,
    commit: AsyncProofCommit,
) -> R<Elaborated> {
    let mut session = e.proof_oracle.take().expect("active proof oracle");
    session.stats.eligible += 1;
    let decl_display = e.m.st.names.display(commit.decl_name).to_string();
    if lean_meta::is_meta_reentered(e) {
        session.stats.reentered += 1;
    }

    // 1. Capture & run on proof worker BEFORE mutating command thread.
    let worker_res: Option<BranchProofOutput> = match BranchProofSignature::capture(e, &inputs, &commit) {
        Ok((sig, timing)) => {
            session.stats.captured += 1;
            session.stats.capture_mod_us += timing.mod_delta_us;
            session.stats.capture_ext_us += timing.ext_states_us;
            session.stats.capture_other_us += timing.other_us;
            match session.ensure_worker(e) {
                Ok(worker) => {
                    match worker.submit(move |we| sig.run_oracle_job(we)).and_then(|rx| rx.recv().map_err(|e| e.to_string())) {
                        Ok(Ok(out)) => {
                            session.stats.worker_install_us += out.worker_install_us;
                            session.stats.worker_elab_us += out.worker_elab_us;
                            Some(out)
                        }
                        Ok(Err(err)) | Err(err) => {
                            session.stats.divergences += 1;
                            eprintln!("PROOF_ORACLE_DIVERGENCE {} {decl_display}: worker error: {err}", session.module_name);
                            None
                        }
                    }
                }
                Err(err) => {
                    session.stats.divergences += 1;
                    eprintln!("PROOF_ORACLE_DIVERGENCE {} {decl_display}: worker spawn failed: {err}", session.module_name);
                    None
                }
            }
        }
        Err(reason) => {
            session.stats.capture_refused += 1;
            *session.stats.refusal_reasons.entry(reason).or_default() += 1;
            None
        }
    };

    // 2. Run inline baseline with identical cache reset (Fable #1).
    let aux_before = e.aux_decls.len();
    let t_inl = Instant::now();
    e.m.clear_proof_caches();
    let hb0 = e.m.heartbeats();
    let inline_res = e.in_task_log(|me| {
        me.elaborate_decl_body(inputs).and_then(|proof| {
            me.commit_async_decl_body(proof, commit)
        }).or_else(|ex| {
            me.log_exception(ex)?;
            Err(Ex::abort())
        })
    });
    let inline_hb = e.m.heartbeats().saturating_sub(hb0);
    session.stats.inline_us += t_inl.elapsed().as_micros() as u64;

    match &inline_res {
        Ok(_) => session.stats.ok += 1,
        Err(_) => session.stats.err += 1,
    }

    // 3. Differential comparison.
    if let Some(wout) = worker_res {
        let drift = wout.heartbeats_used.abs_diff(inline_hb);
        if drift > session.stats.max_hb_drift {
            session.stats.max_hb_drift = drift;
        }
        let inline_aux: Vec<String> = e.aux_decls[aux_before..].iter().map(|a| e.m.st.names.display(a.name).to_string()).collect();
        let mut diffs = Vec::new();
        match (wout.result, &inline_res) {
            (Ok(w_el), Ok(i_el)) => {
                let replayed = w_el.replay(&mut e.m.st);
                if replayed.lparams != i_el.lparams {
                    diffs.push(format!("lparams mismatch: worker={} inline={}", replayed.lparams.len(), i_el.lparams.len()));
                }
                if !crate::meta::alpha_eq(&e.m.st, replayed.ty, i_el.ty, &mut rustc_hash::FxHashSet::default()) {
                    diffs.push("type not alpha_eq".into());
                }
                let inline_sorry = e.has_sorry(i_el.value);
                if wout.uses_sorry != inline_sorry {
                    diffs.push(format!("uses_sorry mismatch: worker={} inline={}", wout.uses_sorry, inline_sorry));
                }
            }
            (Err(we), Ok(_)) => diffs.push(format!("worker failed ({we}) while inline succeeded")),
            (Ok(_), Err(ie)) => diffs.push(format!("worker succeeded while inline failed ({ie:?})")),
            (Err(_), Err(_)) => {}
        }
        if wout.aux_names != inline_aux {
            diffs.push(format!("aux_decls mismatch: worker={:?} inline={:?}", wout.aux_names, inline_aux));
        }
        if !diffs.is_empty() {
            session.stats.divergences += 1;
            eprintln!(
                "PROOF_ORACLE_DIVERGENCE {} {decl_display}: {} | worker_errs={:?} worker_msgs={:?}",
                session.module_name,
                diffs.join("; "),
                wout.rendered_errors,
                wout.messages,
            );
        }
    }

    e.proof_oracle = Some(session);
    inline_res
}

#[cfg(test)]
mod tests {
    use super::BranchProofSignature;

    #[test]
    fn signature_packet_crosses_a_thread_boundary() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchProofSignature>();
    }
}
