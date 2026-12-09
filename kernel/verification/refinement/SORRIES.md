# Remaining `sorry` Inventory (`model-wave2`)

Every remaining `sorry` under `kernel/verification/refinement/{theory,src,layered}`. `theory/Model/*`, `Layered/{Terms,Nbe,Check,Session,Sim}/*`, `Host/*` (outside `Host/Transfer/{Chains,EnvBranches}.lean`), and `Statement/{Restrict,TraceSim,RealizesStep,Weakening,ConsistencyBridge,AnswerSim}` have 0 sorries.

## Per-Milestone Summary

| Milestone | Total | Provable now | `c34cd01426` re-extraction | 1c export | Other sorry | S / M / L |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| M2 | 112 | 0 | 112 | 0 | 0 | 63 / 45 / 4 |
| M3 | 105 | 0 | 103 | 1 | 1 | 33 / 72 / 0 |
| M4 | 112 | 0 | 22 | 0 | 90 | 82 / 30 / 0 |
| M5 | 76 | 0 | 67 | 0 | 9 | 43 / 33 / 0 |
| M6 | 63 | 0 | 63 | 0 | 0 | 27 / 34 / 2 |
| M6d | 6 | 0 | 1 | 0 | 5 | 1 / 5 / 0 |
| **Total** | **474** | **0** | **368** | **1** | **105** | **249 / 219 / 6** |

## Complete Inventory

| File | Lemma | Milestone | Blocker | Size |
|---|---|---|---|---|
| `layered/Layered/Stateful/DagSim.lean` | `dag_step_import` | M6d | other sorry (`Module.import_module_artifact_sim`) | M |
| `layered/Layered/Stateful/DagSim.lean` | `dag_step_loadBootstrap` | M6d | `c34cd01426` re-extraction; other sorry (`Module.from_image_sim`, `Module.check_quotient_members_sim`) | M |
| `layered/Layered/Stateful/DagSim.lean` | `dag_step_local` | M6d | other sorry (`Module.*`, `StepSim.*`) | M |
| `layered/Layered/Stateful/DagSim.lean` | `dag_step_thaw` | M6d | other sorry (`Module.thaw_sim`) | S |
| `layered/Layered/Stateful/DagSim.lean` | `dag_trace_sim` | M6d | other sorry (`dag_step_*`) | M |
| `layered/Layered/Stateful/DagSim.lean` | `kernel_sound_dag` | M6d | other sorry (`dag_trace_sim`, `m6_depClosed_consistent`, `AnswerSim.kernel_sound_of_trace_sim`) | M |
| `layered/Layered/Stateful/Declare.lean` | `DenotesDeclaration.mono` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/Declare.lean` | `check_closed_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/Declare.lean` | `check_dependencies_rep_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `Marks`) | M |
| `layered/Layered/Stateful/Declare.lean` | `check_queued_with_order_sim` | M4 | `c34cd01426` re-extraction (`Flush.dispatch_batch_phys_frame`, `Flush.settle_batch_sound`) | M |
| `layered/Layered/Stateful/Declare.lean` | `check_universe_scope_rep_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/Declare.lean` | `checkpoint_sim` | M4 | other sorry (`flush_sim`, `Marks.rep_checkpoint_ok`) | S |
| `layered/Layered/Stateful/Declare.lean` | `commit_checkpoint_owned_sim` | M4 | other sorry (`flush_sim`, `Marks.rep_commit_checkpoint_ok`) | S |
| `layered/Layered/Stateful/Declare.lean` | `declare_flagged_sim` | M3 | `c34cd01426` re-extraction; other sorry (`mutual_definition_block_sim`, `install_deferred_sim`) | M |
| `layered/Layered/Stateful/Declare.lean` | `declare_sim` | M3 | 1c export; other sorry (`Declare.*`) | M |
| `layered/Layered/Stateful/Declare.lean` | `flush_with_order_sim` | M4 | `c34cd01426` re-extraction (`check_queued_with_order_sim`, `Flush.clique_complete_sound`) | M |
| `layered/Layered/Stateful/Declare.lean` | `identical_redeclaration_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/Declare.lean` | `inductive_add_typed_err` | M3 | `c34cd01426` re-extraction; other sorry (`Inductive`) | M |
| `layered/Layered/Stateful/Declare.lean` | `inductive_add_typed_ok` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`Inductive`) | M |
| `layered/Layered/Stateful/Declare.lean` | `install_deferred_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Declare` stage helpers, `Marks`) | M |
| `layered/Layered/Stateful/Declare.lean` | `mutual_definition_block_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `Marks`) | M |
| `layered/Layered/Stateful/Declare.lean` | `quotient_check_eq_sim` | M3 | `c34cd01426` re-extraction; other sorry (`EngineFrame`) | M |
| `layered/Layered/Stateful/Declare.lean` | `quotient_check_primitive_sim` | M3 | `c34cd01426` re-extraction; other sorry (`quotient_check_eq_sim`, `quotient_check_quotient_type_sim`) | M |
| `layered/Layered/Stateful/Declare.lean` | `quotient_check_quotient_type_sim` | M3 | `c34cd01426` re-extraction; other sorry (`EngineFrame`) | M |
| `layered/Layered/Stateful/Declare.lean` | `quotient_declare_sim` | M3 | `c34cd01426` re-extraction; other sorry (`quotient_check_primitive_sim`, `check_closed_sound`, `Marks`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `build_diagnostic_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `build_diagnostic_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_bind_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_checked_local_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_defeq_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_defeq_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_infer_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_infer_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_local_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_pi_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_whnf_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_whnf_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `checker_with_safety_terms_phys_ok` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_expr_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_expr_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_term_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_term_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_verdict_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`exception_*_phys_frame`, `error_attach_phys_ok`) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `diagnostic_verdict_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`exception_*_phys_frame`, `error_attach_phys_ok`) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_decl_type_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_decl_type_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_decl_value_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_decl_value_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_telescope_terms_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_check_value_terms_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_conv_types_terms_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_eval_phys_frame` | M2 | `c34cd01426` re-extraction | L |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_eval_terms_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_eval_terms_phys_frame` | M2 | `c34cd01426` re-extraction | L |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_infer_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_infer_terms_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_new_phys_ok` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_new_terms_phys_ok` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_read_back_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_read_back_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_sort_level_terms_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_types_agree_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_types_agree_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_weak_head_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_weak_head_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`EngineFrame` Steps 1–4) | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_whnf_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `engine_whnf_terms_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `error_attach_phys_ok` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `error_import_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `exception_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `exception_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `quote_*_phys_frame`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `export_level_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `export_level_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `native_authorized_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/EngineFrame.lean` | `quote_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `export_level_*_phys_frame`) | L |
| `layered/Layered/Stateful/EngineFrame.lean` | `quote_terms_phys_frame` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `export_level_*_phys_frame`) | L |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_clear` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_default` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_for_context` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_mono` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_release_values` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_reset_keeping_verdicts` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storePhysOK_with_verdicts` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/EngineFrame.lean` | `storeStrIn_mono` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Flush.lean` | `check_declaration_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `check_job_phys_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `check_job_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | S |
| `layered/Layered/Stateful/Flush.lean` | `check_one_phys_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `check_positions_phys_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `check_typed_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `clique_complete_sound` | M4 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Flush.lean` | `covered_indices_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `dispatch_batch_phys_frame` | M4 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Flush.lean` | `join_abandoned_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `pooled_store_ok` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | S |
| `layered/Layered/Stateful/Flush.lean` | `recheck_phys_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `recheck_run_phys_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `release_batch_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | S |
| `layered/Layered/Stateful/Flush.lean` | `settle_batch_coverage_ok` | M4 | `c34cd01426` re-extraction; other sorry (`Flush` worker helpers, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `settle_batch_loop_phys_and_coverage` | M4 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Flush.lean` | `settle_batch_phys_frame` | M4 | `c34cd01426` re-extraction; other sorry (`Flush` worker helpers, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `settle_batch_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Flush` worker helpers, `EngineFrame`) | M |
| `layered/Layered/Stateful/Flush.lean` | `settle_worker_outcome_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | S |
| `layered/Layered/Stateful/Flush.lean` | `worker_entry_phys_sound` | M4 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `add_typed_refs_in_cone` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `binder_locals_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_all_restored_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_block_closed_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `check_block_literals_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `check_block_with_store_phys_frame` | M3 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_computation_rules_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_ctor_param_domains_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `check_ctor_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_ctors_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_occurrences_sim` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_original_ctors_sim` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_recursor_rules_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `check_type_formers_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `copy_levels_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `core_preserves_storeConeClosed` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `ctor_fields_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `declare_checked_inductives_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `declare_constructors_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `declare_inductives_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `declare_supplied_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `eliminates_only_into_prop_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `expose_head_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `finish_package_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `generate_auxiliary_sim` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `generate_inner_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `identical_inductive_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `inductive_check_block_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `inductive_dependencies_check_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `inductive_generate_nested_phys_frame` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `inductive_generate_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `inductive_unsafe_block_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `install_inductive_metadata_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `install_rules_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `minor_premise_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `minor_premises_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `motive_info_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `motive_infos_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_add_auxiliary_ctor_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_add_auxiliary_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_bind_terms_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `nested_check_container_levels_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `nested_group_order_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_instantiate_params_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `nested_new_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_recursor_names_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `nested_replace_ctors_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_replace_uncached_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_restore_all_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `nested_restore_binders_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_restore_recursor_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_restore_recursors_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `nested_restore_term_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `positive_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `quote_preserves_coneReachable` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursor_app_check_rule_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursor_declarations_sim` | M3 | `c34cd01426` re-extraction; 1c export (`BlockRows`, `BlockCheckEv`); other sorry (`EngineFrame`, `Inductive` stage helpers) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursor_rules_preserve_types_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursors_declarations_spec` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursors_rule_spec` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `recursors_rules_spec` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `return_package_verdicts_frame` | M3 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Inductive.lean` | `take_package_store_frame` | M3 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Inductive.lean` | `type_former_telescope_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `unannotated_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `validate_all_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `verify_recs_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `with_saved_decls_err` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `with_saved_decls_ok` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `without_rules_spec` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Inductive.lean` | `zero_rank_param_locals_terms_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Inductive.lean` | `zero_rank_rewind_restores_phys` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Marks.lean` | `depUndoAt_check_dependencies` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Marks.lean` | `depUndoAt_clear_dependencies` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `depUndoAt_self` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `indexIdle_begin` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `indexIdle_commit` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `indexIdle_rollback` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `owned_checkpoint_eq_head` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `owns_checkpoint_iff` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_caches_clear_checking_stores` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_caches_forget_fingerprints` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_checkpoint_ok` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_commit_checkpoint_ok` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_commit_checkpoint_wrong_owner` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_failed_refuses_mutators` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_init` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_after_refused_query` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_level` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_node` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_numName` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_releaseMem` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_phys_strName` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_rollback_owned` | M2 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks` helpers) | M |
| `layered/Layered/Stateful/Marks.lean` | `rep_rollback_wrong_owner` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_take_large_checking_release` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rep_view_op_idle` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Marks.lean` | `rollback_deps_restores_undo` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Marks.lean` | `rollback_env_restores_rows` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Marks.lean` | `rollback_views_idle` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Module.lean` | `add_module_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `artifact_commit_imports_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `artifact_encode_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `begin_module_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `canonical_ranks_total` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `check_quotient_member_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `check_quotient_members_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `commit_artifact_checkpoint_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `commit_encodes` | M6 | `c34cd01426` re-extraction; other sorry (`Module` stage helpers) | S |
| `layered/Layered/Stateful/Module.lean` | `commit_hashed_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `declaration_name_repM_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `display_name_repM_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `encoder_declaration_exact` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `encoder_level_self_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `encoder_name_self_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `encoder_tables_self_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `encoder_term_self_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `encoder_terms_self_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `enter_module_view_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `enter_root_view_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `env_from_loaded_ok` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `freeze_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Module` stage helpers) | S |
| `layered/Layered/Stateful/Module.lean` | `freeze_within_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `from_image_sim` | M6 | `c34cd01426` re-extraction; plan gap 2a-8 (`storage::page_cache`/`storage::packed`/`flat::Image::load`/`bootstrap` opaque, 20-section packed format) | L |
| `layered/Layered/Stateful/Module.lean` | `frozen_renew_pages_eq` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `import_block_reader_declaration_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_check_relocation_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `import_directory_read_block_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_hashed_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_manifest_read_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `import_manifest_references_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_module_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Module` stage helpers) | M |
| `layered/Layered/Stateful/Module.lean` | `import_open_module_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_read_block_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_read_blocks_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_read_child_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `import_read_directory_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_read_level_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `import_read_tables_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_read_terms_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_realizes` | M6 | `c34cd01426` re-extraction; other sorry (`Module` stage helpers) | S |
| `layered/Layered/Stateful/Module.lean` | `import_replay_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `import_validate_inductive_links_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `manifest_write_encodes` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `name_native_module_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `native_record_phys_frame` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `new_root_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `register_artifact_declaration_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `register_installed_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `rep_to_repM` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `replay_declaration_name_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `restore_partial_definitions_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `rollback_module_artifact_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `select_all_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `select_one_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `select_partial_axioms_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `snapshot_encode_sim` | M6 | `c34cd01426` re-extraction; plan gap 2a-8 (`storage::page_cache`/`storage::packed`/`flat::Image::load`/`bootstrap` opaque, 20-section packed format) | L |
| `layered/Layered/Stateful/Module.lean` | `subsumes_read_only` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `thaw_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `view_declaration_name_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `view_queries_repM_sim` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | S |
| `layered/Layered/Stateful/Module.lean` | `write_block_encodes` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Module.lean` | `write_decl_encodes` | M6 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`, `Flush`) | M |
| `layered/Layered/Stateful/Phys.lean` | `arenasExtend_of_prefix_wf` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesLevel_restrict` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesLevel_total_of_wf` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesName_restrict` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesName_total_of_wf` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesRow_total_of_wf` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `denotesTerm_restrict` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `denotesTerm_total_of_wf` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `envHandlesIn_mono_terms` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `envNamesIn_mono_names` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `repPhysFailed_arenas_wf` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `storage_free_variable_phys_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `termNamesIn_mono_names` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `terms_abstract_range_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_app_phys_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `terms_close_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_constant_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_fork_leased_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_freeze_phys_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `terms_instantiate_levels_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_level_phys_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `terms_node_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_retire_phys_frame` | M2 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/Phys.lean` | `terms_rewind_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Phys.lean` | `terms_subst_many_phys_frame` | M2 | `c34cd01426` re-extraction | M |
| `layered/Layered/Stateful/Query.lean` | `check_string_literals_rep_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `get_decl_failed_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `get_decl_rep_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `get_level_phys_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `get_node_phys_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `infer_under_sim` | M3 | `c34cd01426` re-extraction; other sorry (`query_loop_sim`, `Declare.flush_sim`) | M |
| `layered/Layered/Stateful/Query.lean` | `is_def_eq_under_sim` | M3 | `c34cd01426` re-extraction; other sorry (`query_loop_sim`, `Declare.flush_sim`) | M |
| `layered/Layered/Stateful/Query.lean` | `name_key_phys_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `query_answer_defeq_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_answer_infer_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_answer_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_answer_sound` | M3 | other sorry (`query_answer_{whnf,infer,defeq}_sound`) | S |
| `layered/Layered/Stateful/Query.lean` | `query_answer_whnf_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_check_levels_sound` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | S |
| `layered/Layered/Stateful/Query.lean` | `query_loop_sim` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_open_phys_frame` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `query_store_setup` | M3 | `c34cd01426` re-extraction; other sorry (`Phys`, `EngineFrame`, `Marks`) | M |
| `layered/Layered/Stateful/Query.lean` | `whnf_under_sim` | M3 | `c34cd01426` re-extraction; other sorry (`query_loop_sim`, `Declare.flush_sim`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_checkpoint_sim` | M5 | `c34cd01426` re-extraction; other sorry (`checkpoint_bodyEq_extract_draw`, `concurrent_owner_fresh`, `same_input_owner_strict`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_commit_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Declare.commit_checkpoint_owned_sim`, `flush_bodyEq_worker_deliveries`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_declare_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Declare`, `engine_arbitrary_budget_sound`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_flush_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Flush`, `flush_bodyEq_worker_deliveries`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_newInput_sim` | M5 | `c34cd01426` re-extraction (`Host.Transfer.Exclusive.inputNewBody_transfer`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_query_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Query`, `engine_arbitrary_budget_sound`, `flush_bodyEq_worker_deliveries`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `bodyEq_rollback_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Marks.rep_rollback_owned`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `budget_beat_ok_no_abort` | M5 | `c34cd01426` re-extraction | S |
| `layered/Layered/Stateful/StepSim.lean` | `checkpoint_bodyEq_extract_draw` | M5 | `c34cd01426` re-extraction; other sorry (`Host` draw replay) | M |
| `layered/Layered/Stateful/StepSim.lean` | `concurrent_owner_fresh` | M5 | none (provable now) | M |
| `layered/Layered/Stateful/StepSim.lean` | `core_arbitrary_budget_ok_det` | M5 | `c34cd01426` re-extraction; other sorry (`budget_beat_ok_no_abort`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `dispatch_bodyEq_worker_entries` | M5 | `c34cd01426` re-extraction; other sorry (`Flush`, `Host.AttemptFinish`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `engine_arbitrary_budget_sound` | M5 | `c34cd01426` re-extraction; other sorry (`core_arbitrary_budget_ok_det`, `EngineFrame`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `execToConcurrent_step_sim` | M5 | other sorry (`stepGraph_sim`, `bodyEq_*_sim`, `hostSim_frame_between`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `execToConcurrent_trace_sim` | M5 | other sorry (`execToConcurrent_step_sim`, `readable_restored_of_marks`, `meaningAt_frozen_after_drop`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `flushCore_dispatched_workers` | M5 | `c34cd01426` re-extraction; other sorry (`Host.AttemptFinish`, 2b-8 worker-delivery replay) | M |
| `layered/Layered/Stateful/StepSim.lean` | `flush_bodyEq_worker_deliveries` | M5 | `c34cd01426` re-extraction; other sorry (`dispatch_bodyEq_worker_entries`, `Flush`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `kernel_sound_assembled` | M5 | other sorry (`execToConcurrent_trace_sim`, `AnswerSim.kernel_sound_of_trace_sim`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_base` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_eq_of_mutual_arenasExtend` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_le_of_arenasExtend` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_level_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_name_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_new` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_readDecl_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_readNameKey_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_readNode_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_readRow_of_denotes` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_readUniv_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `meaningOfInput_term_iff` | M5 | `c34cd01426` re-extraction; other sorry (`Phys`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `ownsActiveCheckpoint_iff_transaction` | M5 | other sorry (`Marks.owns_checkpoint_iff`, `Marks.owned_checkpoint_eq_head`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `same_input_owner_strict` | M5 | none (provable now) | M |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_builders` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_inspect` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_memory` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_newInput` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_viewOp` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `add_typed_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`add_typed_loop0_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `add_typed_loop0_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`check_block_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `afterFlushBody_transfer` | M5 | `c34cd01426` re-extraction; other sorry (`termsFreezeBody_transfer`, `envBeginBody_transfer`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `arc_pages_mut_body_frame` | M5 | `c34cd01426` re-extraction | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `baseAppendBody_transfer` | M5 | `c34cd01426` re-extraction | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `cacheReleaseBody_transfer` | M5 | `c34cd01426` re-extraction | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `check_block_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`check_block_with_store_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `check_block_with_store_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`generate_nested_body_sim`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `check_one_budget_capacity_body_sim` | M5 | `c34cd01426` re-extraction (`kernel-proof-fixes-1`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `declare_and_then_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`declare_closure1_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `declare_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`declare_and_then_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `declare_closure1_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`declare_inner_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `declare_inner_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`add_typed_body_sim`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `envBeginBody_transfer` | M5 | `c34cd01426` re-extraction; other sorry (`baseAppendBody_transfer`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `generate_nested_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`with_saved_decls_body_sim`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `internerClearLocalBody_transfer` | M5 | `c34cd01426` re-extraction | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `map_shared_page_bytes_body_frame` | M5 | `c34cd01426` re-extraction | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `observe_whnf_transfer_post_train` | M5 | `c34cd01426` re-extraction (`kernel-proof-fixes-1`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `pages_budget_visit_body_frame` | M5 | `c34cd01426` re-extraction; other sorry (`arc_pages_mut_body_frame`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `pages_budget_visit_input_body_frame` | M5 | `c34cd01426` re-extraction; other sorry (`pages_budget_visit_body_frame`) | M |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `pages_trim_decoded_pages_body_frame` | M5 | `c34cd01426` re-extraction; other sorry (`pages_budget_visit_input_body_frame`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `release_checking_memory_body_frame` | M5 | `c34cd01426` re-extraction; other sorry (`pages_trim_decoded_pages_body_frame`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `save_decls_body_frame` | M5 | `c34cd01426` re-extraction | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `termsFreezeBody_transfer` | M5 | `c34cd01426` re-extraction; other sorry (`baseAppendBody_transfer`) | S |
| `src/LeapRefinement/Host/Transfer/Chains.lean` | `with_saved_decls_body_sim` | M5 | `c34cd01426` re-extraction; other sorry (`save_decls_body_frame`) | M |
| `src/LeapRefinement/Host/Transfer/EnvBranches.lean` | `insert_arc_branch_confluent` | M5 | `c34cd01426` re-extraction (restate on generated `insertArcBody`) | M |
| `src/LeapRefinement/Host/Transfer/EnvBranches.lean` | `record_new_name_branch_confluent` | M5 | `c34cd01426` re-extraction (restate on generated `recordNewNameBody`) | M |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `non_vacuous_bad` | M5 | other sorry (`step_*`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `non_vacuous_good` | M5 | other sorry (`step_*`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_declare_def` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | M |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_flush_bad` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | M |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_flush_good` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | M |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_level_one` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_newInput` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_node_prop` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_node_type` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `step_strName_D` | M5 | `c34cd01426` re-extraction; other sorry (`singleLaneSerial_snoc_pure`) | S |
| `src/LeapRefinement/Statement/Theorem.lean` | `kernel_sound` | M5 | other sorry (`StepSim.kernel_sound_assembled`, `AnswerSim.kernel_sound_of_trace_sim`, `NonVacuous.non_vacuous_{good,bad}`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `cfootprint_of_vext` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `worldAgreesC_of_vext` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `denotesHead_of_safe_footprint` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `VState.vworld_mono` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `VRead.mono` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `VRead.wk` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `VTeles.mono` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_c` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_c1` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_hole` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_lit` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_prop` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_app` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_app2` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_nat` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_zero` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_succ` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_bool_type` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_bool_lit` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_bool_arrow2` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_arrow` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_konst` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_pi` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `v_lam` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `holds_loop_denotes` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Core.lean` | `holds_closedCheck` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/Core.lean` | `congruence_closedCheck` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_not` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_decidable` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_dite` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_cdite` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_intro_refl` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_eq` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_dite_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_decides_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_decides_bool_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_decides_le_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_fuel_builders` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `v_rec_builders` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_entry_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_entry_branch_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_step_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_step_branch_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_fuel_recursion_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_mod_unfold_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_mod_branch_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/DecideFuel.lean` | `verifier_modulo_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `v_fix_builders` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_fix_recursion_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_fix_measure_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_fix_logic_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_fix_step_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_fix_common_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_unfolds_to_fix_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `fix_functional_closed_read` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `fix_functional_wrapped_read` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `bitwise_function_closed_read` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_euclid_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_gcd_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_bits_schemas_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/FixOps.lean` | `verifier_bitwise_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_base_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_succ_succ_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_add_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_sub_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_beq_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_ble_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_power_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_shift_left_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/PrimRec.lean` | `verifier_shift_right_sound` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Sound.lean` | `closure_of_in_footprint` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/Native/Sound.lean` | `verifier_init_state_world` | M4 | native verifier bridge (`Layered/Stateful/Native`) | S |
| `layered/Layered/Stateful/Native/Sound.lean` | `native_verify_verifiedClosed` | M4 | native verifier bridge (`Layered/Stateful/Native`) | M |
| `layered/Layered/Stateful/HostBridge.lean` | `univDenotes_iff_lvlDenotes` | M4 | shared host bridge | S |
| `layered/Layered/Stateful/HostBridge.lean` | `reads_to_exprDenotes` | M4 | shared host bridge | M |
| `layered/Layered/Stateful/HostBridge.lean` | `rowReadsT_to_rowReadsAsC` | M4 | shared host bridge | M |
| `layered/Layered/Stateful/HostBridge.lean` | `constCheckEv_of_derives` | M4 | port of `Check.WorkerJobSound` (`DeclDerivesCert.metalean_sound`) | M |
| `layered/Layered/Stateful/HostBridge.lean` | `Model.Term.{avoids,piBodyAt,piDomainAt}_rename`, `nodesAvoids_iff`, `piBodyAt_tree`, `tree_piBodyAt`, `piDomainAt_tree`, `tree_piDomainAt`, `rawUses_iff`, `rawSupport_iff`, `supportConv_iff`, `physLevelTree_rawUnivEval`, `lvlDenotes_of_model`, `predBindingTable_ref`, `writtenCtorTele_of_tree` | M4 | none (row-clause bridges for `rowReadsT_to_rowReadsAsC`) | M |
| `layered/Layered/Check/EngineWorld.lean` | `engineWorld_packed`, `engineWorld_universeArgs` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WriterFreshSections.lean` | `fresh_writer_decodes_of_sections` and the eleven fresh-branch section specs (`Write*FreshSpec`, `PackedDecodeRoundTripSpec`, `StorageTableSpec`) | M6 | none (Row 16; the assembly broke on the current tree) | M |
| `layered/Layered/Check/WriterExtendingSections.lean` | `base_image_reads`, `extending_writer_decodes_of_sections`, and the extending section specs (`Write*ExtendingSpec`, `HashesFromBaseTableSpec`, `IsOverriddenOrRemovedSpec`, `SortedLocalEntriesSpec`) | M6 | none (Row 16, signed at 65980ad4b7; Fable's sign-off completes when the assembly is proved) | M |
| `layered/Layered/Check/Bind.lean` | `RangeVarsOK.mono`, `VarOK.mono`, `bind_loop0_ok`, `bind_loop1_ok`, `checker_bind_ok`, `consecutive_loop_ok`, `free_index_lt` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Instantiate.lean` | `CacheInst.mono`, `InstGrow.refl`, `InstOK.level_grow`, `_root_.Layered.Terms.StoreOK.mono_levels`, `abstract_free_scope`, `abstract_range_go_scope`, `arenaLen_le_of_extends`, `inst_go_ok`, `instantiate_levels_identity`, `instantiate_levels_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Local.lean` | `checker_free_ok`, `checker_local_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NativeVerdicts.lean` | `NativeMatch.of_equal_cells`, `authorization_cells`, `authorized_verdicts`, `cells_of_values`, `record_frame_verdicts`, `record_verdicts`, `returned_of_le`, `verifier_receipts` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/QuotientSteps.lean` | `QS.extend`, `bind_loop0_scope`, `bind_loop1_scope`, `checker_bind_scope`, `qs_local`, `qs_node` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/RecursorRule.lean` | `RecDecoded.mono`, `rule_loop_ok`, `rule_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/TermsPrivExt.lean` | `ArenaGrowth.cells`, `LevelSteps.arena_growth`, `TermArenaGrowth.refl`, `TermArenaGrowth.trans`, `TermsPrivExt.levelsExt`, `TermsPrivExt.nodesExt`, `TermsPrivExt.of_base`, `TermsPrivExt.trans`, `abstract_range_go_growth`, `close_atom_growth`, `instantiate_go_growth`, `rawTermDenotes_lt`, `storage_free_variable_growth`, `storage_intern_growth`, `storage_node_growth`, `subst_level_growth`, `subst_levels_loop_growth`, `term_level_arena_growth`, `term_node_arena_growth`, `terms_abstract_free_growth`, `terms_abstract_free_priv_ext`, `terms_abstract_range_priv_ext`, `terms_app_priv_ext`, `terms_apps_loop_priv_ext`, `terms_instantiate_levels_growth`, `terms_level_priv_ext`, `terms_node_growth`, `terms_node_priv_ext` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Sim/RepModel.lean` | `RepMarksModel.of_flushed`, `RepMarksModel.rollback_marks` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/DirChecksAny.lean` | `encode_dir_checks_extending`, `encode_dir_checks_any` | M6 | none (Row 16; the extending hint-merge counts are proved above them) | M |
| `layered/Layered/Check/WriterBootstrap.lean` | `decodeRegistry_bootLayout`, `encode_bootstrap_registry_of_parts`, and `EncodeBootstrapLayoutSpec` | M6 | none (Row 16, signed at 65980ad4b7; Fable's sign-off completes when the assembly is proved) | M |

## Wave 2a Handover (`repin-c34cd01426`, pausing before M2 proofs close)

### Confirmed M2 finish line (agreed with 2b, measured against `Kernel/Funs.olean`)

- **Terms (6 remaining):** `Layered.Terms.{Abstract, AbstractRange, Import, StoreBuilders, ScopeContract, Substitute}` (`Layered.Check.Unwind` is green).
- **NbE (3 leaves + 8 assembly):** leaves `Layered.Nbe.Physical.{Infer, EvalApp, SpineType}` (`SpineType` has 2 `ty_pi` `Option` errors at lines 261 and 296, owned by 2b); assembly `Layered.Nbe.Physical.{BatchA1Check, BatchBCheck, BatchC1Check, BatchC2Check, BatchDCheck, CoreSoundness, OuterNbe}` and `Layered.Nbe.NbeSoundness`. Already green on `fd7185ea7f`: `Layered.Nbe.Physical.{Contracts, EngineTermsFrame, EvalLeaf, EvalMemo}`, `Layered.Nbe.{FieldExchange, RawSupport, SupportSubst}`.
- **Rep layer (4 files, open writer task for Wave 1):** `Layered.Sim.RepModel`, `Layered.Stateful.{Phys, EngineFrame, Rep}`. All four still carry pre-`fd7185ea7f` fields (`scope.nodes`, `scope.meta`, `nbe.Failure`, S1/S2/S3 `s.checks`/`s.pending`/`defer_submit`/`dep_graph`/`context_source`/`PendingBatch`, `Terms.checkpoint : Usize × Usize`), and `Phys` (25 sorries) + `EngineFrame` (59 sorries) still hold their statement-stub sorries. In addition, `RepModel` imports `Layered.Session.Reach` and `Phys`/`Rep` import `Layered.Check.{InstantiationInvariant, Transaction, PackageVerdicts, StorePool, NdjsonDeps, EntryPhysCore, PackageContext, EnvTransaction}`, transitively pulling in ~90 unported `Layered.Check.*` and `Layered.Session.*` files (`CheckSoundness`, `InductiveSoundness`, `ValidateAll`, `QuotientDeclareSound`, etc.). Wave 1 owns the design call (decouple `RepModel`/`Phys`/`EngineFrame`/`Rep` from `Reach`/`Check.*`, or port those `Check` modules first) and the `fd7185ea7f` statement update so 2b has target statements for the Rep half of M2.

### Open statement items handed to Pair 1 (Wave 1)

- **Host upper files and zero-in-house-trust rows:** `Host/ResourceReplay.lean` has H1 (`onceLockGetMutBack`) wired and green (`0db96a1954`; `Host.{ResourceReplay, Runtime, ActivationReplay, PublicReplay, AtomicReplay, ActivationHistory, ThreadProgram}` all green, 0 sorry). Still waiting on W3: (1) sealing the 14 host stand-ins (`X.eq_source`/`X.source` — fix any proof unfolding them or using `rfl`/`decide`); (2) regenerated `Host/Generated/*` body modules, after which `Host/Transfer/{Exclusive, EnvBranches, Chains}.lean` must be ported to the derived names (`Leap.Host.Generated.Body.Kernel.*`), dropping `harc : ArcGetMutIsModel` and `Chains.lean`'s duplicate `save_decls` chain (now in `Inductive.lean`), and updating `EndStatement/ModuleBodies.lean:97-98` (`.factors.recover` → `.recovers`); (3) W3 extracting `parse/checkers.rs`, `catch_worker`, `next_checkpoint`, `flat::Mapped`, `section_hash`, and drop events, after which Pair 1 writes the pure-std host rows per `/home/agent/scratch/inv/pool-std-rows-fable.md` and `/home/agent/scratch/inv/small-and-opaque-rows-astra.md` (keeping `Limits::declaring`, `CancelToken::poll`, `pass`, `claim_range`, `storeSize`, `decodedBytes` unconstrained, and not strengthening the two intentionally weaker std rows without Fable + Astra sign-off) plus the derived worker-pool / `catch_worker` / `next_checkpoint` contracts and `Statement/NonVacuous.lean` re-target. Cleanup when touching those files: drop dead `snapshotCreate`/`snapshotLoadMapped` from `EndStatement/Calls.lean` and `audit/contracts/expected.tsv`, and delete `PORT-c34cd01426.md` once the port is green.
- **Row 16 (`WriterDecodes`, converse directory lemma, and section decomposition):** `src/LeapRefinement/Image/WriterRows.lean` and `layered/Layered/Check/WriterDecodes.lean` are co-signed by both Fable and Astra and green on `origin/repin-c34cd01426` (`55e0e5e530`). The WIP fresh-branch decomposition plus Fable's O1 converse directory lemma (`loadDirectory_stream_eq`) is pushed on branch `origin/row16-writer-fresh-wip` (`cf9533a357`) in `layered/Layered/Check/WriterFreshSections.lean` (1,945 lines, 0 sorry; `loadDirectory_stream_eq`, `u64At_sec`, `sectionBytes_sec`, `TableSlotsOK`/`baseHashTableOK_of_slots`/`hashLookup_of_slots`, all 11 fresh-branch mechanical specs, and `fresh_writer_decodes_of_sections` are written, with only one `decodeProjection` `simp` line around line 1732 remaining). Still open for Pair 1: (4) optionally add `d.countOf DECLS = V.decls.size → d.countOf NAMES = V.display.size →` in the `boot = true, reg = some R` hypothesis of `FreshWriterDecodes`/`ExtendingWriterDecodes` (Astra's note).
- **`Layered/Stateful/ModuleImport.lean`:** Clean, Astra-signed (`55e0e5e530`), zero uncommitted edits, handed to Pair 1 (Wave 1).
- **Shared VM:** `bx_zux2amrd` (xlarge, 32 GB) is shared with 2b; `/home/agent/code/leap-repin-2a` is clean on `origin/repin-c34cd01426`, and 2b continues building in `/home/agent/code/leap-repin`.

## End-to-end chain (`kernel_sound_assembled`)

`lake build Layered.Stateful.StepSim Layered.Stateful.DagSim Layered.Stateful.ModuleImport` on the port branch stops at these frontier modules; every module above them in the chain is unbuilt:

- `Layered.Terms.{Abstract, ScopeContract}`, `Layered.Nbe.Physical.{SpineType, EvalApp}`: the M2 Terms/NbE port (2b).
- `LeapRefinement.Host.Generated`: regenerated host bodies (W3).

The chain modules that do not depend on those build (`Layered.Check.{ArcLaw, DeclDerivesCert, EnvInvariant, FlushBinds, InputPrefix, InstantiationInvariant, Iter, KernelConsistent, KnownResolutions, NameTables, NativeFrame, NodeMemo, PooledVerdicts, QuotientCalls, SpellingSearch, StrengthenCore, Unwind, VerdictProvenance, WorkerCalls, WorldMeta, WriterDecodes}`, `Layered.Sim.RepModel`, `Layered.Stateful.{Phys, EngineFrame, HostBridge}`). Nearly every other chain module reaches the frontier through `Layered.Check.Instantiate` → `Layered.Terms.AbstractRange` → `Layered.Terms.Abstract`. `Layered.Stateful.{Rep, Marks, Query}` are stated over the packed store and wait on `Layered.Check.{EntryPhysCore, NdjsonDeps, EnvTransaction, StorePool, Fingerprints, PackageContext, PackageVerdicts}` and `Layered.Session.Core`. Above the frontier, the `Layered.Check`/`Layered.Session` slice still uses `ArenaExtends`/`InMemoryArenaWF`/`arenaVals` on `scope.nodes`, `scope.meta`, node-arena parameters (`VarOK`, `RawScoped`, `OpenedRun`, `RawLit`, …), `Engine.nodes`/`Engine.meta` (`Check.EngineWorld`), `Input.context` as a capture, and the S1 `pending`/`defer_submit` fields. The consumers of `WorldMeta` (`Check.{Instantiate, WorldMatches}`) move to `world_packed*`, and the consumers of `KnownResolutions.input_context_*` (35 modules, the `Check` install/validate/block/nested/stage files) move to `refresh_context_*`.
