# Remaining `sorry` Inventory (`model-wave2`)

Every remaining `sorry` under `kernel/verification/refinement/{theory,src,layered}`. During the re-pin sweep on `repin-c34cd01426`, proofs the re-pin broke are reopened as `sorry` throughout `Layered/{Check,Session,Stateful,Terms,Nbe}` and `src/`; the sections below say which modules build, which statements are open and who owes them, and the premise table at the end gives each discharging theorem's status from a build. The per-file counts are not maintained during the sweep.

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
| `layered/Layered/Host/Refinement.lean` | `bodyEq_checkpoint_sim` | M5 | `c34cd01426` re-extraction | M |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_commit_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Declare.commit_checkpoint_owned_sim`) | M |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_declare_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Declare`, `engine_arbitrary_budget_sound`) | M |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_flush_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Flush`) | M |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_newInput_sim` | M5 | `c34cd01426` re-extraction (`Host.Transfer.Exclusive.inputNewBody_transfer`) | S |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_query_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Query`, `engine_arbitrary_budget_sound`) | M |
| `layered/Layered/Host/Refinement.lean` | `bodyEq_rollback_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Marks.rep_rollback_owned`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `core_arbitrary_budget_ok_det` | M5 | `c34cd01426` re-extraction; other sorry (`budget_beat_ok_no_abort`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `engine_arbitrary_budget_sound` | M5 | `c34cd01426` re-extraction; other sorry (`core_arbitrary_budget_ok_det`, `EngineFrame`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `flushCore_dispatched_workers` | M5 | `c34cd01426` re-extraction; other sorry (2b-8 worker-delivery replay) | M |
| `layered/Layered/Stateful/KernelSound.lean` | `kernel_sound_assembled` | M5 | other sorry (`execToConcurrent_trace_sim`, `AnswerSim.kernel_sound_of_trace_sim`) | S |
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
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_builders` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | M |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_inspect` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_memory` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_newInput` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim_viewOp` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | S |
| `layered/Layered/Stateful/StepSim.lean` | `stepGraph_sim` | M5 | `c34cd01426` re-extraction; other sorry (`Marks`, `Query`, `Declare`, `Flush`, `meaningOfInput_*`) | M |
| `src/LeapRefinement/Host/Concurrent.lean` | `wellBehavedCaller_session` | M5 | new (caller discipline); `ConcurrentRuntime.disjoint`/`.bracketed`, and so the replay proofs, rest on it | S |
| `src/LeapRefinement/Statement/NonVacuous.lean` | `twoLaneSerial_nil` | M5 | the witness runtime over `ProcessStart`/`CodePinned` (on `repin-c34cd01426-wip` @ `d1c40e8a15`); owed before final sign-off of `Runs` | M |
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
| `layered/Layered/Theorem.lean` | `kernel_sound` | M5 | other sorry (`KernelSound.kernel_sound_assembled`) | S |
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
| `layered/Layered/Check/Bind.lean` | `RangeVarsOK.mono`, `VarOK.mono`, `bind_loop0_ok`, `bind_loop1_ok`, `checker_bind_ok`, `consecutive_loop_ok`, `free_index_lt` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/CheckEq.lean` | `check_eq_frame` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/CheckSoundness.lean` | `engine_new_frozen_fields`, `nodeOverlayOK_of_base`, `quotient_declare_metalean_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/CheckTyped.lean` | `check_typed_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Checker.lean` | `export_level_eval`, `infer_sort_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Ctors.lean` | `CtorArg.mono`, `CtorCert.mono`, `CtorStep.mono`, `check_ctor_loop_err`, `check_ctor_loop_ok`, `check_ctor_ok`, `check_ctors_loop_ok`, `check_ctors_ok`, `checker_bind_post`, `ctor_step_ok`, `ctor_tele_loop_ok`, `subst_many_post` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvGrow.lean` | `StoreInv.env_congr`, `engineWorld_extends_rows`, `env_get_congr`, `get_closure_congr`, `view_class_congr`, `view_decl_congr` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvInsert.lean` | `decls_insert_rows`, `env_insert_err`, `env_insert_rows` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvName.lean` | `intern_name_kept`, `name_loop_kept` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvNames.lean` | `insert_cells`, `insert_grow`, `intern_name_cells`, `intern_name_frame`, `intern_name_grow`, `intern_name_keep`, `name_loop_cells`, `name_loop_frame`, `name_loop_keep` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvOK.lean` | `HeadsTableOK.env_grow`, `contains_decl_rows`, `contains_decl_total`, `engineWorld_decl_rows`, `engineWorld_knownDecl`, `engineWorld_knownReserved`, `engine_known_rows`, `env_get_rows`, `view_class_rows_env`, `view_class_total`, `view_decl_rows`, `view_nonrec_rows` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvOKSteps.lean` | `EnvOK.grow`, `declare_loop_envOK` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvOps.lean` | `str_name_interns` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/EnvTransaction.lean` | `arena_freeze_vals`, `env_begin_journaled`, `env_default_undo`, `env_insert_journaled`, `inductive_replace_journaled`, `intern_name_journaled`, `num_name_journaled`, `reserve_for_export_journaled`, `str_name_journaled` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/ExposeHead.lean` | `expose_head_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Fingerprints.lean` | `ConstArgsFp.det`, `ConstArgsFp.mono`, `ExprFp.det`, `ExprFp.mono`, `FingerprintsAgree.of_arenaExtends`, `FingerprintsValidFor.elim_expr`, `LevelFp.det`, `LevelFp.mono`, `fingerprint_of_valid`, `fingerprints_constant_expr_loop_sound`, `fingerprints_expr_loop_sound`, `fingerprints_level_loop_sound`, `fingerprints_level_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/FreshEngine.lean` | `checker_continuing_ok`, `checker_with_safety_extends`, `checker_with_safety_fields`, `checker_with_safety_ok`, `continuing_extends`, `engineWorld_extends_grow`, `fresh_engine_outer`, `phase_continuing`, `view_name_grow` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/HasOcc.lean` | `has_occ_false`, `has_occ_loop_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/IndApp.lean` | `ind_app_some` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Independent.lean` | `fieldIndex_of`, `indepClosed_no_free`, `independent_loop_ok`, `independent_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/InputBuilders.lean` | `arena_freeze_ok`, `env_new_invariants`, `flushNameTablesOK_of_cells_eq`, `input_level_sound`, `input_new_entry_sound`, `input_node_sound`, `input_num_name_sound`, `input_str_name_sound`, `nameTablesOK_of_cells_eq`, `storeInv_of_same_rows`, `terms_fork_leased_ok`, `terms_freeze_ok`, `terms_new_invariants`, `terms_retire_ok`, `terms_rewind_private_at_base` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/InputNewWorld.lean` | `arena_default_wf'`, `input_new_worldAgreesC`, `universes_default_cells` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/InputShape.lean` | `map_entry_occupied_flat`, `map_entry_vacant_flat`, `map_insert_flat` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Instantiate.lean` | `CacheInst.mono`, `InstGrow.refl`, `InstOK.level_grow`, `_root_.Layered.Terms.StoreOK.mono_levels`, `abstract_free_scope`, `abstract_range_go_scope`, `arenaLen_le_of_extends`, `inst_go_ok`, `instantiate_levels_identity`, `instantiate_levels_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/InternName.lean` | `intern_name_facts`, `intern_name_old_or_display`, `intern_name_shape`, `intern_name_spec`, `intern_name_tables`, `keyDisplay_extend`, `keyDisplay_lit`, `str_name_tables` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/LitScoping.lean` | `RawLit.mono` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Local.lean` | `checker_free_ok`, `checker_local_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/MapFlat.lean` | `interner_insert_flat`, `interner_remove_flat`, `map_remove_flat`, `terms_rewind_map_flat` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/MapJournal.lean` | `journaled_insert`, `journaled_remove`, `map_entry_journaled`, `map_get_overlay`, `map_get_remove`, `map_get_snap`, `map_insert_spec`, `map_insert_undo_none` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/MapSpec.lean` | `get_base_flat`, `get_base_loop_irrel`, `map_entry_with_key`, `map_get_congr`, `map_get_entry_occupied`, `map_get_entry_occupied_val`, `map_get_entry_vacant`, `map_get_entry_vacant_none`, `map_get_insert` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NameScoping.lean` | `LocalsScoped.add`, `NamesFresh.engine`, `RawNamed.mono` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NativeVerdicts.lean` | `NativeMatch.of_equal_cells`, `authorization_cells`, `authorized_verdicts`, `cells_of_values`, `record_frame_verdicts`, `record_verdicts`, `returned_of_le`, `verifier_receipts` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NdjsonBuilders.lean` | `expr_index_ok`, `expr_leaf`, `expr_record_sound`, `level_leaf`, `name_record_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NdjsonDeps.lean` | `depB_loop_induct`, `depS_loop_ok`, `dep_ok`, `deps_ok_iff`, `set_deps_ok_spec`, `test_and_set_deps_ok_spec` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/NdjsonTables.lean` | `indexMap_get_ok`, `indexMap_insert_ok`, `indexMap_next_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/PackageContext.lean` | `SpellingRouteTotal.of_owner_data`, `input_context_envOK`, `owner_lookup_total`, `refresh_context_cached`, `refresh_context_loop_spellings`, `spelling_rows` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/PackageVerdicts.lean` | `check_block_taken`, `finish_package_ok`, `stage_seed_loop`, `stage_store_fields`, `stage_store_frame`, `stage_store_from`, `take_package_store_fields`, `take_package_store_frame` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Positive.lean` | `ExposeStep.mono`, `PosWalk.mono`, `QuotePost.with_budget`, `checked_local_ok`, `positive_loop_ok`, `positive_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/QuoteInv.lean` | `FailureAt.of_engine`, `FailureAt.of_engineIn`, `FailureAt.post`, `FailureAt.quote`, `FailureAt.quoteIn`, `FailureIn.arena`, `LevelSteps.privGrow`, `PrivGrow.of_outer`, `PrivGrow.trans`, `QuoteContractIn_admissible`, `QuotePost.lt`, `QuotePost.node`, `QuotePost.of_engine`, `QuotePost.of_terms`, `QuotePost.redepth`, `QuotePost.refl`, `QuotePost.trans`, `certify_ok`, `checker_whnf_ok`, `eval_term_ok`, `infer_sort_post`, `lt`, `node`, `node_privGrow`, `of_engine`, `of_write`, `quote_body_step`, `quote_call_step`, `quote_contractIn`, `quote_fn_step`, `quote_inv`, `quote_invIn`, `quote_loop0_frame`, `quote_loop_step`, `redepth`, `reduce_ok`, `refl`, `toQuotePost`, `trans`, `types_agree_true` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Quotient.lean` | `check_quotient_type_frame` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/QuotientDeclareSound.lean` | `checker_new_default_native`, `checker_new_fields`, `quotient_declare_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/QuotientSteps.lean` | `QS.extend`, `bind_loop0_scope`, `bind_loop1_scope`, `checker_bind_scope`, `qs_local`, `qs_node` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/RecursiveArgument.lean` | `recursive_argument_loop_ok`, `recursive_argument_loop_scope`, `recursive_argument_ok`, `recursive_argument_scope` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/RecursorRule.lean` | `RecDecoded.mono`, `rule_loop_ok`, `rule_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/SameTerm.lean` | `same_term_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Scoping.lean` | `LocalsScoped.push`, `RawScoped.mono`, `RawScoped.of_closed` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/StringSchema.lean` | `c3_ok`, `c5_ok`, `of_list_shape_lam`, `syn_app`, `syn_bound`, `syn_constant`, `syn_level`, `syn_node`, `syn_pi`, `syn_sort`, `syn_succ`, `syn_zero` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/TermStep.lean` | `NativeAuthorizedFrame.authorized_iff`, `OuterOK.of_post`, `OuterOK.with_budget`, `OuterOK.with_depths`, `OuterOK.world`, `_root_.Layered.Nbe.Physical.Inv.level_step`, `_root_.Layered.Nbe.Physical.Inv.node_step`, `_root_.Layered.Nbe.Physical.Inv.term_step`, `_root_.Layered.Nbe.Physical.Inv.with_budget`, `_root_.Layered.Nbe.Physical.Inv.with_depths` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/TermsPrivExt.lean` | `ArenaGrowth.cells`, `LevelSteps.arena_growth`, `TermArenaGrowth.refl`, `TermArenaGrowth.trans`, `TermsPrivExt.levelsExt`, `TermsPrivExt.nodesExt`, `TermsPrivExt.of_base`, `TermsPrivExt.trans`, `abstract_range_go_growth`, `close_atom_growth`, `instantiate_go_growth`, `rawTermDenotes_lt`, `storage_free_variable_growth`, `storage_intern_growth`, `storage_node_growth`, `subst_level_growth`, `subst_levels_loop_growth`, `term_level_arena_growth`, `term_node_arena_growth`, `terms_abstract_free_growth`, `terms_abstract_free_priv_ext`, `terms_abstract_range_priv_ext`, `terms_app_priv_ext`, `terms_apps_loop_priv_ext`, `terms_instantiate_levels_growth`, `terms_level_priv_ext`, `terms_node_growth`, `terms_node_priv_ext` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Transaction.lean` | `arena_index_agree`, `authorizedAgrees`, `builderRun_inv`, `checkpoint_after_flush_frame`, `clear_view_current`, `flush_idle`, `input_checkpoint_frame`, `input_commit_frame`, `input_rollback_restores`, `input_rollback_world`, `keyDisplay_agree`, `nested_transaction_trace`, `rewind_loop_frame`, `settle_batch_loop_empty`, `staticWorld_agree`, `storage_rewind_vals`, `terms_checkpoint_spec`, `terms_rewind_restores` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/TypeFormers.lean` | `BinderFact.mono`, `BinderPolarity.mono`, `FormerCert.mono`, `FormerCertClean.mono`, `OpenedRun.lt_arena`, `ParamCert.mono`, `ParamsAhead.mono`, `ParamsAhead.of_locals`, `TeleSteps.mono`, `TeleStepsClean.mono`, `VarOK.grow`, `VarOK.idx_eq`, `_root_.Layered.Nbe.Physical.Inv.levels_step`, `annotation_ok`, `binders_valueFree_grow`, `check_type_formers_loop_ok`, `check_type_formers_ok`, `checker_local_inv`, `checker_local_post`, `ensure_sort_ok`, `former_pairwise`, `former_tele_loop_ok`, `former_tele_ok`, `subst_post` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Unannotate.lean` | `GadgetOK.mono`, `gadget_find_call_ok`, `unannotated_loop_ok`, `unannotated_ok` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/Uniform.lean` | `uniform_loop_ok`, `uniform_sound` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/ValidateAll.lean` | `check_dependencies_frame`, `check_dependencies_loop_frame`, `check_dependencies_loop_frame'`, `check_dependencies_monotonic_loop_frame`, `check_dependencies_monotonic_loop_frame'`, `mark_dependency_frame`, `string_literal_support_frame`, `validate_all_loop_safe`, `validate_all_safe`, `validate_rules_frame`, `validate_shape_safe` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/ViewRoutes.lean` | `includes_total`, `visible_total` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WorkerCertificate.lean` | `WorkerAttempt.derives_cert`, `inv_on_demand`, `worker_frozen_engine`, `worker_job_last_attempt` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WorldIn.lean` | `OuterOKIn.of_post`, `OuterOKIn.toOuter`, `OuterOKIn.world`, `_root_.Layered.Nbe.Physical.Inv.level_stepIn`, `_root_.Layered.Nbe.Physical.Inv.node_stepIn`, `_root_.Layered.Nbe.Physical.Inv.term_stepIn` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WorldMatches.lean` | `engineWorld_matches_with_authorization` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WorldPrefix.lean` | `engineWorld_extends`, `engineWorld_matches_prefix`, `engineWorld_matches_prefix_with_authorization`, `engine_known_env`, `view_nonrec_env` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Session/Core.lean` | `InputCore.fingerprintsTo`, `MapEmpty.get`, `declaration_identity_idle`, `fingerprintsAgree_of_cells` | M2 | none (proof port to the packed store) | M |
| `layered/Layered/Check/WriterFreshSections.lean` | the eleven fresh-branch section specs (`Write*FreshSpec`, `PackedDecodeRoundTripSpec`, `StorageTableSpec`), hypotheses of the proved `fresh_writer_decodes_of_sections` | M6 | none (Row 16) | M |
| `layered/Layered/Check/WriterExtendingSections.lean` | the extending section specs `Write*ExtendingSpec` (hypotheses of the proved `extending_writer_decodes_of_sections`), `HashesFromBaseTableSpec`, and `IsOverriddenOrRemovedSpec`/`SortedLocalEntriesSpec` (each its own obligation, used under `WriteDeclsExtendingSpec`) | M6 | none (Row 16) | M |
| `layered/Layered/Check/WriterBootstrap.lean` | `EncodeBootstrapLayoutSpec`, hypothesis of the proved `encode_bootstrap_registry_of_parts` | M6 | none (Row 16) | M |
| `layered/Layered/Check/CheckBlockBasics.lean` | `recursorNamesAuthFrame` | M3 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/CheckBlockNested.lean` | `nestedPrefixFrame` | M3 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/FreshEngine.lean` | `authorizedNatReserved` | M3 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/GenerateInnerBasics.lean` | `computationRulesFrame` | M3 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/GenerateNested.lean` | `occurrencesFrame`, `originalCtorsFrame`, `restoredFrame` | M3 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/PageTrim.lean` | `pagesTrimLaw` | M4 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/WriterBootstrap.lean` | `encodeBootstrapLayoutSpec` | M6 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/WriterDecodes.lean` | `extendingWriterDecodes`, `freshWriterDecodes`, `writerDecodesAny` | M6 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/WriterExtendingSections.lean` | `isOverriddenOrRemovedSpec`, `sortedLocalEntriesSpec`, `writeDeclsExtendingSpec`, `writeExtraExtendingSpec`, `writeHintsExtendingSpec`, `writeLevelArgsExtendingSpec`, `writeLevelsExtendingSpec`, `writeNamesExtendingSpec`, `writeNatsExtendingSpec`, `writePackedNodesExtendingSpec`, `writeStrsExtendingSpec`, `writeWideMasksExtendingSpec` | M6 | none (discharges a premise `Prop`) | S |
| `layered/Layered/Check/WriterFreshSections.lean` | `packedDecodeRoundTripSpec`, `storageTableSpec`, `writeExtraFreshSpec`, `writeHintsFreshSpec`, `writeLevelArgsFreshSpec`, `writeLevelsFreshSpec`, `writeNamesFreshSpec`, `writeNatsFreshSpec`, `writePackedNodesFreshSpec`, `writeStrsFreshSpec`, `writeWideMasksFreshSpec` | M6 | none (discharges a premise `Prop`) | S |

## Wave 2a Handover (`repin-c34cd01426`, pausing before M2 proofs close)

### Confirmed M2 finish line (agreed with 2b, measured against `Kernel/Funs.olean`)

- **Terms (6 remaining):** `Layered.Terms.{Abstract, AbstractRange, Import, StoreBuilders, ScopeContract, Substitute}` (`Layered.Check.Unwind` is green).
- **NbE (3 leaves + 8 assembly):** leaves `Layered.Nbe.Physical.{Infer, EvalApp, SpineType}` (`SpineType` has 2 `ty_pi` `Option` errors at lines 261 and 296, owned by 2b); assembly `Layered.Nbe.Physical.{BatchA1Check, BatchBCheck, BatchC1Check, BatchC2Check, BatchDCheck, CoreSoundness, OuterNbe}` and `Layered.Nbe.NbeSoundness`. Already green on `fd7185ea7f`: `Layered.Nbe.Physical.{Contracts, EngineTermsFrame, EvalLeaf, EvalMemo}`, `Layered.Nbe.{FieldExchange, RawSupport, SupportSubst}`.
- **Rep layer (4 files, open writer task for Wave 1):** `Layered.Sim.RepModel`, `Layered.Stateful.{Phys, EngineFrame, Rep}`. All four still carry pre-`fd7185ea7f` fields (`scope.nodes`, `scope.meta`, `nbe.Failure`, S1/S2/S3 `s.checks`/`s.pending`/`defer_submit`/`dep_graph`/`context_source`/`PendingBatch`, `Terms.checkpoint : Usize × Usize`), and `Phys` (25 sorries) + `EngineFrame` (59 sorries) still hold their statement-stub sorries. In addition, `RepModel` imports `Layered.Session.Reach` and `Phys`/`Rep` import `Layered.Check.{InstantiationInvariant, Transaction, PackageVerdicts, StorePool, NdjsonDeps, EntryPhysCore, PackageContext, EnvTransaction}`, transitively pulling in ~90 unported `Layered.Check.*` and `Layered.Session.*` files (`CheckSoundness`, `InductiveSoundness`, `ValidateAll`, `QuotientDeclareSound`, etc.). Wave 1 owns the design call (decouple `RepModel`/`Phys`/`EngineFrame`/`Rep` from `Reach`/`Check.*`, or port those `Check` modules first) and the `fd7185ea7f` statement update so 2b has target statements for the Rep half of M2.

### Open statement items handed to Pair 1 (Wave 1)

- **Host upper files and zero-in-house-trust rows:** `Host/ResourceReplay.lean` has H1 (`onceLockGetMutBack`) wired and green (`0db96a1954`; `Host.{ResourceReplay, Runtime, ActivationReplay, PublicReplay, AtomicReplay, ActivationHistory, ThreadProgram}` all green, 0 sorry). Still waiting on W3: (1) sealing the 14 host stand-ins (`X.eq_source`/`X.source` — fix any proof unfolding them or using `rfl`/`decide`); (2) regenerated `Host/Generated/*` body modules, after which `Host/Transfer/{Exclusive, EnvBranches, Chains}.lean` must be ported to the derived names (`Leap.Host.Generated.Body.Kernel.*`), dropping `harc : ArcGetMutIsModel` and `Chains.lean`'s duplicate `save_decls` chain (now in `Inductive.lean`), and updating `EndStatement/ModuleBodies.lean:97-98` (`.factors.recover` → `.recovers`); (3) W3 extracting `parse/checkers.rs`, `catch_worker`, `next_checkpoint`, `flat::Mapped`, `section_hash`, and drop events, after which Pair 1 writes the pure-std host rows per `/home/agent/scratch/inv/pool-std-rows-fable.md` and `/home/agent/scratch/inv/small-and-opaque-rows-astra.md` (keeping `Limits::declaring`, `CancelToken::poll`, `pass`, `claim_range`, `storeSize`, `decodedBytes` unconstrained, and not strengthening the two intentionally weaker std rows without Fable + Astra sign-off) plus the derived worker-pool / `catch_worker` / `next_checkpoint` contracts and `Statement/NonVacuous.lean` re-target. Cleanup when touching those files: drop dead `snapshotCreate`/`snapshotLoadMapped` from `EndStatement/Calls.lean` and `audit/contracts/expected.tsv`, and delete `PORT-c34cd01426.md` once the port is green.
- **Row 16 (`WriterDecodes`, converse directory lemma, and section decomposition):** the three assemblies `fresh_writer_decodes_of_sections`, `extending_writer_decodes_of_sections` and `encode_bootstrap_registry_of_parts`, with `base_image_reads` and `decodeRegistry_bootLayout`, are proved with no `sorryAx`; what remains is the section specs they take.
- **`Layered/Stateful/ModuleImport.lean`:** Clean, Astra-signed (`55e0e5e530`), zero uncommitted edits, handed to Pair 1 (Wave 1).
- **Shared VM:** `bx_zux2amrd` (xlarge, 32 GB) is shared with 2b; `/home/agent/code/leap-repin-2a` is clean on `origin/repin-c34cd01426`, and 2b continues building in `/home/agent/code/leap-repin`.

## End-to-end chain (`kernel_sound_assembled`)

`lake build Layered.Theorem Layered.Stateful.DagSim Layered.Stateful.ModuleImport Layered.Stateful.HostBridge` on the port branch elaborates every `Layered.Check`, `Layered.Session` and `Layered.Stateful` module on the way, with the reopened proofs as `sorry`, and builds. `kernel_sound` is in `Layered.Theorem`, over `kernel_sound_assembled` in `Layered.Stateful.KernelSound`; the concurrent run against the derived kernel cores (StepSim §4) is `Layered.Host.Refinement`, which reaches no retired host module.

## Modules outside `kernel_sound_assembled`'s import closure

The end theorem's import closure (`Layered.Stateful.{KernelSound, DagSim, ModuleImport}`, with `HostBridge` and `Native/*` imported through `Stateful.Query`) has 394 modules. The modules outside it, as both reviewers agreed:

- **Needed: imported by registered release-audit claims** (`ReleaseAudit/Claims.lean`, `six/Six.lean`; closure of `Check.{Transaction, FootprintConsistent, ParseSoundness, FootprintRustBridge, KernelConsistent}`): 123 modules. Port and count.
- **Parked: the deferred NDJSON reader** (`audit/root-exclusions.tsv`, and the modules only they import): 54 modules. Not ported until the reader consumer resumes.
- **Audit-claims frames over the pre-S1 flush, to re-derive:** `Check.FlushIdle`, `Check.FlushPhys`, `Check.PoolGrowth` and `Check.WorkerSignatureFrame` (and `Check.FlushWorkers`, `Check.WorkerAttempts` over it), are stated through functions and fields the kernel no longer has (`Input::finish`, `Input::submit`, `pending`, `pending_batch`, `context_reset`, `validate_worker_signature` and the old fork fields). None of them discharges a premise of a statement in the end theorem's closure. They are re-derived against `flush_with_order`/`dispatch_batch` and the packed store after the module and DAG work. Until then they do not build, and the registered claim `rust_input_footprint_sound_and_consistent`, whose closure holds them, is not currently backed (marked in `audit/contracts/registry.tsv`, `ReleaseAudit/Claims.lean` and `six/Six.lean`). The versioned roots `m1_entry_stream_*`, `entry_stream_*` and `read_and_check_sound` depend on them too.
- **Needed by the end theorem through a premise:** `Check.VerifierFrameTheorem` (with `VerifierFrameLoops`, `VerifierFramePrim`, `VerifierFrameCore` under it) discharges `VerifierFrame`, which 35 statements in the end closure take (`inductive_declare_entry_sound` among them). It builds; `TermsFrame` is `VerifierFrame`'s conclusion over the packed store. What stays open is in the premise table below.
- **Ported, building with reopened proofs:** `Check.PageTrim` (the decoded-page agreements and `pagesTrimLaw`, out of `M4Framing`; 11 open), `Check.BaseTransport`'s `FrozenKeeps` transport of the frozen term storage (3 open), `Check.ThawHolder` (the frozen term storage is `snapshot.thaw.Frozen.storage`, thawed by `Storage::from_frozen`), `Check.ModuleBinds`, `Check.ModuleClosure`, `Check.ModuleLevelWrites`, `Check.ModuleOwnerTrace` (module artifacts) and `Check.VerifierRowInterpretation`, `Check.VerifierTelescope` (native verifier schema).
- **Not building, reached by the full-tree build at ebc9af58d4 now that their imports build:** `Check.ModulePacked` and `Check.ModuleTermWrites` are stated over the earlier hand model of the packed artifact rows (`bytes`, `nameBound`, `boundedId`, list-pair tables) and the unpacked term arena; they are restated over the extracted packed format (`flat.Data` with `Range Usize` tables, `Slice` rows, the packed term store) with the module-artifact work, as nothing in the end theorem's closure consumes them. `Host.Transfer.EnvBranches` (W3). `Check.ModuleDirectory` and `Check.ModuleOwnerJournal` build.
- **Proposed dead:** `Check.GenerateInnerFrame`, the input-field frame of inductive generation over fields the kernel no longer has (`checks`, `context_source`, `context_reset`). The wired inductive chain carries the context world across its steps with `HeadsKept` and frames stated over each input's own `.context` instead. It does not build; it is deleted once the refusal sims are settled.
- **Deleted:** `Check.EmptyWitness`, `Check.M4Artifacts` (retired; their registry roots are `versioned` at 114f87a9f1), `Check.CachedSteps`, `Check.SpellingReset` (the lazy context capture the kernel no longer has).
- **Parked with the NDJSON reader as well:** `Check.EntryPointsSoundness` (imported by `NdjsonCouple` and `NdjsonExport`), `Check.NdjsonFacts`, `Check.NdjsonFastLine` (imported by `NdjsonFacts` and `NdjsonRead`) and `Check.ExportAdmission` (the export route, through `ExportWorld` and `ExportMetalean`). They do not build against the current kernel and are ported when the reader consumer resumes. The Export record's admission is stated by none of them: the NDJSON export route needs its statement before the reader resumes, without an admission premise about runs. The reader also reaches `native::authorized` outside the modelled entry points (`inductive.add` via `Input.record`, and `check_queued_with_order` from `read_inner`): on revival, these routes need the same check the modelled entry points have, that they refuse a failed input first and supply `native_authorized_phys_frame`'s premises.
- **Wired into the end theorem's closure:** query soundness for `Stateful.Query`'s `query_answer_*_sound`/`query_loop_sim` (`Check.QueryRead`, `Check.QueryRetry` and what they import), and inductive and declaration checking for `Stateful.{Inductive, Declare}` (`Check.InductiveDeclareEntry`, `Check.CheckBlockNested`, `Check.NestedSetSupported`, `Check.QuotientDeclareSound`). Each open sim names the Check theorem it consumes in its "Proof route" docstring.
  - Inside module views (`RepM`): the inductive chain (`inductive_declare_entry_sound`, `GenerateNestedOK`, `NestedPrefixFrame` and the lemmas they compose) takes a total name map (`NameMapTotal`) and a total spelling route (`SpellingRouteTotal`) instead of an idle in-memory input, speaks of each input's own spelling context, and registers installed names in an active module (`DeclRegistered`); the arena vocabulary reads cells (`ArenaWF`, cell-based `arenaVals`). Quotients (`quotient_declare_entry_sound`, `quotient_package_entry_sound`) cover an import root too: on a root the name check reads the declaration's display through the view, and the prerequisites resolve to visible constants (`quotient.prerequisite`).
- **Needed, not yet wired into the end theorem** (a gap in the argument, not only the build):
  - Check soundness and the native verifier schema behind the worker certificate (`DeclDerivesCert`) and `HostBridge`: `Check.ArenaShrink`, `Check.BaseTransport`, `Check.CheckLevels`, `Check.DeclsFrame`, `Check.FingerprintSpec`, `Check.FixedSpellings`, `Check.LoadedHolder`, `Check.NameBuilderVerdicts`, `Check.QuoteMotive`, `Check.QuoteSound`, `Check.SchemaClosed`, `Check.StorageBase`, `Check.ThawHolder`, `Check.VerifierRowInterpretation`, `Check.VerifierTelescope`.
  - Module artifacts, the module end statement's exact products and replay, and Row 16's writer decoding, for `Stateful.{Module, ModuleImport}`: nothing in the end theorem's closure consumes `WriterDecodes`' specs or the `Check.Module*` composition yet (67 modules): `Check.DirChecks`, `Check.ModuleArtifactFrames`, `Check.ModuleArtifactReady`, `Check.ModuleBinds`, `Check.ModuleBlockCaptures`, `Check.ModuleCellPlacement`, `Check.ModuleClosure`, `Check.ModuleCodec`, `Check.ModuleCommit`, `Check.ModuleDeclarationReads`, `Check.ModuleDeclareFacts`, `Check.ModuleDirectImports`, `Check.ModuleDirectory`, `Check.ModuleDirectoryWrites`, `Check.ModuleEncoder`, `Check.ModuleEvidencePlans`, `Check.ModuleFootprint`, `Check.ModuleImportBridge`, `Check.ModuleInstallRows`, `Check.ModuleLevelWrites`, `Check.ModuleLiteralGuard`, `Check.ModuleLocalPlacement`, `Check.ModuleManifest`, `Check.ModuleManifestWrites`, `Check.ModuleNameFrame`, `Check.ModuleNameWrites`, `Check.ModuleNatural`, `Check.ModuleOpen`, `Check.ModuleOwnerJournal`, `Check.ModuleOwnerTrace`, `Check.ModulePacked`, `Check.ModulePayloadPlacement`, `Check.ModulePayloadReads`, `Check.ModulePayloadStore`, `Check.ModulePayloadWrites`, `Check.ModulePrefix`, `Check.ModulePublicationCursor`, `Check.ModuleQuotients`, `Check.ModuleReader`, `Check.ModuleReceiverPlacement`, `Check.ModuleReceiverRows`, `Check.ModuleRegistration`, `Check.ModuleRegistryPlacement`, `Check.ModuleReplayEq`, `Check.ModuleReplayNames`, `Check.ModuleReturns`, `Check.ModuleReturnsAssembly`, `Check.ModuleRuleFuel`, `Check.ModuleRulePayloads`, `Check.ModuleScope`, `Check.ModuleSectionWrites`, `Check.ModuleStructuralPlacement`, `Check.ModuleTableDecode`, `Check.ModuleTableRows`, `Check.ModuleTableWrites`, `Check.ModuleTermFields`, `Check.ModuleTermPlacement`, `Check.ModuleTermReads`, `Check.ModuleTermWrites`, `Check.ModuleUtf8`, `Check.ModuleWireView`, `Check.ModuleWriterAssembly`, `Check.ModuleWriterFields`, `Check.WriterBootstrap`, `Check.WriterExtendingSections`, `Check.WriterFreshSections`, `Check.WriterInputs`.
- **Session route: superseded and pruned.** The 47 declarations stated over `SessionReach`/`InputReach`/`InputReady`/`ReachData`/`FrameReach`/`ReachAll`/`FinishReady`/`BatchReach`, and the modules that held nothing else (`BlockEntry`, `Inputs`, `ReachBuilders`, `ReachStep`, `FlushJoin`), are deleted. The per-call lemmas kept in `Layered/Session` and the open `Stateful` proof each serves:
  - `BlockDeps` (`check_dependencies_undo`, `UndoStep.*`): `Marks.depUndoAt*`.
  - `Rollback` (`MapIdle.rollback`, `ViewsIdle.rollback`): `Marks.rollback_views_idle`.
  - `BlockMeta` (`install_metadata_step`): `Inductive.install_inductive_metadata_frame`. `BlockValidate` (`validate_all_step`) and `ValidateMap`: `Inductive.validate_all_frame`. `Inductive.declare_inductives_frame` and `declare_constructors_frame`: induct through the insertion loop with `env_insert_rows`/`env_insert_err`, carrying `IndFailCore` on both verdicts. `Inductive.install_rules_frame`: `replace_rows` in the loop, then the physical and store-reset fields. **Owed, not yet stated:** after a successful `generate_nested`, the members' `unsafe_` flag, on the `inductive_unsafe_block_body_sim`/`BlockUnsafeLayout` route; none of the three frames gives it. `Inductive.check_block_literals_frame` is proved directly: with `.Generated`, `check_block_literals` loops `check_string_literals` over the former and constructor types, and `string_literal_support` returns its input or sets `string_package` on either verdict. Route: `Check.string_literal_support_sp` gives `SPOnly` on both results, lifted through the two loops with `SPOnly.refl`/`trans` and the `partial_induct` pattern of `CheckBlockBasics`; destruct `SPOnly` for the record equality and rebuild `RepPhysFailed` fieldwise from `hp`. **Owed, not yet stated:** the end-chain lemma that restores `Rep` after an inductive declaration sets the flag needs `LiteralAdmission.cached` (`Check/NdjsonDeps`, a field of `Rep`): when `string_package` is set, the string-literal names are spelled. It is stated over the current `check_block_literals`, from `string_support_spelled` (`Check/RawReaders`) and the same two loop inductions.
  - `Install`, `DeclareInner`, `Mutual`: `Declare`'s `declare_repM_body_sim`/`declare_repM_sim`.
  - `ReadyRows` (`HolderOK.agree`, `baseHolder_grow`) and `TermsGrow` (`validate_growth`, `check_signature_growth`): `Flush`/`Phys` frames.
  - `Agrees`, `Bridge`, `FootIn`, `FingerprintBridge` (over `Check.FingerprintSpec`): `HostBridge`'s world agreement and `Query`'s answers.
  - Imported by kept modules or by the release audit: `DeclsCut` (by `Check.RawReaders`, `ReadyRows`), `BlockPhys` (by `BlockDeps`) and `BlockSteps`.
  - Deleted: `Check.DirChecksAny` (its proved hint-merge counting lemmas included), `Check.NestedDecls` and `Session.NestedFlags`; they last exist at f293965365.
  - Deleted: the legacy block chain `Session.BlockCheck`, `BlockRecord`, `BlockAddTyped`, `BlockOk` and `BlockLiterals` (`check_block_typed`, `add_typed_phys_ok`, the `GenerateNestedFrame`/`GenerateNestedLit` premises), and `Check.M4Framing`/`M4Views` (`M4InputCoupled`). No kept module imported them; they last exist at a0442e9e2c. The release manifest's `M4InputCoupled`/`M4Target` rows belong to versioned historical roots and go with the next full regeneration.
  - `ReachLocal` (`ViewCallOp.run_idle`): `Marks.rep_view_op_idle`. `ReachGrow`: `Marks.rep_phys_level`/`rep_phys_node`. `ReachFlush` (`DeclDerivesCert.mono_world`, `envJournaled_of_vals`) and `FlushReady` (`JobOf.*`, `natReservedOK_static`): `Flush`.
- **Kept:** `Nbe.Sound.WorldAgreesWitness` (satisfiability of the per-call hypothesis bundle `WorldAgreesC`; to be ported and registered as an audit root) and `Check.ConcreteWitnesses`; `Check.M2EnvJournaled` and `Check.JobsReady` (reused by the plan: the environment's journal and job readiness).
- **Internal proof obligation `WriteBootstrapDecodes`** (`Check.WriterDecodes`), taken by `Stateful.Module.bootstrap_encode_sim_of_decodes`: the writer's decoded rows, encoder tables and bootstrap registry for this input. It is composed from `fresh_writer_decodes_of_sections`/`extending_writer_decodes_of_sections` (both proved, over the section specs of `Check.WriterFreshSections`/`WriterExtendingSections`, which stay with their premise rows) and the bootstrap registry proof. A proved narrower statement for the one call the kernel makes can later retire both section modules.
- **Row 16's consumer** is stated in `Stateful.Module`. `snapshot_encode_sim` is restated to the one call the kernel makes (`write_bootstrap`: the registry at `BOOTSTRAP_SOURCE`), and `bootstrap_encode_sim_of_decodes` is its proof route from `WriteBootstrapDecodes` over `repM_writer_inputs`, `repM_bootstrap_views` and `byteBuf_sinkFollows`, with `DirChecks` from the loader's acceptance. So `WriterDecodesAny` (the empty-slice calls are tests) is off the end statement's path; what is owed instead is that a successful `Image.load` over the written bytes gives `loadDirectory … = ok` on them (O1). O1 (`loadDirectory_of_load`) is `LoaderAgrees.load_spec` with the 64-bit premise, but relating `BackingBytes`'s `as_ref` bytes to `flat.observe (flat.packBacking backing)` is blocked on W3 extracting `flat::Mapped` and `observe` (both host axioms today); it must not become a premise. `repM_writer_inputs`/`repM_bootstrap_views` need the representation to carry more than it does (Astra): `RepPacked.baseCoherence`'s `BaseImageOK` lacks `ExtendingBaseWitness`'s loaded image, decode, `DerivedAgree`, `EncoderTablesOK` and arena prefixes; `RepPacked` lacks `HintChainsOK`, `NamesUTF8`, `freeCanon`/`freeUnique` and the `< 2 ^ 31` bounds; and `ImageEncodesInput` does not carry `EncoderTablesOK`/`ExtendingBaseOK` through `from_image_sim`. `ModuleReturnsAssembly`/`ModuleEvidencePlans` target the older `EndStatement.Module` route rather than `DagSim`'s `Model.Module.Dag` and are to be re-examined.

## Outside the `Layered` umbrella until they build

`layered/Layered.lean` and `src/LeapRefinement.lean` import every unreached module that was built as a candidate at the port re-pin and builds. The modules below do not build there; each is an exemption in `kernel/verification/audit/root-exclusions.tsv` with the same category. `audit/check-imports.py` rejects an unreached module without an exemption, an exemption that became reachable or left the tree, a module-system import of a plain file, and, with `--oleans`, a reached module without build output. It does not discover an exempted module that starts building: its owner wires it into a root and removes its row. Grouped by category and by the module whose failure they inherit:
- parked, the NDJSON reader (`ExportAdmission`, `NdjsonFastLine`): `Check.ExportAdmission`, `Check.ExportMetalean`, `Check.ExportWorld`, `Check.NdjsonFacts`, `Check.NdjsonFastLine`;
- parked, proposed dead: `Check.GenerateInnerFrame`;
- pre-S1 deferred, the pre-S1 flush frames (`FlushIdle`, `FlushPhys`, `PoolGrowth`, `WorkerSignatureFrame`): `Check.ConcreteWitnesses`, `Check.FlushBatchPrep`, `Check.FlushPhys`, `Check.M2EnvJournaled`, `Session.ReachFlush`, `Session.ReachGrow`;
- needed-but-unwired, the packed module-artifact rows (`ModulePacked`, `ModuleTermWrites`), restated with the module-artifact work: `Check.ModuleArtifactFrames`, `Check.ModuleBlockCaptures`, `Check.ModuleCellPlacement`, `Check.ModuleCommit`, `Check.ModuleDeclareFacts`, `Check.ModuleEvidencePlans`, `Check.ModuleImportBridge`, `Check.ModuleInstallRows`, `Check.ModuleLocalPlacement`, `Check.ModulePacked`, `Check.ModulePayloadPlacement`, `Check.ModulePayloadReads`, `Check.ModulePayloadStore`, `Check.ModulePayloadWrites`, `Check.ModulePrefix`, `Check.ModuleReceiverPlacement`, `Check.ModuleReceiverRows`, `Check.ModuleRegistryPlacement`, `Check.ModuleReplayEq`, `Check.ModuleReplayNames`, `Check.ModuleReturns`, `Check.ModuleReturnsAssembly`, `Check.ModuleSectionWrites`, `Check.ModuleStructuralPlacement`, `Check.ModuleTableWrites`, `Check.ModuleTermFields`, `Check.ModuleTermPlacement`, `Check.ModuleTermWrites`, `Check.ModuleWireView`;
- needed-but-unwired, the host body chains and branch transfers (`Transfer.EnvBranches`): `Host.Transfer.Chains`, `Host.Transfer.EnvBranches`.

None of them is in the end theorem's import closure. Each joins its root when it builds.

At the milestone audit every required proof behind a pre-S1 deferred or needed-but-unwired row is accounted for in the audited build, either by its module or by a reviewed replacement that retires the old module; the module artifacts are entry points of leap's elaborator and CLI. For the parked groups: the NDJSON reader is revived with its consumer; `GenerateInnerFrame` stays proposed dead until decided.

The pre-S1 flush frames `Check.FlushIdle`, `Check.PoolGrowth` and `Check.WorkerSignatureFrame` also fail, and `ReleaseAudit.Claims` reaches them through `Check.FootprintRustBridge` → `Check.FlushWorkers` (and `Check.WorkerAttempts`). `ReleaseAudit.Claims` marks `rust_input_footprint_sound_and_consistent` as not currently backed, so `lake build Layered` fails there until those frames are restated. The `LeapRefinement` root fails at the old `Host.Generated` (`Site.tailCapacity`/`baseCapacity` no longer exist), which W3's host retirement removes. `Layered.lean` importing `ReleaseAudit.Claims` makes the proof umbrella depend on an audit module whose claim is not currently backed; that import goes when the frames are restated.

## Premises discharged by theorems

Every zero-argument `Prop` that a statement in `layered/` or `src/LeapRefinement/` takes as a hypothesis, with the theorem that discharges it. The status comes from a full-tree build of `repin-c34cd01426` @ ebc9af58d4 and `#print axioms` on each discharging theorem; `audit/premises/` holds the generator (`premises.py`), its inputs (the failing modules `failed.txt`, the listed trusted axioms `trusted-axioms.txt`, the std library laws of premises §0 `library-laws.txt`) and the raw `#print axioms` output (`axioms.log`). **proved**: its module builds and it uses only `propext`, `Classical.choice` and `Quot.sound`. **proved (trusted base)**: it also uses axioms of the approved trusted base (the extraction's external declarations in `generated/Kernel/*External.lean`, the std stand-ins in `models/KernelModel/`, and premises §0 of `stateful-layer-premises.md`). **open**: its module does not build, a `sorry` is in its closure, or it uses an axiom outside the trusted base (named). No discharging theorem uses an axiom outside the trusted base at this build. `#print axioms` does not see definitions: a theorem that unfolds a hand-written stand-in definition (such as `alloc.sync.Arc.get_mut`, `generated/Kernel/FunsExternal.lean:343`) counts that stand-in as trusted base too, and says nothing about the host replay that `ArcGetMutIsModel` and the `.exclusive` site carry. An extraction axiom for an in-house opaque function is trusted only as a constant, with no behaviour.

| Prop | Defined in | Uses | Discharging theorem | Status |
|---|---|---|---|---|
| `ArcBaseGetMutLaw` | `layered/Layered/Check/ArcLaw.lean` | 24 | `ArcGetMutLaw.base` | proved (trusted base) |
| `ArcGetMutIsModel` | `src/LeapRefinement/Host/Transfer/Exclusive.lean` | 16 | `arcGetMutIsModel` | proved |
| `ArcGetMutLaw` | `layered/Layered/Check/ArcLaw.lean` | 281 | `arcGetMutLaw` | proved |
| `AuthorizedEnvCongr` | `layered/Layered/Check/GenerateInnerBasics.lean` | 3 | `authorizedEnvCongr` | open (`sorry` in its closure) |
| `AuthorizedMono` | `layered/Layered/Check/FreshUniverse.lean` | 10 | `authorizedMono` | proved (trusted base) |
| `AuthorizedNatReserved` | `layered/Layered/Check/FreshEngine.lean` | 9 | `authorizedNatReserved` | open (`sorry` in its closure) |
| `BuiltinsValidateFrame` | `layered/Layered/Check/CheckBlockBasics.lean` | 48 | `builtinsValidateFrame` | open (`sorry` in its closure) |
| `ComputationRulesFrame` | `layered/Layered/Check/GenerateInnerBasics.lean` | 18 | `computationRulesFrame` | open (`sorry` in its closure) |
| `EncodeBootstrapLayoutSpec` | `layered/Layered/Check/WriterBootstrap.lean` | 2 | `encodeBootstrapLayoutSpec` | open (`sorry` in its closure) |
| `ExtendingWriterDecodes` | `layered/Layered/Check/WriterDecodes.lean` | 1 | `extendingWriterDecodes` | open (`sorry` in its closure) |
| `FreshWriterDecodes` | `layered/Layered/Check/WriterDecodes.lean` | 1 | `freshWriterDecodes` | open (`sorry` in its closure) |
| `IsOverriddenOrRemovedSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 5 | `isOverriddenOrRemovedSpec` | open (`sorry` in its closure) |
| `MapErrOkLaw` | `layered/Layered/Check/Transaction.lean` | 95 | `mapErrOkLaw` | proved (trusted base) |
| `NativeAuthorizedFrame` | `layered/Layered/Check/NativeMatches.lean` | 46 | `nativeAuthorizedFrame` | proved (trusted base) |
| `NestedPrefixFrame` | `layered/Layered/Check/CheckBlockNested.lean` | 2 | `nestedPrefixFrame` | open (`sorry` in its closure) |
| `OccurrencesFrame` | `layered/Layered/Check/GenerateNested.lean` | 4 | `occurrencesFrame` | open (`sorry` in its closure) |
| `OriginalCtorsFrame` | `layered/Layered/Check/GenerateNested.lean` | 4 | `originalCtorsFrame` | open (`sorry` in its closure) |
| `PackedDecodeRoundTripSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 2 | `packedDecodeRoundTripSpec` | open (`sorry` in its closure) |
| `PagesTrimLaw` | `layered/Layered/Check/PageTrim.lean` | 9 | `pagesTrimLaw` | open (`sorry` in its closure) |
| `RecursorNamesAuthFrame` | `layered/Layered/Check/CheckBlockBasics.lean` | 19 | `recursorNamesAuthFrame` | open (`sorry` in its closure) |
| `RecursorNamesFrame` | `layered/Layered/Check/CheckBlockBasics.lean` | 2 | `recursorNamesFrame_of` | open (`sorry` in its closure) |
| `RestoredFrame` | `layered/Layered/Check/GenerateNested.lean` | 4 | `restoredFrame` | open (`sorry` in its closure) |
| `SortUnstableByKeyLaw` | `src/LeapRefinement/EndStatement/Statement.lean` | 4 | — | library law (§0) |
| `SortUnstableByLaw` | `src/LeapRefinement/EndStatement/Statement.lean` | 3 | — | library law (§0) |
| `SortedLocalEntriesSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 3 | `sortedLocalEntriesSpec` | open (`sorry` in its closure) |
| `StorageTableSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 2 | `storageTableSpec` | open (`sorry` in its closure) |
| `VerifierFrame` | `layered/Layered/Check/EngineWorld.lean` | 35 | `verifierFrame` | open (`sorry` in its closure) |
| `WriteBootstrapDecodes` | `layered/Layered/Check/WriterDecodes.lean` | 1 | — | none yet (internal proof obligation; Row 16) |
| `WriteDeclsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeDeclsExtendingSpec` | open (`sorry` in its closure) |
| `WriteExtraExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeExtraExtendingSpec` | open (`sorry` in its closure) |
| `WriteExtraFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeExtraFreshSpec` | open (`sorry` in its closure) |
| `WriteHintsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeHintsExtendingSpec` | open (`sorry` in its closure) |
| `WriteHintsFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeHintsFreshSpec` | open (`sorry` in its closure) |
| `WriteLevelArgsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeLevelArgsExtendingSpec` | open (`sorry` in its closure) |
| `WriteLevelArgsFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeLevelArgsFreshSpec` | open (`sorry` in its closure) |
| `WriteLevelsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeLevelsExtendingSpec` | open (`sorry` in its closure) |
| `WriteLevelsFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeLevelsFreshSpec` | open (`sorry` in its closure) |
| `WriteNamesExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeNamesExtendingSpec` | open (`sorry` in its closure) |
| `WriteNamesFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeNamesFreshSpec` | open (`sorry` in its closure) |
| `WriteNatsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeNatsExtendingSpec` | open (`sorry` in its closure) |
| `WriteNatsFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeNatsFreshSpec` | open (`sorry` in its closure) |
| `WritePackedNodesExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writePackedNodesExtendingSpec` | open (`sorry` in its closure) |
| `WritePackedNodesFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writePackedNodesFreshSpec` | open (`sorry` in its closure) |
| `WriteStrsExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeStrsExtendingSpec` | open (`sorry` in its closure) |
| `WriteStrsFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeStrsFreshSpec` | open (`sorry` in its closure) |
| `WriteWideMasksExtendingSpec` | `layered/Layered/Check/WriterExtendingSections.lean` | 1 | `writeWideMasksExtendingSpec` | open (`sorry` in its closure) |
| `WriteWideMasksFreshSpec` | `layered/Layered/Check/WriterFreshSections.lean` | 1 | `writeWideMasksFreshSpec` | open (`sorry` in its closure) |
| `WriterDecodesAny` | `layered/Layered/Check/WriterDecodes.lean` | 1 | `writerDecodesAny` | open (`sorry` in its closure) |

The axioms beyond Lean's three of the four *proved (trusted base)* rows: `ArcGetMutLaw.base` uses `flat.Mapped`. `authorizedMono` and `nativeAuthorizedFrame` use the hash, `fmt` and `to_string` externals of `Bool`, `Isize`, `Slice`, `Str`, `U128`, `U32`, `Usize`, `Option`, `BigUint`, `FromUtf8Error`, `TryFromIntError`, `Utf8Error` and `PoisonError`, `alloc.fmt.format`, `core.mem.size_of`, `num_bigint.Model.padUnsignedDecimal`, the `str` range-indexing externals (`RangeFromUsize`'s `get_unchecked`/`get_unchecked_mut`), and `flat.Mapped`/`flat.observe`. `mapErrOkLaw` uses a subset of those: the hash externals of `Isize`, `U128`, `U32`, `Usize`, `Str`'s `fmt`, the three error `fmt` externals, `core.mem.size_of`, and `flat.Mapped`/`flat.observe`.

- Owed by the consumer of `Native.Sound.verifier_op_sound` (none in the closure yet): `hDepHead` and `hPredHead`, that the closure's entries for the op's dependencies and for `Nat.pred` denote heads, from `native.Closure.of` and `WorldAgreesC`. These are parameters of `verifier_op_sound` (`Stateful/Native/Sound.lean`) and `Native/PrimRec.lean`, not zero-argument Props, so the table does not list them.
- Interim in-house premise, closed by W3's transparent-pool batch: `hPool` (the shape of `InHouseShellOps.poolRunAndWaitLaw`: a handle `Checkers::run` gave and `Handle::wait` joined returns a value of `Work::run` on the submitted work), a parameter of `Check.dispatch_batch_ok` (FlushFrames), `FlushOwner.flush_owner_frame`, `SavedBatch.submitted_worker_start`, `CallDecls`, `FlushBatchPrep` and `M2EnvJournaled` (five statements).
- Interim in-house premise, closed by W3's transparent pool and the `catch_worker` extraction: `Stateful.Flush.FlushWorkerContracts` (`dispatchedWait`, `workerCatch`, `recheckCatch`), taken by `DagSim.dag_step_local`.
- Replay obligation, open: a producer of `Host.Refinement.WorkerCatchRepliesOK` for the cursors sliced from a replayed log (every `.Ok` catch reply is what the caught closure's derived core returns on an inner cursor satisfying `CursorContractsOK`). `CursorContractsOK` constrains only the `.exclusive` replies; where a worker fork can reach a page-cache read, the unpacked/snapshot fact it needs comes from `dispatch_batch` or the replay invariant, not from `CursorContractsOK`.

## Pair 1 Prover Queue — Paper-Plan Mapping (`stateful-layer-*.md`)

All Pair 1 proving (`1s` active; `2c` and `1c` paused) follows `ideas/kernel-soundness/stateful-layer-*.md` on `origin/stateful-layer-plan`. Every active or queued row cites its paper file and section; every unmapped or pre-blueprint row is stopped and held pending reviewer triage and the frontier blueprint walk.

### Active queue (`1s` — mapped, continuing)

| Module | Rows | Paper file & section | Notes |
|---|---|---|---|
| `Layered/Check/EnvOK.lean` | `HeadsTableOK.env_grow` | `stateful-layer-frame.md` §1.1, `stateful-layer-rep.md` §2 | Direct `sorryAx` dep of `Declare.install_immediate_sim` / `install_deferred_sim`; proved via `HeadsTableOK`'s empty `decl_meta` without touching `view_class_rows_env` (Writer 2). |
| `Layered/Stateful/Declare.lean` | `install_deferred_sim` | `stateful-layer-m1a.md` §6.2, `stateful-layer-fields.md` §4 | Deferred safe `Axiom`/`Definition`/`Theorem`/`Opaque` installation onto `jobs` + `Rep`. |
| `Layered/Stateful/Declare.lean` | `mutual_definition_block_sim` | `stateful-layer-m1a.md` §6.3 | Mutual unsafe/partial definitions block installation. |
| `Layered/Stateful/Declare.lean` | `quotient_check_eq_sim`, `quotient_check_quotient_type_sim`, `quotient_check_primitive_sim`, `quotient_declare_sim` | `stateful-layer-m1a.md` §6.4, `stateful-layer-m6.md` §2.3 | `quotient_check_eq_sim` / `quotient_check_primitive_sim` held on the identity-fast-path / `Model.Inv` restatement (Pair 1 statement fix). |

### Next mapped Pair 1 queue (for `1s` after `Stateful/Declare.lean`)

| Module(s) | Open rows | Paper file & section | Notes |
|---|---|---|---|
| `Layered/Check/NdjsonDeps.lean` (2 of 6 rows only) | `dep_ok`, `depB_loop_induct` | `stateful-layer-rep.md` §2 | Reached by proved `Declare.check_dependencies_rep_frame`. The other 4 rows in this file are NDJSON-only and on hold below. |
| `Layered/Stateful/HostBridge.lean` | `keepClosed_of_coneRefsClosed`, `predBindingTable_denoteCoord_eq` | `stateful-layer-m1b.md` §1.4, `stateful-layer-end.md` §2.4 | Host/model row & cone bridge. |
| `Layered/Stateful/EngineFrame.lean` | 35 rows (`engine_*_names_frame`, `quote_phys_frame`, `diagnostic_*`/`exception_*`/`error_attach_*`, `engine_*_phys_frame`, `checker_*_phys_frame`, `error_import_phys_frame`) | `stateful-layer-frame.md` §3 (Steps 1, 3, 4, 5) | Pure physical `Engine`/`Checker` frame lemmas. |
| `Layered/Stateful/Flush.lean` | 26 rows (`check_job_*`, `check_typed_sound`, `check_declaration_sound`, `check_one_*`, `check_positions_*`, `worker_*`, `covered_indices_sound`, `settle_*`, `pooled_store_ok`, `release_batch_frame`, `join_abandoned_frame`, `recheck_*`, `dispatch_batch_phys_frame`, `check_queued_with_order_sim`, `flush_with_order_sim`, `checkpoint_sim`, `{whnf,infer,is_def_eq}_under_sim`) | `stateful-layer-rep.md` §§2–4, `stateful-layer-fields.md` §§1.3/4/6, `stateful-layer-frame.md` §4, `stateful-layer-m1a.md` §6.6, `stateful-layer-end.md` §2.4 | Flush/worker/settle/recheck/checkpoint/query simulation chain. |
| `Layered/Stateful/Inductive.lean` | 98 rows (`identical_inductive_sim`, package store/verdict lifecycle, `with_saved_decls`, S0–S7/N1–N6 stage frames, `inductive_unsafe_block_body_sim`, §2.9 cone reachability, `inductive_add_typed_body_{ok,err}`, `declare_flagged_body_sim`, `declare_body_sim`) | `stateful-layer-m3-inductive.md` §§1.1–2.9 | Inductive block decomposition and top-level `declare` wrapper. |
| `Layered/Stateful/InductiveZeroRank.lean` | 22 rows (`collect_*`, `zero_rank_*`, `nested_*`, `check_zero_rank_frame`) | `stateful-layer-m3-inductive.md` §2.2 (Row N4), `stateful-layer-m1c/zero-graph.md` | Zero-rank nested inductive check. |
| `Layered/Stateful/Native/{Core,DecideFuel,FixOps,Sound}.lean` | 61 rows | `stateful-layer-m1b.md` §§1–4 | Native arithmetic verifier schema soundness (`native_verify_verifiedClosed`, `nativeMatch_verifiedClosed`). |
| `Layered/Stateful/{Module,ModuleImport,DagSim}.lean` | 95 rows (subset retained by Writer 2's blueprint) | `stateful-layer-m6.md` §§4.2, 5.2 | Hold duplicate rows until Writer 2's M6 skeletons wire `Check.Module*` and `Check.Writer*`. |
| Supporting `Layered/Check/` closures directly on the paper route | `Check/EnvOK` (6 non-`decl_meta` rows: `contains_decl_*`, `view_decl_rows`, `engine_known_rows`, `engineWorld_known*`), `Check/FreshEngine` (5), `Check/EnvNames` (8), `Check/InternName` (5), `Check/EnvName` (1), `Check/EnvOps` (1), `Check/MapSpec` (`name_map_contains_key`), `Check/PackageContext` (4), `Check/PackageVerdicts` (7), `Check/RecordedStore` (1), `Check/KnownResolutions` (1), `Check/Transaction` (16), `Check/CommitRewind` (8), `Check/DeclsFrame` (2), `Check/InputBuilders` (12), `Check/WorldMatches` (1), `Check/QueryReclose` (3), `Check/VerifierRewind` (1), `Check/QuotientDeclareSound` (1), `Check/QuotientDecls` (7), `Check/QuotientReplayFrame` (3), `Check/InductiveDeclareEntry` (1), `Check/CheckBlockNested` (3), `Check/NestedSetSupported` (1), `Check/CheckBlock` (2), `Check/AddTyped` (1), `Check/AddTypedFlat` (2), `Check/GenerateInnerBasics` (1), `Check/GenerateInnerOk` (1), `Check/GenerateNested` (1), `Check/InductiveEndToEnd` (2), `Check/InductiveFront` (1), `Check/FreshUniverse` (7), `Check/SameTerm` (1), `Check/StageTrack` (3), `Check/StageTransport` (1) | `stateful-layer-frame.md` §§1–3, `stateful-layer-rep.md` §§1–3, `stateful-layer-m1a.md` §§6.4–6.6, `stateful-layer-m3-inductive.md` §§1.3–2.9 | Only prove rows confirmed in the `sorryAx` cone of a blueprint skeleton or proved `Stateful` lemma. Exclude `Check/EnvOK`'s 3 `decl_meta` rows (Writer 2) and HostRef's claimed rows (`HoldsRefusal`, `QueryRetry`, `PagesUnpacked`, `MutualDecls`, `CheckSoundness.quotient_declare_metalean_sound`, `InputNewWorld.input_new_worldAgreesC`). |

### Paused DeepSeek / Opus provers (`2c`, `1c`)

- **`2c` (paused, 0 rows running)** and **`1c` (paused, 0 rows running):** no rows are queued on either prover until Writer 2's blueprint walk identifies mapped rows whose old bodies splice cleanly (triaged before dispatch under the DeepSeek rule).

### Stopped / Unmapped / On-Hold rows (excluded from Pair 1 proving)

1. **NDJSON reader (out of scope — unmapped to `stateful-layer-*.md`):**
   - `Check/NdjsonDeps.lean` (4 of 6 rows: `deps_ok_iff`, `set_deps_ok_spec`, `test_and_set_deps_ok_spec`, `depS_loop_ok`)
   - `Check/NdjsonBuilders.lean` (5 rows: `name_record_sound`, `level_leaf`, `expr_index_ok`, `expr_leaf`, `expr_record_sound`)
   - `Check/NdjsonFootprint.lean` (3 rows: `DepClosed.tables`, `params_within_fast_tables`, `install_footprint`)
   - `Check/NdjsonInductive.lean` (4 rows: `name_ok`, `expr_ok`, `IngestTablesOK.with_t`, `add_export_block_ok`)
   - `Check/NdjsonInstall.lean` (10 rows: `MarksBelow.of_dep_mono`, `InputOuterEq.maps`, `fingerprint_of_frame`, `InstallKeeps.{tables,dep,dep_mono,grow}`, `{install,constantArm,quotArm}_depClosed`)
   - `Check/NdjsonTables.lean` (3 rows: `indexMap_{get,next,insert}_ok`)
   - `Check/JobsReady.lean` (9 rows — only imported by parked `Check.NdjsonFacts`)
   - `Check/FootprintConsistent.lean` (`witness_kept_cases`, 1 row — no importer, release-audit/NDJSON claim)
2. **Legacy Session-route / pre-blueprint `Check` & `Session` rows (held pending Writer 2's blueprint walk — do not prove until reached from the end theorems):**
   - `Check/M1Coupling.lean` (2 rows: `M1InputCoupled.settled_coverage`, `staticWorld_decl_eq_rows`)
   - `Check/CallDecls.lean` (6 rows), `Check/CallFacts.lean` (20 rows), `Check/DeclareFrames.lean` (45 rows), `Check/DepForLiterals.lean` (3 rows), `Check/InstallDecls.lean` (8 rows), `Check/InstallFrame.lean` (5 remaining rows: `check_dependencies_*_install_core`, `mutual_definitions_*_outer_eq`; `RepStep` already uses only the proved `check_uninterpreted_expr_loop0_loop0_eq'`)
   - `Check/FlushFields.lean` (4 rows), `Check/FlushFrames.lean` (11 rows), `Session/Flush.lean` (11 rows), `Session/Install.lean` (3 rows)
3. **Outside `kernel_sound_assembled`'s current import closure (mapped in principle to `stateful-layer-m6.md` §§3.1–3.3, 5.2 / `fields.md` §3, held until Writer 2's M6/Flush blueprint wires them):**
   - `Check/BaseTransport.lean` (24 rows), `Check/PageTrim.lean` (11 rows), `Check/NameBuilderVerdicts.lean` (2 rows)
   - `Check/ModuleNameFrame.lean` (4 rows — `str_name_decl_frame`/`num_name_decl_frame` also need `compact_name_intern = none` restatement if retained), `Check/ModuleDeclarationReads.lean` (`singleton_insert`, 1), `Check/ModuleRuleFuel.lean` (4), `Check/ModuleScope.lean` (4), `Check/ModuleTermReads.lean` (`TermRowsRead.store_ok`, 1)
   - `Check/WriterBootstrap.lean` (1), `Check/WriterDecodes.lean` (3), `Check/WriterExtendingSections.lean` (12), `Check/WriterFreshSections.lean` (11)
