use std::path::PathBuf;
use std::process::Command;

// The parser lives in the binary. Use its lexer and token table to stage the fixture's import graph.
#[path = "../src/parse/chars.rs"]
mod chars;
#[allow(dead_code)]
#[path = "../src/parse/lex.rs"]
mod lex;
#[allow(dead_code)]
#[path = "../src/parse/tokens.rs"]
mod tokens;

/// A fixture project's directory, and the pinned project whose dependency data it builds on.
struct Project(PathBuf, &'static str);

impl Project {
    fn temporary(name: &'static str) -> Self {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let k = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("leap-checkpoints-{}-{k}-{nonce}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Self(path, name)
    }
}

/// The pinned project a fixture module belongs to: its dependency environment, parser export and kernel export are
/// the fixture's.
fn pinned_project(module: &str) -> &'static str {
    match module.split('.').next().unwrap() {
        "CompPoly" => "comppoly",
        "Aeneas" | "AeneasMeta" => "aeneas",
        root => panic!("fixture module {module}: {root} is no pinned project's (CompPoly, Aeneas)"),
    }
}

/// The build cache every fixture build of this test run shares (`LEAP_BUILD_CACHE`): one dependency snapshot and one
/// kernel image per dependency set, removed when the run exits.
static RUN_CACHE: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();

/// The fixture builds running at once, at most one per 4 GiB of the memory available when the run started.
static RUNNING: std::sync::Mutex<usize> = std::sync::Mutex::new(0);
static FINISHED: std::sync::Condvar = std::sync::Condvar::new();

fn build_slots() -> usize {
    static SLOTS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SLOTS.get_or_init(|| {
        let meminfo = std::fs::read_to_string("/proc/meminfo").unwrap();
        let available_kib: usize = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:"))
            .and_then(|v| v.split_whitespace().next()?.parse().ok()).expect("MemAvailable");
        (available_kib >> 22).max(1)
    })
}

fn run_cache() -> &'static std::path::Path {
    RUN_CACHE.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("leap-fixture-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        extern "C" fn remove() {
            if let Some(dir) = RUN_CACHE.get() { let _ = std::fs::remove_dir_all(dir); }
        }
        assert_eq!(unsafe { libc::atexit(remove) }, 0, "remove the run's build cache at exit");
        dir
    })
}

/// A fixture project's builds keep their dependency snapshot in the run's cache (`run_cache`), not under the project.
impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn synchronous_auxiliary_declarations_see_their_checked_prefix() {
    check_project(&[("CompPoly", include_str!("fixtures/synchronous_auxiliary_declarations.lean"))]);
}

#[test]
fn wide_naturals_do_not_alias_expression_indices_or_parameter_counts() {
    check_project(&[("CompPoly", include_str!("fixtures/wide_meta_nat.lean"))]);
}

#[test]
fn native_simp_preserves_callback_import_dependencies() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_callback_import_dependencies.lean"))]);
}

#[test]
fn lean_tactic_handlers_keep_their_ambient_context() {
    check_project(&[("CompPoly", include_str!("fixtures/tactic_ambient_context.lean"))]);
}

#[test]
fn nested_term_elaborators_see_the_callers_extension_state() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/term_elab_caller_extensions_producer.lean")),
        ("CompPoly", include_str!("fixtures/term_elab_caller_extensions_consumer.lean")),
    ]);
}

#[test]
fn runtime_pointer_sharing_references_floats_and_eval_errors() {
    for (module, source) in [
        ("CompPoly", include_str!("fixtures/runtime_sharecommon_state.lean")),
        ("Aeneas", include_str!("fixtures/runtime_sharecommon_mpz.lean")),
        ("CompPoly", include_str!("fixtures/runtime_st_ref_identity.lean")),
        ("CompPoly", include_str!("fixtures/runtime_float_nan_bits.lean")),
        ("Aeneas", include_str!("fixtures/runtime_eval_const_sorry.lean")),
    ] {
        check_project(&[(module, source)]);
    }
}

#[test]
fn trythis_rw_preserves_fvars() {
    check_project(&[("AeneasMeta", include_str!("fixtures/trythis_rw_preserves_fvars.lean"))]);
}

#[test]
fn mvcgen_suggests_instantiated_local_type() {
    check_project(&[("AeneasMeta", include_str!("fixtures/mvcgen_suggests_instantiated_local_type.lean"))]);
}

#[test]
fn scoped_simp_and_instance_survive_failed_branch() {
    check_project(&[("CompPoly", include_str!("fixtures/scoped_rollback.lean"))]);
}

#[test]
fn local_simp_entries_end_with_their_module() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/local_simp_producer.lean")),
        ("CompPoly", include_str!("fixtures/local_simp_consumer.lean")),
    ]);
}

#[test]
fn coercion_unfolding_tags_reach_lean_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/coe_decl_producer.lean")),
        ("CompPoly", include_str!("fixtures/coe_decl_consumer.lean")),
    ]);
}

#[test]
fn instance_reducibility_is_visible_from_header_onward() {
    check_project(&[("CompPoly", include_str!("fixtures/instance_header_reducibility.lean"))]);
}

#[test]
fn scoped_reducibility_is_exported_and_ends_with_its_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/scoped_reducibility_producer.lean")),
        ("CompPoly", include_str!("fixtures/scoped_reducibility_consumer.lean")),
    ]);
}

/// Lean code that restores earlier environments thousands of times sees the declarations it kept and none it dropped.
#[test]
fn backtracking_lean_code_sees_what_it_kept() {
    check_project(&[("CompPoly", include_str!("fixtures/epoch_backtracking.lean"))]);
}

/// Lean code that restores the state from before a cached auxiliary theorem and makes it again gets one its restored
/// environment has, in a declaration's tactic and in a command.
#[test]
fn restored_lean_code_remakes_cached_aux_theorem() {
    check_project(&[("CompPoly", include_str!("fixtures/aux_theorem_restore.lean"))]);
}

/// Lean code that makes a cached auxiliary theorem, makes it again in a state from before it and returns to the later
/// state finds the first one there, and the proof using it checks.
#[test]
fn returning_lean_code_finds_its_aux_theorem() {
    check_project(&[("CompPoly", include_str!("fixtures/aux_theorem_forward.lean"))]);
}

/// `#eval` of a command action elaborating the commands it generates runs them in the environment it restored, and
/// the next `#eval` adds its own `_eval`.
#[test]
fn evaluated_command_actions_elaborate_in_the_restored_environment() {
    check_project(&[("CompPoly", include_str!("fixtures/eval_generated_commands.lean"))]);
}

#[test]
fn by_elab_runs_bracketed_and_indented_sequences() {
    check_project(&[("Aeneas", include_str!("fixtures/by_elab.lean"))]);
}

/// Lean tactic code that realizes a definition's equations natively, restores the state from before it and uses them
/// natively again finds the realization.
#[test]
fn restored_lean_code_finds_realized_equations() {
    check_project(&[("CompPoly", include_str!("fixtures/equations_restore.lean"))]);
}

/// The equations and splitters `grind` realizes for the matchers of a `#check` term leave with those matchers, as the
/// `#check`'s environment does, and a later `grind` in the file checks.
#[test]
fn realizations_leave_with_their_matchers() {
    check_project(&[("CompPoly", include_str!("fixtures/check_matchers_realized.lean"))]);
}

/// Lean code that adds a declaration the kernel refuses, goes back to the environment from before it and adds a
/// corrected declaration of the same name (as `to_dual` retries a translation with casts) gets the corrected one, in a
/// command and after another declaration.
#[test]
fn retried_declaration_replaces_the_refused_one() {
    check_project(&[("CompPoly", include_str!("fixtures/retried_add_decl.lean"))]);
}

/// Lean code's declarations in the environment right after import (`Environment.importEnv?`, a value of its own) are
/// that environment's: replaying the module's constants into it gives them back there, and the module's environment
/// stays as it was. An inductive type Lean code adds, drops with its environment and adds again is the type of the
/// name, recursors included.
#[test]
fn import_env_takes_declarations_of_its_own() {
    check_project(&[("CompPoly", include_str!("fixtures/import_env_replay.lean"))]);
}

/// Lean code's `importModules` is the environment of its imports alone: a constant of the importing module is neither
/// found nor listed there, its extensions have their initial states without `loadExts` and the imported ones with it,
/// and an import of the importing module itself is an error.
#[test]
fn import_modules_is_the_environment_of_its_imports() {
    check_project(&[("AeneasMeta", include_str!("fixtures/import_modules_env.lean"))]);
}

/// An attribute's handler that adds a declaration under `Elab.async := false` gets the kernel's refusal as an exception
/// at once, and the corrected declaration it adds next under the same name is the constant of the name, for importers
/// too.
#[test]
fn attribute_sees_the_kernel_refuse_its_declaration() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/retried_attribute_producer.lean")),
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/retried_attribute_consumer.lean")),
        ("CompPoly", include_str!("fixtures/retried_attribute_import.lean")),
    ]);
}

/// Lean code that catches the kernel's refusal of declarations it adds under `Elab.async := false` goes on in an
/// environment that keeps their names, and the module builds; a corrected declaration it adds under a refused name in
/// the environment from before is the constant its importers see.
#[test]
fn caught_kernel_refusal_leaves_the_module_building() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/caught_kernel_refusal.lean")),
        ("CompPoly", include_str!("fixtures/caught_kernel_refusal_use.lean")),
    ]);
}

/// Two modules that do not import each other, built one after the other in one process, each realize the congruence
/// theorem of a dependency's function, natively and from Lean code, with its argument kinds entry, as stock realizes
/// it in each.
#[test]
fn sibling_modules_realize_on_their_own() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/sibling_congr_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/sibling_congr_b.lean")),
        ("CompPoly", include_str!("fixtures/sibling_congr_root.lean")),
    ]);
}

/// The extra module uses an attribute's tactic scripts record, when Lean code applies the attribute and goes back from
/// the state they ran in, leave with that state.
#[test]
fn restored_attribute_scripts_leave_their_mod_uses() {
    check_project(&[("CompPoly", include_str!("fixtures/additive_ext_restored_mod_use.lean"))]);
}

/// The extra module uses a realization records (a matcher's splitter and equations, which `split` realizes) stay out
/// of the module, as `realizeConst` replays none of them.
#[test]
fn realized_match_equations_leave_no_mod_uses() {
    check_project(&[("CompPoly", include_str!("fixtures/realized_match_equations_mod_uses.lean"))]);
}

/// A file that sets `Elab.async` itself runs Lean code outside the native elaborator's frames (its linters' tasks).
#[test]
fn file_setting_elab_async_builds() {
    check_project(&[("CompPoly", include_str!("fixtures/elab_async_option.lean"))]);
}

/// Under `Elab.async` the messages of the steps Lean runs in tasks (a theorem's body, a definition's `addDecl`) follow
/// the command's own, attribute errors included; `#guard_msgs` checks the order.
#[test]
fn async_steps_report_after_their_command() {
    check_project(&[("CompPoly", include_str!("fixtures/elab_async_snapshots.lean"))]);
}

/// Parallel tactic suggestions can share pending task results through references across runtimes.
#[test]
fn parallel_tactic_suggestions_share_pending_tasks() {
    check_project(&[("CompPoly", include_str!("fixtures/parallel_tactic_pending_tasks.lean"))]);
}

#[test]
fn lazy_expression_constant_lasts_across_commands() {
    check_project(&[("CompPoly", include_str!("fixtures/lazy_expr_constant_lasts.lean"))]);
}

/// A command elaborated by Lean code contributes its tasks after the enclosing command's messages.
#[test]
fn nested_command_returns_async_messages_to_lean() {
    check_project(&[("CompPoly", include_str!("fixtures/nested_command_task_order.lean"))]);
}

/// A goal a task closes stays closed when Lean code runs a `MetaM` on a fresh metavariable context before or after
/// the task and then restores the task's state (`try?` with `exact?` indexing the module's constants).
#[test]
fn fresh_context_keeps_restorable_states() {
    check_project(&[("CompPoly", include_str!("fixtures/fresh_context_restore.lean"))]);
}

/// A newer metavariable context Lean code still holds comes back whole after it restored an older one: around a task,
/// inside one, after `observing?`, after `withoutModifyingElabMetaStateWithInfo`, and back and forth between saved states.
#[test]
fn held_contexts_stay_restorable() {
    check_project(&[("CompPoly", include_str!("fixtures/held_context_restore.lean"))]);
}

#[test]
fn a_tasks_metavariables_keep_their_identity_when_restored() {
    check_project(&[("CompPoly", include_str!("fixtures/task_mvar_restore.lean"))]);
}

/// A section variable's instance of a universe-polymorphic class is closed in the local context Lean code checks a
/// term in with `Kernel.check`.
#[test]
fn section_instances_check_with_kernel() {
    check_project(&[("CompPoly", include_str!("fixtures/section_instance_kernel_check.lean"))]);
}

#[test]
fn kernel_rejects_projection_indices_wider_than_u32() {
    check_project(&[("CompPoly", include_str!("fixtures/wide_projection_index.lean"))]);
}

/// A fresh `MetaM` names its metavariables from its own context's counters, as stock's does (`#eval`, `run_meta`).
#[test]
fn fresh_contexts_name_metavariables_from_their_counters() {
    check_project(&[("CompPoly", include_str!("fixtures/fresh_context_names.lean"))]);
}

#[test]
fn forwarded_declarations_have_fresh_metavariable_counters() {
    check_project(&[("CompPoly", include_str!("fixtures/forwarded_declaration_indices.lean"))]);
}

/// Restoring a saved state brings back its pending synthetic metavariables when the metavariable context is unchanged
/// (`#eval`'s retry of a term in an unknown monad with `CommandElabM`).
#[test]
fn restored_states_bring_back_their_pending_metavariables() {
    check_project(&[("CompPoly", include_str!("fixtures/restored_term_state.lean"))]);
}

#[test]
fn synthesis_scope_keeps_outer_pending_metavariables_out() {
    check_project(&[("CompPoly", include_str!("fixtures/synthesis_scope_pending.lean"))]);
}

/// A custom unassigned-metavariable error is Lean's `MessageData`, formatted with the metavariables assigned since.
#[test]
fn custom_mvar_errors_show_later_assignments() {
    check_project(&[("CompPoly", include_str!("fixtures/custom_mvar_error_context.lean"))]);
}

/// The info trees of a command Lean code elaborates are read in their contexts' metavariable contexts once the
/// declaration has ended.
#[test]
fn frozen_info_trees_keep_their_contexts_assignments() {
    check_project(&[("CompPoly", include_str!("fixtures/frozen_info_context.lean"))]);
}

/// A postponed term keeps its info hole for the tactics and variable uses recorded when it resumes.
#[test]
fn postponed_term_keeps_its_info_hole() {
    check_project(&[("CompPoly", include_str!("fixtures/postponed_term_info_hole.lean"))]);
}

/// AutoTry runs with the metavariable context kept by a native unsolved-goals message.
#[test]
fn auto_try_message_goal() {
    check_project(&[("CompPoly", include_str!("fixtures/auto_try_message_goal.lean"))]);
}

/// The proof of an async theorem records the body and its binders under `AsyncBodyInfo`.
#[test]
fn async_proof_info() {
    check_project(&[("CompPoly", include_str!("fixtures/async_proof_info.lean"))]);
}

/// `all_goals` that fails on a goal restores the metavariable context it started from for the next goal's Lean code,
/// also after a nested `by` assigned a metavariable of it.
#[test]
fn all_goals_restores_for_the_next_goal() {
    check_project(&[("CompPoly", include_str!("fixtures/all_goals_restore.lean"))]);
}

/// Aesop restores the goal states of its search tree: each comes back with its own branch's assignments only.
#[test]
fn aesop_branches_keep_their_assignments() {
    check_project(&[("CompPoly", include_str!("fixtures/aesop_branch_restore.lean"))]);
}

/// Native simp records belong to the Aesop branch that ran it.
#[test]
fn aesop_branches_keep_only_their_records() {
    assert_eq!(extra_mod_use_modules(include_str!("fixtures/aesop_branch_records.lean")),
        ["Aesop.Frontend.Tactic", "Aesop.Main", "Init.Notation"]);
}

#[test]
fn reset_extra_mod_uses_allows_recording_again() {
    assert_eq!(extra_mod_use_modules(include_str!("fixtures/reset_extra_mod_uses.lean")), ["Init.Data.List.Basic"]);
}

/// A forwarded declaration gives the module an epoch of its own before `include_str` evaluates a path in a
/// temporary environment.
#[test]
fn evaluated_file_paths_discard_their_records() {
    let modules = extra_mod_use_modules(include_str!("fixtures/extra_mod_uses_include_str.lean"));
    assert!(!modules.iter().any(|module| module == "Init.System.FilePath"), "{modules:?}");
}

fn extra_mod_use_modules(source: &str) -> Vec<String> {
    let project = check_project(&[("CompPoly", source)]);
    let metadata = std::fs::read_to_string(project.0.join("out/CompPoly.jsonl")).unwrap();
    let mut modules: Vec<String> = metadata.lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter_map(|record| record["extraModUse"].as_array().map(|name| {
            name.iter().map(|part| part.as_str().unwrap()).collect::<Vec<_>>().join(".")
        })).collect();
    modules.sort_unstable();
    modules
}

/// Lean code keeps the states of sibling applications made from one restored state: each keeps its own assignments.
#[test]
fn sibling_branch_states_keep_their_assignments() {
    check_project(&[("CompPoly", include_str!("fixtures/sibling_branch_states.lean"))]);
}

/// A structure default filled by `aesop` over an instance's locals, also in declarations Lean's `elabDeclaration`
/// elaborates: the declaration's own local reaches Lean code with its full name, so instantiating the metavariables
/// of a goal keeps the goal's local context.
#[test]
fn aux_decls_reach_lean_code_with_their_full_names() {
    check_project(&[("CompPoly", include_str!("fixtures/aesop_struct_default.lean"))]);
}

/// A simproc that one native `simp` run calls several times sees the metavariables its earlier calls made, as in
/// stock's one `MetaM`, also when one discharges through the run's methods and the run calls simprocs inside it.
#[test]
fn simproc_callbacks_continue_the_run_metavariable_context() {
    check_project(&[("AeneasMeta", include_str!("fixtures/simproc_callback_frames.lean"))]);
}

/// Proofs and definitions that run within about 15% of the heartbeats stock spends on them, the first of the module
/// to read the simp, grind and instance extensions among them.
#[test]
fn heartbeats_stay_within_stock_limits() {
    check_project(&[("CompPoly", include_str!("fixtures/near_heartbeat_limit.lean"))]);
}

/// Attribute expansion and generated equations accept Lean's unbounded recursion-depth option.
#[test]
fn unbounded_recursion_depth_in_attributes() {
    check_project(&[("CompPoly", include_str!("fixtures/unbounded_rec_depth_attributes.lean"))]);
}

/// `simp +arith` normalizes natural coefficients larger than a machine word.
#[test]
fn simp_arith_unbounded_nat_coefficients() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_arith_unbounded_nat_coefficients.lean"))]);
}

/// A simp theorem with declaration origin uses the proof stored in its theorem entry.
#[test]
fn simp_decl_origin_stored_proof() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_decl_origin_stored_proof.lean"))]);
}

/// Two modules whose environments do not have each other realize the same equation of an imported definition, each
/// its own copy (Lean merges them on import), and a module importing both sees one.
#[test]
fn sibling_modules_realize_their_own_equation() {
    check_project(&[
        ("CompPoly.Fields.Goldilocks.Fast", include_str!("fixtures/sibling_realization_base.lean")),
        ("CompPoly.Fields.Goldilocks", include_str!("fixtures/sibling_realization_a.lean")),
        ("CompPoly.Fields.Goldilocks.Bytes", include_str!("fixtures/sibling_realization_b.lean")),
        ("CompPoly", include_str!("fixtures/sibling_realization_importer.lean")),
    ]);
}

/// Lean code that adds an extension entry and then runs native work adding another to the same extension, in one
/// frame, leaves both in the module, each once: an instance, a class and a matcher.
#[test]
fn frame_keeps_lean_and_native_records() {
    check_project(&[("CompPoly", include_str!("fixtures/frame_mixed_records.lean"))]);
}

/// A message keeps the environment it was logged in: `#check`'s rendering sees the matcher its elaboration made.
#[test]
fn check_message_sees_its_matcher() {
    check_project(&[("CompPoly", include_str!("fixtures/check_match_message.lean"))]);
}

/// `#eval`'s Lean `elabTermForEval` reports the metavariables the native term elaborator left, with their argument
/// names, through the term state's error registry.
#[test]
fn eval_reports_unassigned_mvars() {
    check_project(&[("CompPoly", include_str!("fixtures/eval_mvar_errors.lean"))]);
}

/// Records Lean code drops with an environment leave the module's log before later ones: those stay in the states.
#[test]
fn grind_attribute_after_dropped_records() {
    check_project(&[("CompPoly", include_str!("fixtures/grind_attr_after_dropped_records.lean"))]);
}

/// Records Lean code drops with an environment leave the module's log after a state took them up: the state takes up
/// the records logged after the latest it holds, wherever they are in the log.
#[test]
fn simp_lemma_after_dropped_records() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_lemma_after_dropped_records.lean"))]);
}

/// A realization first made in an environment Lean code leaves, and then found memoized by a kept theorem's `simp`,
/// is the module's: an importer finds it among the module's constants.
#[test]
fn replayed_realization_is_exported() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/held_realization_producer.lean")),
        ("CompPoly", include_str!("fixtures/held_realization_importer.lean")),
    ]);
}

/// The matcher a Lean deriving handler registers (`deriving Ord`'s `mkCasesOnSameCtor`) is the module's, for its
/// importers, as the one a native handler makes is.
#[test]
fn derived_matchers_reach_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/deriving_ord_producer.lean")),
        ("CompPoly", include_str!("fixtures/deriving_ord_importer.lean")),
    ]);
}

/// A frame's Lean and native records reach importers in the order they were made.
#[test]
fn frame_order_reaches_importers() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/frame_order_producer.lean")),
        ("CompPoly", include_str!("fixtures/frame_order_importer.lean")),
    ]);
}

/// Lean code goes on after native work that dropped an alternative in which Lean code added a declaration.
#[test]
fn lean_code_goes_on_after_native_backtracking_drops_its_declarations() {
    check_project(&[("CompPoly", include_str!("fixtures/epoch_restored_branch.lean"))]);
}

/// A double-quoted name in an exported declaration resolves outside the exporting scope, as stock's does: it may name
/// a constant the module only meta-imports.
#[test]
fn quoted_names_resolve_outside_the_exporting_scope() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/quoted_name_meta_import_producer.lean")),
        ("CompPoly", include_str!("fixtures/quoted_name_meta_import.lean")),
    ]);
}

/// A pattern variable a match leaves inaccessible, in a later field's type inside a `let`, is erased of its annotation
/// as Lean's `eraseInaccessibleAnnotations` erases every subterm's: Qq unquotes its occurrences as one term.
#[test]
fn inaccessible_annotations_are_erased_inside_lets() {
    check_project(&[("CompPoly", include_str!("fixtures/inaccessible_in_let.lean"))]);
}

/// `@(t)` elaborates `t`, a macro's expansion included, without implicit lambdas.
#[test]
fn explicit_terms_expand_macros_without_implicit_lambdas() {
    check_project(&[("CompPoly", include_str!("fixtures/explicit_macro_expansion.lean"))]);
}

/// The tactic `suffices` puts the new goals of its `from` term before the supposed statement's, as `refine_lift` does.
#[test]
fn suffices_puts_its_terms_goals_first() {
    check_project(&[("CompPoly", include_str!("fixtures/suffices_goal_order.lean"))]);
}

/// The tactics `if` and `by_cases` elaborate their conditions with `Classical` open.
#[test]
fn if_and_by_cases_open_classical() {
    check_project(&[("CompPoly", include_str!("fixtures/classical_if_condition.lean"))]);
}

/// Simprocs run in the caller's `zetaDelta`: Mathlib's `field` simproc sees through a let variable.
#[test]
fn simprocs_run_in_the_callers_zeta_delta() {
    check_project(&[("CompPoly", include_str!("fixtures/simproc_caller_zeta_delta.lean"))]);
}

/// `show T from e` coerces its body to the expected type, inside its `have`.
#[test]
fn show_coerces_its_body() {
    check_project(&[("CompPoly", include_str!("fixtures/show_coerced_body.lean"))]);
}

/// Expected type propagation instantiates the function type before the next explicit argument: a function argument
/// keeps the beta redex of an earlier argument substituted into its expected type's unfolding.
#[test]
fn fun_argument_keeps_beta_redex() {
    check_project(&[("CompPoly", include_str!("fixtures/fun_arg_beta_redex.lean"))]);
}

/// `h ▸ e` takes the equation type's level from its constant's type instantiated with the universe metavariables
/// the application wrote, which instantiate afterwards without simplification.
#[test]
fn subst_level_keeps_its_instantiation() {
    check_project(&[("CompPoly", include_str!("fixtures/subst_level_unsimplified.lean"))]);
}

/// A macro of a module with no recorded use records one, which drops the instance cache: the body synthesizes an
/// instance the header did again.
#[test]
fn extra_mod_use_drops_instance_cache() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_use_cache.lean"))]);
}

/// A failing structure command's handlers take up the records logged since it began, not its predecessors': the
/// module fails with the command's own error.
#[test]
fn structure_handlers_take_their_command_records() {
    // The module fails, so it is no reference of its own: it is compared with the pinned project's module of its name,
    // one whose imports are in the project's dependency set.
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("fixtures/structure_handler_records.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["status"], "failed", "{row}\n{stderr}");
    let reason = row["reason"].as_str().unwrap();
    assert!(reason.starts_with("Type mismatch") && !reason.contains("meta layer"), "{reason}");
}

/// A command that gives a simp set two simprocs runs Lean's handler twice; the second run's records leave out the
/// first one's simproc, logged in the same command, whose entry carries the simproc as the extension's state adds it.
#[test]
fn two_simprocs_in_one_command() {
    check_project(&[("CompPoly", include_str!("fixtures/two_simprocs_one_command.lean"))]);
}

/// One command adding several simprocs to a simproc set Lean code registered in an import: each addition's frame takes
/// up the records the earlier ones logged, which hold the simprocs themselves (`SimprocEntry`), not their olean entries.
#[test]
fn simproc_set_additions_take_up_logged_simprocs() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/simproc_set_producer.lean")),
        ("CompPoly", include_str!("fixtures/simproc_set_importer.lean")),
    ]);
}

/// Lean code in an `example` that matches with a fallback (`let some x := e | alt`) compiles, sparse `casesOn`
/// auxiliary of the `example`'s private name included.
#[test]
fn example_lean_code_with_a_sparse_match_compiles() {
    check_project(&[("CompPoly", include_str!("fixtures/example_sparse_cases.lean"))]);
}

/// An `example`'s Lean attributes see `_example`: `to_additive` translates it.
#[test]
fn example_lean_attribute_sees_the_example() {
    check_project(&[("CompPoly", include_str!("fixtures/example_lean_attribute.lean"))]);
}

#[test]
fn declarations_compile_in_their_own_module() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("fixtures/compiler_importer.lean")),
    ]);
    let producer = ir_names(&project, "CompPoly.Bivariate.Bytes");
    let importer = ir_names(&project, "CompPoly");
    for name in ["compilerFixtureProducer", "compilerFixtureDirect", "compilerFixtureUnused"] {
        assert!(producer.iter().any(|n| n == name), "{name}: {producer:?}");
    }
    for name in ["compilerFixtureImporter", "compilerFixtureLocal", "compilerFixtureEvaluated", "compilerFixtureUnusedLean"] {
        assert!(importer.iter().any(|n| n == name), "{name}: {importer:?}");
    }
    assert!(!importer.iter().any(|name| name.starts_with("compilerFixtureProducer") || name.starts_with("compilerFixtureDirect")), "{importer:?}");
}

/// A sequential build's trace: the startup unit, then each module's stages, elaboration waiting for its imports'
/// writes, on the main thread and the kernel worker.
#[test]
fn sequential_trace_orders_modules_by_imports() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("fixtures/compiler_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "1".into())]);
    assert_eq!(statuses(&out, &stderr), ["CompPoly.Bivariate.Bytes", "CompPoly"]);
    let units = trace(&out);
    assert_eq!(units[0]["unit"], "startup");
    assert!(units[0].get("perModule").is_none());
    assert!(units[0]["instructions"].as_u64().unwrap() > 0);
    let unit = |name: &str| units.iter().find(|u| u["unit"] == name).unwrap_or_else(|| panic!("{name}: {units:?}"));
    assert_eq!(unit("CompPoly.Bivariate.Bytes/elaborate")["after"], serde_json::json!(["startup"]));
    assert_eq!(unit("CompPoly/elaborate")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/write"]));
    assert_eq!(unit("CompPoly/check")["after"], serde_json::json!(["CompPoly.Bivariate.Bytes/write"]));
    assert_eq!(unit("CompPoly/write")["after"], serde_json::json!(["CompPoly/elaborate", "CompPoly/check", "CompPoly/compile"]));
    for module in ["CompPoly.Bivariate.Bytes", "CompPoly"] {
        assert_eq!(unit(&format!("{module}/elaborate"))["resource"], "main");
        assert_eq!(unit(&format!("{module}/check"))["resource"], "kernel");
        assert!(unit(&format!("{module}/elaborate"))["instructions"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["instructions"].as_u64().unwrap() > 0);
        // Each unit also weighs its user and kernel cycles, the speed number's weight.
        assert!(unit(&format!("{module}/elaborate"))["cycles"].as_u64().unwrap() > 0);
        assert!(unit(&format!("{module}/check"))["cycles"].as_u64().unwrap() > 0);
    }
    assert_eq!(units.len(), 9, "{units:?}");
}

/// Two sibling modules declare the same constant, as Lean lets modules outside each other's import closures do (and
/// as realized constructions often are). A worker that built one restores the other from a checkpoint: the restored
/// module keeps its own copy, which its kernel view sees, rather than taking up its sibling's, which it does not import.
#[test]
fn restored_module_keeps_its_own_copy_of_a_sibling_constant() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/checkpoint_duplicate_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/checkpoint_duplicate_b.lean")),
        ("CompPoly", include_str!("fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    // Lane 1 builds LawfulBEq alone; lane 0 then builds Bias and the root, restoring LawfulBEq.
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Data.Classes.LawfulBEq", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Data.Classes.LawfulBEq"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    assert!(!stderr.contains("checkpoint restore"), "{stderr}");
    assert_eq!(statuses(&second, &stderr), ["CompPoly.Data.Bytes.Bias", "CompPoly"], "LawfulBEq is restored, not elaborated");
    let units = trace(&second);
    assert_eq!(units[0]["perModule"], true);
    let restores: Vec<_> = units.iter().filter(|u| u["stage"] == "restore").collect();
    assert_eq!(restores.len(), 1, "{units:?}");
    assert_eq!(restores[0]["module"], "CompPoly.Data.Classes.LawfulBEq");
    assert!(restores[0]["instructions"].as_u64().unwrap() > 0);
    assert!(units.iter().filter(|u| u["stage"] != "restore").all(|u| u["resource"].is_null()), "{units:?}");
}

/// A realization is one unit of constants and records: a command that leaves its environment holds a congruence
/// theorem with its argument kinds and an unfolding lemma with its `eq_def`, and later requests replay them.
/// A later declaration replays the realization an earlier declaration's asynchronous proof made of an imported
/// function's induction principle.
#[test]
fn imported_functional_induction_is_replayed() {
    check_project(&[("CompPoly", include_str!("fixtures/fun_induction_replay.lean"))]);
}

#[test]
fn realizations_replay_their_constants_and_records() {
    check_project(&[("CompPoly", include_str!("fixtures/realization_replay.lean"))]);
}

/// An equation getter can return a previously declared theorem. Using it on a proof branch
/// leaves the theorem visible from other branches.
#[test]
fn registered_equation_remains_visible_after_async_proof() {
    check_project(&[("CompPoly", include_str!("fixtures/registered_equation_visibility.lean"))]);
}

/// Natively realized equation lemmas are visible to Lean code's `contains` and `find?` where Lean's `realizeConst`
/// makes them visible: not after the command that realized them left its environment, and once Lean code asks.
#[test]
fn realizations_visible_where_lean_realizes_them() {
    check_project(&[("CompPoly", include_str!("fixtures/realization_visibility.lean"))]);
}

/// Unrelated modules each realize `repeatedRealizationCast.congr_simp`. A module whose closure loads the first one's
/// copy without seeing it realizes the theorem itself and so adopts that copy. A module that sees the adopter finds the
/// adopted copy, not one an unrelated module built just before it, and realizes nothing: its export is the one a build
/// of its own closure makes.
#[test]
fn repeated_realization_resolves_to_the_seen_theorem() {
    let importer = "CompPoly.Bivariate.Kronecker";
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/repeated_realization_base.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("fixtures/repeated_realization_producer1.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("fixtures/repeated_realization_hider.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("fixtures/repeated_realization_adopter.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.ApproximantBasis", include_str!("fixtures/repeated_realization_producer3.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation.Hybrid", include_str!("fixtures/repeated_realization_producer2.lean")),
        (importer, include_str!("fixtures/repeated_realization_importer.lean")),
        ("CompPoly", include_str!("fixtures/repeated_realization_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    for row in rows(&out) {
        assert_eq!((&row["status"], &row["compatible"]), (&serde_json::json!("built"), &serde_json::json!(true)), "{row}\n{stderr}");
    }
    let messages = std::fs::read_to_string(out.join(format!("{importer}.messages"))).unwrap();
    assert!(messages.contains("repeatedRealizationImporter") && !messages.contains("congr_simp"), "{messages}");
}

#[test]
fn functional_induction_of_imported_recursion() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("fixtures/fun_induction_importer.lean")),
    ]);
}

/// A module restored from another lane's checkpoint keeps its recursive functions' equation information: an importer
/// derives their functional induction principles as in a build that elaborated them.
#[test]
fn restored_module_keeps_functional_induction() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/fun_induction_producer.lean")),
        ("CompPoly", include_str!("fixtures/fun_induction_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    let stderr = run_build(&project, &first, "CompPoly.Bivariate.Bytes", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    assert_eq!(statuses(&first, &stderr), ["CompPoly.Bivariate.Bytes"]);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    assert_eq!(statuses(&second, &stderr), ["CompPoly"], "Bytes is restored, not elaborated");
}

/// The stand-in tests stand stock's `CompPoly.Data.Classes.LawfulBEq` in: it imports only `Mathlib.Init`, which the
/// fixture's kernel base has.
/// A module that fails is stood in for by stock's version, whose artifact (origin stand-in) another lane restores
/// instead of installing stock's export again; its importer builds on it, measured on stand-ins.
#[test]
fn stand_in_restores_from_its_artifact() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/stand_in_failing.lean")),
        ("CompPoly", include_str!("fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let checkpoints = project.0.join("checkpoints");
    std::fs::create_dir(&checkpoints).unwrap();
    let first = project.0.join("out1");
    run_build(&project, &first, "CompPoly.Data.Classes.LawfulBEq", &[("LEAP_BUILD_STRIPE", "1/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())]);
    let first_rows = rows(&first);
    assert_eq!(first_rows.len(), 1, "{first_rows:?}");
    assert_eq!(first_rows[0]["standIn"], true, "{first_rows:?}");
    let hash = leap_elab::artifact::of_hex(first_rows[0]["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&checkpoints.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let second = project.0.join("out0");
    let stderr = run_build(&project, &second, "CompPoly", &[("LEAP_BUILD_STRIPE", "0/2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints)]);
    let rows = rows(&second);
    assert_eq!(rows.len(), 1, "the stand-in is restored, not installed again: {rows:?}\n{stderr}");
    assert_eq!(rows[0]["module"], "CompPoly");
    assert_eq!(rows[0]["status"], "built", "{rows:?}\n{stderr}");
    assert_eq!(rows[0]["onStandIns"], true);
    let restores: Vec<_> = trace(&second).into_iter().filter(|u| u["stage"] == "restore").collect();
    assert_eq!(restores.len(), 1, "{restores:?}");
    assert_eq!(restores[0]["module"], "CompPoly.Data.Classes.LawfulBEq");
}

/// A module that builds but differs from stock's is stood in for by stock's version: the row keeps that its own build
/// was incompatible, and its importer builds on imports equivalent to stock's.
#[test]
fn incompatible_module_is_stood_in() {
    let project = fixture_on_stock(&[
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/stand_in_incompatible.lean")),
        ("CompPoly", include_str!("fixtures/stand_in_importer.lean")),
    ], &["CompPoly.Data.Classes.LawfulBEq"]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}"));
    let bias = row("CompPoly.Data.Classes.LawfulBEq");
    assert_eq!((&bias["status"], &bias["compatible"], &bias["standIn"]), (&"built".into(), &false.into(), &true.into()), "{bias}");
    let hash = leap_elab::artifact::of_hex(bias["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    assert_eq!(artifact.header.origin, leap_elab::artifact::Origin::StandIn);
    let root = row("CompPoly");
    assert_eq!((&root["status"], &root["onStandIns"]), (&"built".into(), &true.into()), "{root}");
    let imports = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &leap_elab::artifact::of_hex(root["artifact"].as_str().unwrap()).unwrap()).unwrap();
    assert_eq!(imports.manifest().unwrap().iter().find(|i| i.module == "CompPoly.Data.Classes.LawfulBEq").map(|i| (i.hash, i.stand_in)), Some((hash, true)));
}

/// A project module that imports only Lean sees Lean's notations alone, as stock does, though modules of its project
/// import Mathlib.
#[test]
fn module_sees_only_its_imports_notations() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/lean_only_notation.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/lean_only_notation.messages"));
}

/// A message is formatted in the environment it was logged in, the scoped notation of an `open … in` in force, though
/// it is reported after the scope ends; a message of a branch a backtracking point drops is not reported.
#[test]
fn messages_format_in_their_logged_scope() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/scoped_notation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/scoped_notation_messages.messages"));
}

/// An exception a Lean term elaborator throws keeps its message data and reference in the native elaborator: logged at
/// the command for a reference with no position, at its reference otherwise, its terms printed by Lean's formatter. The
/// fixture's `#guard_msgs` hold stock's messages and positions.
#[test]
fn thrown_term_errors_keep_message_and_reference() {
    check_project(&[("CompPoly", include_str!("fixtures/thrown_term_errors.lean"))]);
}

/// A fixture is a `module` file as its header says, though the module it stands in for is one.
#[test]
fn fixture_header_decides_module_file() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/print_header.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/print_header.messages"));
}

/// `#check` of a realized equation lemma prints the lemma its environment saw, though the command goes back from that
/// environment before the message is reported, with the scoped notation of the `open … in` it was logged under.
#[test]
fn messages_print_realized_constants_of_their_environment() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/realized_equation_messages.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/realized_equation_messages.messages"));
}

/// A parser function defined by a `partial def` that refers to itself through the parser it is the function of
/// reads as a cyclic parser, which quotations of it parse with.
#[test]
fn self_referential_parser_fn_reads() {
    check_project(&[("AeneasMeta", include_str!("fixtures/recursive_parser_fn.lean"))]);
}

/// An import's initializer supplies the aliases used by native syntax elaboration and parsing.
#[test]
fn parser_aliases_registered_by_import_initializers() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/parser_alias_producer.lean")),
        ("CompPoly", include_str!("fixtures/parser_alias_importer.lean")),
    ]);
}

/// The formatter and parenthesizer the parser attribute hooks generate for a parser compile with the `where` helper
/// they call.
#[test]
fn parser_hooks_where_helper_compiles() {
    check_project(&[("AeneasMeta", include_str!("fixtures/parser_hooks_where_helper.lean"))]);
}

/// A syntax command applies user attributes before its generated parser attribute registers the new category kind.
#[test]
fn syntax_user_attributes_precede_parser_registration() {
    check_project(&[("AeneasMeta", include_str!("fixtures/syntax_user_attribute_order.lean"))]);
}

/// A fixture imports any module of its pinned project's environment, aggregators such as `Lean` included.
#[test]
fn fixture_imports_lean() {
    let project = check_project(&[("AeneasMeta", include_str!("fixtures/lean_import.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/lean_import.messages"));
}

/// A fixture importing a module its pinned environment does not have is refused before it builds.
#[test]
#[should_panic(expected = "fixture CompPoly imports Lean, which the pinned comppoly environment does not have")]
fn fixture_import_outside_its_environment_is_refused() {
    fixture(&[("CompPoly", include_str!("fixtures/lean_import.lean"))]);
}

fn rows(out: &std::path::Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

/// Lanes build the modules between them: one status row and one set of trace units per module, and a startup unit
/// charged per module. The importer's two imports wait for each other (`LEAP_TEST_LANE_BARRIER`), so each lane builds
/// one, and the zygote restores both before it forks the importer's process.
#[test]
fn lanes_build_each_module_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier.clone())]);
    // The lanes are forked from the process that loaded the dependencies once. Each lane's log reaches the build's
    // whole: no line of one lane runs into another's.
    let loaded: Vec<&str> = stderr.lines().filter(|l| l.contains("dependencies loaded:")).collect();
    assert_eq!(loaded.len(), 1, "{stderr}");
    // A process per module.
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 3, "{stderr}");
    for line in built_lines {
        let rest = line.strip_prefix("file build: ").unwrap_or_else(|| panic!("an interleaved line: {line}"));
        assert!(rest.strip_suffix(" G instructions").is_some_and(|g| g.parse::<f64>().is_ok()), "{line}");
    }
    let mut built = statuses(&out, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let units = trace(&out);
    // The shared load once, then a lane process's own setup, charged to every module.
    assert_eq!(units[0]["unit"], "startup");
    assert_eq!(units[0].get("perModule"), None);
    assert_eq!(units[1]["unit"], "lane-startup");
    assert_eq!(units[1]["perModule"], true);
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly"] {
        for stage in ["elaborate", "check", "compile", "write"] {
            let name = format!("{module}/{stage}");
            assert_eq!(units.iter().filter(|u| u["unit"] == name.as_str()).count(), 1, "{name}: {units:?}");
        }
    }
    // The importer waits for the zygote's restores of its imports.
    let importer = units.iter().find(|u| u["unit"] == "CompPoly/elaborate").expect("the importer's unit");
    let mut after: Vec<&str> = importer["after"].as_array().unwrap().iter().map(|a| a.as_str().unwrap()).collect();
    after.sort();
    assert_eq!(after, ["CompPoly.Data.Bytes.Bias/restore", "CompPoly.Data.Classes.LawfulBEq/restore"], "{units:?}");
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"] {
        let restore = units.iter().find(|u| u["unit"] == format!("{module}/restore").as_str()).unwrap_or_else(|| panic!("{module}: {units:?}"));
        assert_eq!(restore["resource"], "zygote");
    }
    // The merged trace weighs by cycles as well: every unit keeps its process's.
    assert!(units.iter().all(|u| u["cycles"].as_u64().is_some()), "{units:?}");
    assert!(out.join("CompPoly.bin").is_file());
    // Lanes import each other's modules from their artifacts. A sequential build elaborates every module in one
    // process, and each module's artifact is byte-identical either way.
    let sequential = project.0.join("sequential");
    let stderr = run_build(&project, &sequential, "CompPoly", &[]);
    assert_eq!(statuses(&sequential, &stderr).len(), 3);
    let hashes = artifacts(&out);
    assert_eq!(artifacts(&sequential), hashes);
    for (module, hash) in hashes {
        let path = PathBuf::from("artifacts").join(format!("{hash}.leap"));
        assert_eq!(std::fs::read(sequential.join(&path)).unwrap(), std::fs::read(out.join(path)).unwrap(), "{module}");
    }
}

/// Lanes resuming from a checkpoint store build again, once each, a module whose checkpoint is not this build's (its
/// artifact is another build's) and its importer, whose manifest names that artifact, and restore the rest.
#[test]
fn lanes_rebuild_a_stale_checkpoint_once() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let checkpoints = project.0.join("checkpoints");
    let vars = [("LEAP_BUILD_LANES", "2".into()), ("LEAP_BUILD_CHECKPOINTS", checkpoints.clone())];
    let first = project.0.join("first");
    run_build(&project, &first, "CompPoly", &vars);
    // The checkpoint of `Bias` names `LawfulBEq`'s artifact, as a store of a build of other inputs would have it.
    let rows: Vec<(std::path::PathBuf, serde_json::Value)> = std::fs::read_dir(&checkpoints).unwrap().flatten()
        .filter(|e| e.file_name().to_string_lossy().chars().all(|c| c.is_ascii_digit()))
        .map(|e| { let path = e.path().join("status.json"); let row = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap(); (path, row) })
        .collect();
    let row = |m: &str| rows.iter().find(|(_, r)| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}")).clone();
    let (bias_path, mut bias) = row("CompPoly.Data.Bytes.Bias");
    let own = bias["artifact"].clone();
    bias["artifact"] = row("CompPoly.Data.Classes.LawfulBEq").1["artifact"].clone();
    std::fs::write(&bias_path, format!("{bias}\n")).unwrap();
    let second = project.0.join("second");
    let stderr = run_build(&project, &second, "CompPoly", &vars);
    let built_lines: Vec<&str> = stderr.lines().filter(|l| l.contains("file build: ")).collect();
    assert_eq!(built_lines.len(), 2, "{stderr}");
    assert_eq!(stderr.lines().filter(|l| l.contains("withdrew 2 checkpoints")).count(), 1, "{stderr}");
    let mut built = statuses(&second, &stderr);
    built.sort();
    assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    let republished: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&bias_path).unwrap()).unwrap();
    assert_eq!(republished["artifact"], own, "{stderr}");
}

/// A lane that crashes in a module, after building another, replays without it: the module fails, and the build's
/// trace still has a unit for everything a unit waits on, the crashed lane's earlier module, the crashed module and the
/// importer it blocks included.
#[test]
fn lane_trace_keeps_its_units_across_a_crash() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/lanes_split_b.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("fixtures/lanes_crash_once.lean")),
        ("CompPoly", include_str!("fixtures/lanes_crash_importer.lean")),
    ]);
    let out = project.0.join("out");
    let (barrier, crash) = (project.0.join("barrier"), project.0.join("crash"));
    std::fs::create_dir(&barrier).unwrap();
    std::fs::create_dir(&crash).unwrap();
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_CRASH_ONCE", crash.clone())]);
    assert!(crash.join("crashed").is_file(), "{stderr}");
    let rows = rows(&out);
    let crashed = rows.iter().find(|r| r["module"] == "CompPoly.Data.Option.Lemmas").expect("the crashed module's row");
    assert_eq!((&crashed["status"], &crashed["stage"]), (&serde_json::json!("failed"), &serde_json::json!("crash")), "{crashed}\n{stderr}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
    for module in ["CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq", "CompPoly.Data.Option.Lemmas", "CompPoly"] {
        assert_eq!(units.iter().filter(|u| u["unit"] == format!("{module}/write").as_str()).count(), 1, "{module}: {units:?}");
    }
}

/// A lane that ends for good never stalls the build: lane 0 exits in the module it builds. Its supervisor publishes that
/// module as failed, releases its claims and marks it gone; the other lane builds the rest (the importer, blocked by the
/// failed module) and the build ends, failing.
#[test]
fn a_lane_that_ends_for_good_leaves_its_modules_to_the_others() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/lanes_split_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/lanes_split_b.lean")),
        ("CompPoly", include_str!("fixtures/checkpoint_duplicate_importer.lean")),
    ]);
    let out = project.0.join("out");
    let barrier = project.0.join("barrier");
    std::fs::create_dir(&barrier).unwrap();
    let result = build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_TEST_LANE_BARRIER", barrier),
        ("LEAP_TEST_LANE_EXIT", "1".into())]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(3), "{stderr}");
    assert!(stderr.contains("lane 0 ended for good with exit code 3"), "{stderr}");
    let rows = rows(&out);
    let row = |m: &str| rows.iter().find(|r| r["module"] == m).unwrap_or_else(|| panic!("{m}: {rows:?}\n{stderr}")).clone();
    let (a, b) = (row("CompPoly.Data.Bytes.Bias"), row("CompPoly.Data.Classes.LawfulBEq"));
    let [failed, built]: [&serde_json::Value; 2] = if a["status"] == "failed" { [&a, &b] } else { [&b, &a] };
    assert_eq!((&failed["status"], &failed["stage"]), (&"failed".into(), &"lane".into()), "{rows:?}");
    assert_eq!(built["status"], "built", "{rows:?}");
    assert_eq!(row("CompPoly")["status"], "blocked", "{rows:?}");
    let units = trace(&out);
    let names: std::collections::HashSet<&str> = units.iter().map(|u| u["unit"].as_str().unwrap()).collect();
    for u in &units {
        for after in u["after"].as_array().into_iter().flatten() {
            assert!(names.contains(after.as_str().unwrap()), "{} waits on {after}, which the trace lacks: {units:?}", u["unit"]);
        }
    }
}

/// A module's initializers run from its IR when its importer imports only its IR: here the ref of a `meta section`
/// reached through a private import of a `meta import`ed module (Aesop's of Batteries' unreachable-tactic linter), which a
/// `meta initialize` of another import writes. Each lane imports the others' modules from their artifacts, so the
/// importer's lane runs the ref's initializer only as the importer's own imports reach it.
#[test]
fn initializers_of_imports_with_ir_alone_run_in_every_lane() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/meta_init_ref.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("fixtures/meta_init_private_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("fixtures/meta_init_meta_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("fixtures/meta_init_writer.lean")),
        ("CompPoly", include_str!("fixtures/meta_init_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "5".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 5, "{stderr}");
}

/// Each built module's artifact hash, from the status rows of the build in `out`.
fn artifacts(out: &std::path::Path) -> std::collections::BTreeMap<String, String> {
    std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .filter(|row| row["status"] == "built")
        .map(|row| (row["module"].as_str().unwrap().to_owned(), row["artifact"].as_str().unwrap().to_owned()))
        .collect()
}

fn trace(out: &std::path::Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(out.join("trace.jsonl")).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

/// `f` of each IR declaration of `module` in the build of `project`.
fn ir_decls<T>(project: &Project, module: &str, f: impl Fn(lean_rt::obj::O) -> T) -> Vec<T> {
    use lean_rt::obj::{array_get, array_size, ctor_get};

    let out = project.0.join("out");
    let row = std::fs::read_to_string(out.join("status.jsonl")).unwrap().lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap()).find(|row| row["module"] == module).unwrap();
    let hash = leap_elab::artifact::of_hex(row["artifact"].as_str().unwrap()).unwrap();
    let artifact = leap_elab::artifact::Artifact::open(&out.join("artifacts"), &hash).unwrap();
    let (offset, len, digest) = artifact.place(leap_elab::artifact::Section::Entries).unwrap();
    let region = lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &digest).unwrap();
    let ir = unsafe { ctor_get(region.root, 3) };
    lean_rt::images::Images::index_entries(ir).get("Lean.IR.declMapExt")
        .map_or_else(Vec::new, |&decls| unsafe { (0..array_size(decls)).map(|k| f(array_get(decls, k))).collect() })
}

fn ir_names(project: &Project, module: &str) -> Vec<String> {
    ir_decls(project, module, |d| lean_rt::name::name_string(unsafe { lean_rt::obj::ctor_get(d, 0) }))
}

/// Lean object `o` written out whole: constructors with their tags, scalar fields and fields, arrays, strings and
/// scalar arrays.
fn object_text(o: lean_rt::obj::O) -> String {
    use lean_rt::obj::*;
    if is_scalar(o) { return format!("#{}", unbx(o)); }
    unsafe {
        match tag(o) {
            t if t <= MAX_CTOR_TAG => {
                let n = ctor_num_objs(o);
                let scalars = std::slice::from_raw_parts(ctor_scalar(o, n, 0) as *const u8, (*o).cs_sz as usize - 8 - 8 * n);
                let fields: Vec<String> = (0..n).map(|i| object_text(ctor_get(o, i))).collect();
                format!("{t}{scalars:?}({})", fields.join(" "))
            }
            ARRAY => format!("[{}]", (0..array_size(o)).map(|i| object_text(array_get(o, i))).collect::<Vec<_>>().join(" ")),
            STRING => format!("{:?}", str_ref(o)),
            SCALAR_ARRAY => format!("{:?}", std::slice::from_raw_parts(sarray_data(o) as *const u8, array_size(o) * (*o).other as usize)),
            t => panic!("an object with tag {t} in IR"),
        }
    }
}

/// Stage the pinned dependency data in `project` (export, metadata, parser export). A fixture module that is its own
/// stock version is a `module` file and imports as its header says, in the export's visibility and import graph and
/// the parser export alike, as stock's export of its source would.
fn stage_inputs(project: &Project, files: &[(&str, &str)], on_stock: &[&str]) {
    let env = scratch().join(format!("verif-elab/{}-env", project.1));
    for (dir, from) in [("export", env.join("modules")), ("meta", env.join("meta"))] {
        let stage = project.0.join(dir);
        std::fs::create_dir(&stage).unwrap();
        for entry in std::fs::read_dir(&from).unwrap() {
            let entry = entry.unwrap();
            std::os::unix::fs::symlink(entry.path(), stage.join(entry.file_name())).unwrap();
        }
    }
    let export = project.0.join("export");
    let modules = std::fs::read_to_string(export.join("modules.txt")).unwrap();
    let index = |name: &str| modules.lines().position(|line| line == name);
    let pinned = |name: &str| index(name).unwrap_or_else(|| panic!("{name} is not a module of the pinned {} environment", project.1));
    let imports = std::fs::read_to_string(export.join("imports.txt")).unwrap();
    let mut rows: Vec<String> = imports.lines().map(str::to_owned).collect();
    let mut headers = std::collections::HashMap::new();
    let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).unwrap();
    let mut visibility: Vec<String> = visibility.lines().map(str::to_owned).collect();
    for &(module, source) in files.iter().filter(|(module, _)| !on_stock.contains(module)) {
        let (is_module, imports) = header(source);
        let mut row: serde_json::Value = serde_json::from_str(&visibility[pinned(module)]).unwrap();
        row["module"] = serde_json::json!(is_module);
        visibility[pinned(module)] = row.to_string();
        // The pinned environment is the project's dependencies' import closure; a fixture imports within it.
        for i in &imports {
            assert!(index(&i.module).is_some(),
                "fixture {module} imports {}, which the pinned {} environment does not have: it holds {}'s import closure; \
                name the fixture after a module of a project whose closure has it", i.module, project.1, project.1);
        }
        rows[pinned(module)] = imports.iter().map(|i| {
            format!("{}{}{}{}", pinned(&i.module), if i.exported { "p" } else { "" }, if i.all { "a" } else { "" }, if i.meta { "m" } else { "" })
        }).collect::<Vec<_>>().join(" ");
        let imports: Vec<_> = imports.iter().map(|i| serde_json::json!({
            "all": i.all, "exported": i.exported, "meta": i.meta, "module": i.module.split('.').collect::<Vec<_>>(),
        })).collect();
        headers.insert(serde_json::json!(module.split('.').collect::<Vec<_>>()), serde_json::Value::Array(imports));
    }
    replace(&export.join("imports.txt"), (rows.join("\n") + "\n").as_bytes());
    replace(&export.join("visibility.jsonl"), (visibility.join("\n") + "\n").as_bytes());
    let parse = std::fs::read_to_string(scratch().join(format!("parse/stock/{}/export.jsonl", project.1))).unwrap();
    let lines: Vec<String> = parse.lines().map(|line| {
        let mut v: serde_json::Value = serde_json::from_str(line).unwrap();
        match v.get("module").and_then(|m| headers.get(m)) {
            Some(imports) => { v["imports"] = imports.clone(); v.to_string() }
            None => line.to_owned(),
        }
    }).collect();
    std::fs::write(project.0.join("parse.jsonl"), lines.join("\n") + "\n").unwrap();
}

struct HeaderImport {
    module: String,
    exported: bool,
    all: bool,
    meta: bool,
}

/// Whether a fixture's header says `module` (`HeaderSyntax.isModule`), and its imports (`HeaderSyntax.imports`): `Init`
/// and its `meta` import unless it says `prelude`, then each explicit import. Use Lean's lexer so that comments and
/// whitespace between tokens do not affect the dependency graph.
fn header(source: &str) -> (bool, Vec<HeaderImport>) {
    use crate::{lex::{Kind, Lexer}, tokens::TokenTable};

    let mut keywords = TokenTable::default();
    for keyword in ["module", "prelude", "public", "meta", "import", "all"] {
        keywords.insert(keyword);
    }
    let lexer = Lexer::new(source, &keywords);
    let mut pos = lexer.whitespace(0).ok();
    let mut tokens = std::iter::from_fn(|| {
        let token = lexer.token(pos?).ok()?;
        pos = Some(token.trail);
        Some((token.kind, &source[token.start..token.stop]))
    }).peekable();
    let is_module = tokens.next_if_eq(&(Kind::Atom, "module")).is_some();
    let mut imports = Vec::new();
    if tokens.next_if_eq(&(Kind::Atom, "prelude")).is_none() {
        imports.push(HeaderImport { module: "Init".into(), exported: true, all: false, meta: false });
        imports.push(HeaderImport { module: "Init".into(), exported: true, all: false, meta: true });
    }
    loop {
        let public = tokens.next_if_eq(&(Kind::Atom, "public")).is_some();
        let meta = tokens.next_if_eq(&(Kind::Atom, "meta")).is_some();
        if tokens.next_if_eq(&(Kind::Atom, "import")).is_none() { break; }
        let all = tokens.next_if_eq(&(Kind::Atom, "all")).is_some();
        let Some((Kind::Ident, module)) = tokens.next() else { break };
        imports.push(HeaderImport { module: module.to_owned(), exported: public || !is_module, all, meta });
    }
    (is_module, imports)
}

#[test]
fn fixture_header_reads_imports_after_comments() {
    let (is_module, imports) = header("/- Copyright /- nested -/ -/\nmodule\nprelude\n\
        public /- import modifiers -/ meta import Lean.Elab.Command -- body follows\n\
        import all Lean.Meta\npublic section\n/-! import Ignored -/");
    assert!(is_module);
    let imports: Vec<_> = imports.iter().map(|i| (i.module.as_str(), i.exported, i.all, i.meta)).collect();
    assert_eq!(imports, [("Lean.Elab.Command", true, false, true), ("Lean.Meta", false, true, false)]);
}

/// Replace a staged file (a link into the pinned data) with `bytes`.
fn replace(path: &std::path::Path, bytes: &[u8]) {
    std::fs::remove_file(path).unwrap();
    std::fs::write(path, bytes).unwrap();
}

/// The key of stock's export of the fixture modules `modules` (in import order, each with its source) on `project`'s
/// pinned data: what the export depends on, the sources and the export formats of the pinned data.
fn stock_key(project: &Project, modules: &[(&str, &str)]) -> String {
    let env = scratch().join(format!("verif-elab/{}-env", project.1));
    let mut h = blake3::Hasher::new();
    h.update(b"fixture-stock\0");
    h.update(project.1.as_bytes());
    for stamp in [env.join("modules/export-format"), env.join("meta/export-format")] {
        h.update(b"\0");
        h.update(&std::fs::read(&stamp).unwrap_or_else(|e| panic!("{}: {e}", stamp.display())));
    }
    for (module, source) in modules {
        h.update(b"\0");
        h.update(module.as_bytes());
        h.update(b"\0");
        h.update(source.as_bytes());
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// Make stock's export of the fixture module `files[i]` the stock data the build compares it with: stock Lean's
/// compile of its source as that module, on stock's compile of the fixture modules before it that are not `on_stock`
/// (bench/file-build/fixture-stock.sh, kept in ~/code/leap-scratch/fixture-stock/KEY). The fixture takes the pinned
/// module's place, which no pinned module outside the fixture imports. A missing export fails the test; with
/// LEAP_FIXTURE_STOCK_REQUESTS set it is recorded there first (a JSON line: key, project, the test, the modules with
/// their sources), for validation's fixtures part to make before it runs the test again.
fn stock_reference(project: &Project, files: &[(&str, &str)], on_stock: &[&str], i: usize) {
    let module = files[i].0;
    let modules: Vec<(&str, &str)> = files[..=i].iter().copied().filter(|(m, _)| !on_stock.contains(m)).collect();
    let key = stock_key(project, &modules);
    let dir = scratch().join("fixture-stock").join(&key);
    let export = project.0.join("export");
    let names = std::fs::read_to_string(export.join("modules.txt")).unwrap();
    let names: Vec<&str> = names.lines().collect();
    let k = names.iter().position(|&n| n == module).unwrap();
    let slots: Vec<usize> = files.iter().map(|(m, _)| names.iter().position(|n| n == m).unwrap()).collect();
    let imports = std::fs::read_to_string(export.join("imports.txt")).unwrap();
    for (j, row) in imports.lines().enumerate() {
        if slots.contains(&j) { continue; }
        let imported = row.split_whitespace().any(|i| i.trim_end_matches(|c: char| c.is_ascii_alphabetic()).parse() == Ok(k));
        assert!(!imported, "fixture {module}: the pinned {} module {} imports it, and would see the fixture's content; \
            name the fixture after a module nothing in the pinned environment imports", project.1, names[j]);
    }
    if !dir.is_dir() {
        if let Some(requests) = std::env::var_os("LEAP_FIXTURE_STOCK_REQUESTS") {
            let row = serde_json::json!({ "key": key, "project": project.1, "test": std::thread::current().name(),
                "modules": modules.iter().map(|(m, s)| serde_json::json!([m, s])).collect::<Vec<_>>() });
            // One write per line: the tests running at once append to the one file.
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(requests).unwrap();
            f.write_all(format!("{row}\n").as_bytes()).unwrap();
        }
        panic!("no stock export of fixture {module} ({key}): validation's fixtures part makes it; by hand, on a VM, run \
            the test with LEAP_FIXTURE_STOCK_REQUESTS=FILE, then bench/file-build/fixture-stock.py FILE {}",
            dir.parent().unwrap().display());
    }
    for (m, _) in &modules {
        if let Ok(messages) = std::fs::read_to_string(dir.join(format!("{m}.rejected"))) {
            panic!("stock Lean rejects the fixture {m}: a fixture holds stock's behaviour; fix it to stock's, or make it \
                a test that expects the failure. Stock's messages:\n{messages}");
        }
    }
    replace(&export.join(format!("{k}.bin")), &std::fs::read(dir.join(format!("{module}.bin"))).unwrap());
    replace(&project.0.join("meta").join(format!("{k}.jsonl")), &std::fs::read(dir.join(format!("{module}.jsonl"))).unwrap());
    let row = std::fs::read_to_string(dir.join(format!("{module}.visibility.json"))).unwrap();
    let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).unwrap();
    let lines: Vec<String> = visibility.lines().enumerate()
        .map(|(j, line)| if j == k { row.trim().to_owned() } else { line.to_owned() }).collect();
    replace(&export.join("visibility.jsonl"), (lines.join("\n") + "\n").as_bytes());
    let entries: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(dir.join(format!("{module}.parser.json"))).unwrap()).unwrap();
    let components: Vec<&str> = module.split('.').collect();
    let parse = std::fs::read_to_string(project.0.join("parse.jsonl")).unwrap();
    let lines: Vec<String> = parse.lines().map(|line| {
        let mut v: serde_json::Value = serde_json::from_str(line).unwrap();
        if v["module"] == serde_json::json!(components) { v["entries"] = entries.clone(); }
        v.to_string()
    }).collect();
    std::fs::write(project.0.join("parse.jsonl"), lines.join("\n") + "\n").unwrap();
}

fn scratch() -> PathBuf {
    PathBuf::from(std::env::var_os("HOME").expect("home directory")).join("code/leap-scratch")
}

/// A project of the fixture modules `files`, in import order, on the dependencies' pinned data, each fixture module
/// compared with stock's compile of its source.
fn fixture(files: &[(&str, &str)]) -> Project {
    fixture_on_stock(files, &[])
}

/// A project of the fixture modules `files`, in import order, whose modules `on_stock` have stock's real version (the
/// pinned project's module of their name) and the others stock's compile of their source.
fn fixture_on_stock(files: &[(&str, &str)], on_stock: &[&str]) -> Project {
    let project = Project::temporary(pinned_project(files[0].0));
    for &(name, source) in files {
        let path = project.0.join(name.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    stage_inputs(&project, files, on_stock);
    for (i, &(name, _)) in files.iter().enumerate() {
        if !on_stock.contains(&name) { stock_reference(&project, files, on_stock, i); }
    }
    project
}

/// Build `project` into `out` with the environment variables `vars`; its standard error.
fn run_build(project: &Project, out: &std::path::Path, target: &str, vars: &[(&str, PathBuf)]) -> String {
    let result = build(project, out, target, vars);
    let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(result.status.success(), "fixture build aborted: {stderr}");
    stderr
}

/// The build of `target` in `project` into `out`, with the environment `vars`, however it ends.
fn build(project: &Project, out: &std::path::Path, target: &str, vars: &[(&str, PathBuf)]) -> std::process::Output {
    let scratch = scratch();
    let dependencies = scratch.join(format!("verif-elab/{}-env", project.1));
    let lean_path = std::fs::read_to_string(dependencies.join("lean-path.txt"))
        .expect("file-build test data; run cargo test through bench/remote/remote-run");
    let meta = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("lean-meta/.lake/build/lib/lean");
    let mut command = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
    command.arg("build")
        .arg(&project.0)
        .arg(scratch.join(format!("deps/{}", project.1)))
        .arg(project.0.join("export"))
        .arg(project.0.join("meta"))
        .arg(project.0.join("parse.jsonl"))
        .arg(out)
        .arg(target)
        .env("LEAP_LEAN_PATH", format!("{}:{}", lean_path.trim(), meta.display()))
        .env("LEAP_BUILD_CACHE", run_cache())
        // One lane, unless the test asks for lanes.
        .env("LEAP_BUILD_LANES", "1");
    for (key, value) in vars { command.env(key, value); }
    run_fixture_command(&mut command)
}

fn run_fixture_command(command: &mut Command) -> std::process::Output {
    let mut running = RUNNING.lock().unwrap();
    while *running >= build_slots() { running = FINISHED.wait(running).unwrap(); }
    *running += 1;
    drop(running);
    let result = command.output();
    *RUNNING.lock().unwrap() -= 1;
    FINISHED.notify_one();
    result.unwrap()
}

/// The modules of `out`'s status rows, each built on own imports and compatible with stock's.
fn statuses(out: &std::path::Path, stderr: &str) -> Vec<String> {
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap();
    status.lines().map(|line| {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        let module = row["module"].as_str().unwrap();
        assert_eq!(row["status"], "built", "{status}\n{stderr}");
        assert_eq!(row["onStandIns"], false, "{status}\n{stderr}");
        assert_eq!(row["compatible"], true, "{status}\n{}\n{stderr}",
            std::fs::read_to_string(out.join(format!("{module}.diff.json"))).unwrap_or_default());
        assert_ne!(row["standIn"], true, "{status}\n{stderr}");
        module.to_owned()
    }).collect()
}

/// Build the fixture modules `files`, in import order, as a project whose last module imports the others; each builds
/// on own imports.
fn check_project(files: &[(&str, &str)]) -> Project {
    let project = fixture(files);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, files.last().unwrap().0, &[]);
    let modules: Vec<&str> = files.iter().map(|&(name, _)| name).collect();
    assert_eq!(statuses(&out, &stderr), modules, "{stderr}");
    project
}

/// `simp`'s unused arguments as stock's linter finds them: a `let` the simprocs' discrimination tree unfolds while it
/// matches a term, in a branch `reduceIte` then drops, is used, and what a discharger's `simp` records is not the
/// command's. Of the fixture's arguments, only the `let` of `untouched` is unused.
#[test]
fn unused_simp_args_as_stock() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/unused_simp_args.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let unused: Vec<&str> = messages.lines().filter(|l| l.contains("This simp argument is unused")).collect();
    assert_eq!(unused.len(), 1, "{messages}");
    assert!(unused[0].starts_with("31:"), "{messages}");
}

/// The linters that read info trees find stock's: Batteries' `unnecessarySeqFocus` and Mathlib's `unusedTactic` on
/// `<;>`'s nodes, none on tactic blocks Lean code's terms postpone (`notation3`, `use`), and a command's `cmdPos` (the
/// header linter's test) at the top-level command's first token. The fixture's `#guard_msgs` hold stock's messages.
#[test]
fn linters_read_stock_info_trees() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/linter_info_trees.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    let positions: Vec<&str> = messages.lines().filter(|l| l.contains("cmdPos is")).collect();
    assert_eq!(positions.len(), 1, "{messages}");
    assert!(positions[0].ends_with("cmdPos is the command's first token: true"), "{messages}");
}

/// `simp`'s discharger decides a hypothesis's parts, not the hypothesis with its metavariables, as stock's does: the
/// simp arguments that close what is left are used.
#[test]
fn simp_discharges_hypotheses_before_instantiating_them() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_discharge_decide.lean"))]);
}

/// The equation lemma of an alternative an earlier one overlaps keeps `simpH`'s local-context order of the overlap
/// hypothesis: the equation `injection` splits off the first discriminant comes after the second discriminant's.
#[test]
fn overlap_hypotheses_in_context_order() {
    check_project(&[("CompPoly", include_str!("fixtures/overlap_hypotheses_order.lean"))]);
}

/// `split` reduces a nested `if` whose condition a hypothesis about a let variable proves.
#[test]
fn split_discharges_by_let_hypothesis() {
    check_project(&[("CompPoly", include_str!("fixtures/split_let_hypothesis.lean"))]);
}

/// A nested occurrence whose container's parameter is a lambda has its auxiliary's minor premises, named and kinded as
/// the container's constructors, and the next auxiliary keeps its own: `Star.refl`'s binder stays explicit.
#[test]
fn nested_lambda_parameter_minors() {
    check_project(&[("CompPoly", include_str!("fixtures/nested_lambda_parameter_minors.lean"))]);
}

/// An `induction` alternative after a tactic `have` keeps the implicit lambdas of its goal's binders.
#[test]
fn have_then_induction_implicit_lambda() {
    check_project(&[("CompPoly", include_str!("fixtures/have_then_induction_implicit_lambda.lean"))]);
}

/// `generalize … at h` reverts `h` when its type has an occurrence of the term up to instance unfolding.
#[test]
fn generalize_at_hypothesis_instances() {
    check_project(&[("CompPoly", include_str!("fixtures/generalize_at_hypothesis_instances.lean"))]);
}

/// Lean code reads an imported module's constants off its `ModuleData` (`constNames`), the module one of the
/// dependency set's artifacts.
#[test]
fn imported_module_data_lists_its_constants() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/imported_const_names.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true"), "{messages}");
}

/// `exact?` finds a lemma of an imported module of the dependency set, whose `ModuleData.constants` it walks.
#[test]
fn library_search_finds_imported_lemmas() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/imported_library_search.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("Equiv.symm_apply_apply"), "{messages}");
}

/// Lean code that imports a module the current module does not see (`importModules`) reads that module's constants
/// off its `ModuleData`, the module one of the dependency set's artifacts: they are the module's whoever reads them.
#[test]
fn imported_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/import_root_unseen_middle.lean")),
        ("CompPoly", include_str!("fixtures/import_root_unseen_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("toPerm listed: true true"), "{messages}");
}

/// Lean code that imports a build module the current module does not see (`importModules`) reads that module's
/// constants off its `ModuleData`: they are the module's whoever reads them, as for an artifact module.
#[test]
fn build_module_data_is_the_modules_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/build_module_data_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/build_module_data_middle.lean")),
        ("CompPoly", include_str!("fixtures/build_module_data_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("listed: true true"), "{messages}");
}

/// Lean code reads `Environment.const2ModIdx` as a map: its size, its keys and a lookup.
#[test]
fn const2modidx_reads_as_a_map() {
    check_project(&[("CompPoly", include_str!("fixtures/const2modidx_keys.lean"))]);
}

/// The splitter of a matcher Lean code made and compiled (a linear `BEq`'s `match_on_same_ctor`) compiles in that
/// matcher's realization environment.
#[test]
fn linear_beq_splitter_compiles() {
    check_project(&[("CompPoly", include_str!("fixtures/linear_beq_splitter.lean"))]);
}

/// Compiled code that applies an erased proof gets the erased value back.
#[test]
fn erased_proof_application() {
    check_project(&[("CompPoly", include_str!("fixtures/erased_proof_application.lean"))]);
}

/// `suppress_compilation`'s local command elaborator of declarations, a dependency's, elaborates the module's
/// declarations as stock does: a declaration named `A.b` inside namespace `A`, each `def` noncomputable, and the local
/// attributes Lean's `elabDeclaration` gives in force.
#[test]
fn suppress_compilation_elaborates_declarations() {
    check_project(&[("CompPoly", include_str!("fixtures/suppress_compilation.lean"))]);
}

#[test]
fn direct_declaration_uses_the_callers_command_state() {
    check_project(&[("CompPoly", include_str!("fixtures/forwarded_declaration.lean"))]);
}

/// A synchronous `addDecl` of a decidability instance applied to its arguments in the wrong order is refused, as
/// stock refuses it, for a concrete instance and for an instance hypothesis over a relation; in order, it is accepted.
/// Lean code's synchronous `addDecl` of `Nat.decLt` with its arguments swapped, at a `Π` type and at `DecidableRel`,
/// throws the kernel's refusal at the call, as stock's does; in order it returns.
#[test]
fn swapped_decidability_probe_throws_at_the_call() {
    check_project(&[("CompPoly", include_str!("fixtures/decidable_swapped_probe.lean"))]);
}

#[test]
fn swapped_decidability_arguments_are_refused() {
    check_project(&[("CompPoly", include_str!("fixtures/decidable_swapped_arguments.lean"))]);
}

/// `set_option genSizeOfSpec false` keeps the `SizeOf` instance and leaves out the constructors' `sizeOf_spec`
/// theorems, as stock's `mkSizeOfInstances` does.
#[test]
fn size_of_spec_theorems_follow_gen_size_of_spec() {
    check_project(&[("CompPoly", include_str!("fixtures/size_of_spec_option.lean"))]);
}

/// Lean's `grind norm` handler and the native `simp` attribute make a preprocessed or inverted statement's auxiliary
/// lemma as stock does: Lean code's lemmas are the module's, the two share the lemma cache, and each names its new
/// lemmas past those the other made.
#[test]
fn grind_and_simp_share_aux_lemmas() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/inverted_aux_lemmas.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/CompPoly.messages")).unwrap();
    assert_eq!(messages, include_str!("fixtures/inverted_aux_lemmas.messages"));
}

/// A constant's `FunInfo` is the environment's, made in a fresh `Meta.Context` (`realizeValue`): the caller's
/// unfolding predicate does not hide a `Decidable` instance parameter behind `DecidableLT`.
#[test]
fn fun_info_of_a_constant_is_made_in_a_fresh_context() {
    check_project(&[("CompPoly", include_str!("fixtures/fun_info_default_context.lean"))]);
}

/// A definition's inline proofs compare free, as a theorem's proof does: the fixture's build adopted as stock's, the
/// same definition with another inline proof in its structural recursion's functional (`_f`) is compatible with it,
/// though the proofs mention other definitions and so give the functional and the definition other heights. The other
/// proof runs the same tactics, so the module's extra module uses stay stock's.
#[test]
fn inline_proofs_compare_free() {
    let source = include_str!("fixtures/inline_proof_free.lean");
    let project = fixture(&[("CompPoly", source)]);
    let variant = source.replace("by have := (inlineProofDown n).2; omega", "by have := (inlineProofDown n).2; have := Nat.zero_le n; omega");
    assert_ne!(variant, source);
    std::fs::write(project.0.join("CompPoly.lean"), variant).unwrap();
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[]);
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly").unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(row["compatible"], true, "{row}\n{stderr}");
}

/// A tactic block elaborated asynchronously contributes its synchronized import dependencies to the module.
#[test]
fn async_tactic_block_extra_mod_uses_reach_export() {
    let project = check_project(&[("CompPoly", include_str!("fixtures/inline_proof_free.lean"))]);
    let metadata = std::fs::read_to_string(project.0.join("out/CompPoly.jsonl")).unwrap();
    let uses: Vec<_> = metadata.lines().filter_map(|line| {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        let module = row["extraModUse"].as_array()?;
        let name = module.iter().map(|part| part.as_str().unwrap()).collect::<Vec<_>>().join(".");
        Some((name, row["exported"].as_bool().unwrap(), row["meta"].as_bool().unwrap()))
    }).collect();
    assert_eq!(uses, [
        ("Init.Notation".into(), true, false),
        ("Init.Tactics".into(), false, false),
        ("Init.Omega".into(), false, false),
        ("Init.Notation".into(), false, false),
    ]);
}

/// `convert` resumes the term elaborators it postponed, also those unification assigned to a hole meanwhile: each
/// `(↑)` in a named argument elaborates to `Subtype.val`.
#[test]
fn convert_resumes_postponed_coe() {
    check_project(&[("CompPoly", include_str!("fixtures/convert_postponed_coe.lean"))]);
}

/// `convert`'s `ignoreTCFailures` reaches the native elaboration inside a Lean elaborator its term calls: Mathlib's
/// `Finset` set builder leaves an instance no search finds to unification.
#[test]
fn convert_ignores_instance_failures_in_lean_elaborators() {
    check_project(&[("CompPoly", include_str!("fixtures/convert_ignored_instance_failure.lean"))]);
}

/// The instance check after a `CoeFun` answer compares beta-reduced argument types, as Lean's `checkApp` does.
#[test]
fn instance_check_compares_beta_reduced_argument_types() {
    check_project(&[("CompPoly", include_str!("fixtures/coe_fun_dependent_outer_mvar.lean"))]);
}

/// `simp` refuses a rewrite whose proof keeps an assignable universe metavariable.
#[test]
fn simp_refuses_rewrites_leaving_universe_metavariables() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_level_mvar_rewrite.lean"))]);
}

/// A structure named `A.B` elaborates inside namespace `A` through its last attribute: `mk_iff` names its theorem
/// there.
#[test]
fn structure_attributes_run_in_its_namespace() {
    check_project(&[("CompPoly", include_str!("fixtures/structure_namespace_attrs.lean"))]);
}

/// An `ext` theorem's `ext_iff` proves each hypothesis's converse by `rfl`, `@[refl]` relations included, or `simp`.
#[test]
fn ext_iff_converse_by_rfl_or_simp() {
    check_project(&[("CompPoly", include_str!("fixtures/ext_iff_refl_simp.lean"))]);
}

/// `isDefEq` fails with the error inferring a type raises in its proof irrelevance check, as Lean's `isProof` does:
/// under an unfolding predicate that hides `DecidableLT`, `inst 1 2` has no type.
#[test]
fn defeq_fails_with_the_type_inference_error() {
    check_project(&[("CompPoly", include_str!("fixtures/defeq_infer_error.lean"))]);
}

/// The declaration ranges of the macros `macro_rules`, `macro`, `notation` and `infixl` declare: a `macro_rules`'s and
/// a `macro`'s start at their keyword, past their documentation and modifiers; a notation's cover the whole command.
#[test]
fn macro_declaration_ranges() {
    check_project(&[("CompPoly", include_str!("fixtures/macro_rules_decl_ranges.lean"))]);
}

/// A local notation naming a section variable, elaborated by Lean tactic code, captures the declaration's section
/// variable.
#[test]
fn section_variable_notation_in_lean_tactic() {
    check_project(&[("CompPoly", include_str!("fixtures/section_var_notation_lean_tactic.lean"))]);
}

/// A mutual block's non-recursive first declaration is added before the cliques after it are, as `addNonRec` adds it.
#[test]
fn mutual_non_recursive_first_declaration_is_visible_to_later_cliques() {
    check_project(&[("CompPoly", include_str!("fixtures/mutual_nonrec_first.lean"))]);
}

/// `getFunInfo` of a constant whose realizations are enabled, at universe metavariables of the caller's context: its
/// realization context sees them as Lean's does (an argument of type `α : Sort ?u` is no proof).
#[test]
fn fun_info_at_level_metavariables() {
    check_project(&[("CompPoly", include_str!("fixtures/fun_info_level_mvars.lean"))]);
}

/// `split_ifs` does not reuse a then-branch simp result in the else-branch.
#[test]
fn split_ifs_does_not_reuse_then_branch_results() {
    check_project(&[("CompPoly", include_str!("fixtures/split_ifs_branch_cache.lean"))]);
}

/// `convert` makes the instance it could not synthesize a new goal when its function is an overloaded name.
#[test]
fn convert_collects_instance_goals_of_an_overloaded_function() {
    check_project(&[("CompPoly", include_str!("fixtures/convert_overloaded_instance_goal.lean"))]);
}

/// `omega` splits disjunctions as deep as they nest.
#[test]
fn omega_splits_without_a_depth_bound() {
    check_project(&[("CompPoly", include_str!("fixtures/omega_deep_case_splits.lean"))]);
}

/// `norm_cast` changes a hypothesis in place when its new type is definitionally equal.
#[test]
fn norm_cast_replaces_defeq_hypotheses_in_place() {
    check_project(&[("CompPoly", include_str!("fixtures/norm_cast_defeq_hyp_in_place.lean"))]);
}

/// A hypothesis simp rewrites definitionally stays the same local theorem at its new type for the later locations.
#[test]
fn simp_local_thm_after_defeq_replace() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_local_thm_after_defeq_replace.lean"))]);
}

/// An erased simp theorem is out of the set Lean code's simp calls use.
#[test]
fn simp_erase_reaches_lean_state() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_erase_lean_state.lean"))]);
}

/// A syntax command's declarations take the scope's options, not those an earlier `set_option … in` left.
#[test]
fn syntax_command_scope_options() {
    check_project(&[("CompPoly", include_str!("fixtures/local_notation_scope_options.lean"))]);
}

/// An instance's generated name elaborates its type as the declaration does, on the command's name generator.
#[test]
fn instance_name_private_matcher() {
    check_project(&[("CompPoly", include_str!("fixtures/instance_name_private_matcher.lean"))]);
}

/// Lean code in an `induction` alternative elaborates in the alternative's goal context.
#[test]
fn induction_alts_tactic_context() {
    check_project(&[("CompPoly", include_str!("fixtures/induction_alts_tactic_context.lean"))]);
}

/// Tactics beneath `·` retain the placeholder's source range for tactic linters.
#[test]
fn cdot_tactic_source_info() {
    check_project(&[("CompPoly", include_str!("fixtures/cdot_tactic_source_info.lean"))]);
}

/// A scoped term keeps tactic info for branch proofs solved after the scope is captured.
#[test]
fn scoped_pending_tactic_info() {
    check_project(&[("CompPoly", include_str!("fixtures/scoped_pending_tactic_info.lean"))]);
}

/// A scoped command keeps free-variable uses in the same info-tree conversion as their binders.
#[test]
fn scoped_variable_use_info() {
    check_project(&[("CompPoly", include_str!("fixtures/scoped_variable_use.lean"))]);
}

/// `exact` elaborates against the goal's type with its metavariables uninstantiated.
#[test]
fn exact_elaborates_against_the_raw_goal_type() {
    check_project(&[("CompPoly", include_str!("fixtures/exact_raw_goal_type.lean"))]);
}

/// `convert` orders holes by creation even when an intervening Lean frame projects the earlier holes.
#[test]
fn convert_orders_holes_by_creation() {
    check_project(&[("CompPoly", include_str!("fixtures/convert_goal_order.lean"))]);
}

/// A namespaced instance's selection range is its whole `declId`, universe parameters included.
#[test]
fn namespaced_instance_selection_covers_universes() {
    check_project(&[("CompPoly", include_str!("fixtures/instance_universe_selection.lean"))]);
}

#[test]
fn dotted_declarations_use_their_namespace() {
    check_project(&[("CompPoly", include_str!("fixtures/dotted_declarations.lean"))]);
}

/// Lean code's `addDecl` exports a private declaration as is under `backward.privateInPublic`: a private definition's
/// `simps` lemma is visible to public declarations.
#[test]
fn private_in_public_lean_add_decl() {
    check_project(&[("CompPoly", include_str!("fixtures/private_in_public_simps.lean"))]);
}

/// A term postpones when its expected type's reducible weak head normal form is a metavariable application.
#[test]
fn postpone_at_reducible_mvar_head() {
    check_project(&[("CompPoly", include_str!("fixtures/postpone_reducible_mvar_head.lean"))]);
}

/// A metavariable Lean's `elimMVarDeps` declared keeps its `numScopeArgs`, so the engine's constant approximation of
/// an application of it to arguments that differ (`isDefEqMVarSelf`) applies after more abstractions.
#[test]
fn lean_mvar_decl_keeps_scope_args() {
    check_project(&[("CompPoly", include_str!("fixtures/qq_match_scope_args.lean"))]);
}

/// `dsimp` visits the goal's target with its assigned metavariables uninstantiated, so it rewrites the binder domain
/// of a lambda assigned to an applied metavariable before the lambda's body.
#[test]
fn dsimp_visits_assigned_metavariable_lambdas() {
    check_project(&[("CompPoly", include_str!("fixtures/dsimp_binder_domain_backward_rfl.lean"))]);
}

/// `dsimp` reduces the root until nothing changes before visiting it again, so a projection of a reducible structure
/// that an unfolding exposes is reduced without visiting the structure.
#[test]
fn dsimp_reduces_to_a_fixpoint_before_visiting() {
    check_project(&[("CompPoly", include_str!("fixtures/dsimp_reduce_to_fixpoint.lean"))]);
}

/// `mod_cast` on an integer numeral's disequality records the extra module uses stock's does.
#[test]
fn norm_cast_int_numeral_ne_records_stock_uses() {
    check_project(&[("CompPoly", include_str!("fixtures/norm_cast_int_numeral_ne.lean"))]);
}

/// `Expr.containsFVar` on a term that shares its subterms, directly and as `fun_prop` calls it, agrees with stock's.
#[test]
fn contains_fvar_on_shared_terms() {
    check_project(&[("CompPoly", include_str!("fixtures/contains_fvar_shared.lean"))]);
}

/// A notation whose right-hand side has a choice node mentioning a variable in each alternative (`{x}`) gets its
/// unexpander: the duplicate-antiquotation check visits a choice's first alternative only.
#[test]
fn notation_unexpander_counts_a_choice_once() {
    check_project(&[("CompPoly", include_str!("fixtures/notation_unexpander_choice_antiquot.lean"))]);
}

/// A function's parameter dependencies take its result type unreduced: simp realizes no `congr_simp` theorem for an
/// abbreviation whose result type mentions its instance argument.
#[test]
fn congr_simp_result_dependencies_use_the_unreduced_type() {
    check_project(&[("CompPoly", include_str!("fixtures/congr_simp_result_type_unreduced.lean"))]);
}

/// A `@[congr]` hypothesis proved by a proof-free simp step is `Iff.of_eq rfl` at the simplified side, which rejects
/// the congruence theorem when the step unfolded a non-reducible definition.
#[test]
fn congr_hypothesis_iff_of_eq_takes_the_proof_sides() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_congr_hypothesis_unfold_rfl.lean"))]);
}

/// A `simp` argument that fails to elaborate is dropped with the messages its elaboration logged.
#[test]
fn failed_simp_argument_drops_its_messages() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_arg_failure_restores_messages.lean"))]);
}

/// `by_cases` and the tactic `if` elaborate as `refine if h : c then ?pos else ?neg`, which introduces the target's
/// instance-implicit binders first; the tactic `if` solves its tactic branches with `case`.
#[test]
fn by_cases_refines_with_implicit_lambda() {
    check_project(&[("CompPoly", include_str!("fixtures/by_cases_implicit_lambda.lean"))]);
}

/// `isDefEq`'s offset check looks at the right side only when the left is an offset or a numeral: the instance check
/// of an `Add.add` whose instance waits on the search's own instance problem would throw `isDefEqStuck` there, and
/// type class resolution then report the problem stuck.
#[test]
fn offset_check_leaves_the_right_side_alone() {
    check_project(&[("CompPoly", include_str!("fixtures/offset_stuck_instance.lean"))]);
}

/// An exposed declaration's body is elaborated in the public scope, where a definition whose body is not exposed does
/// not unfold.
#[test]
fn exposed_body_hides_definitions() {
    check_project(&[("CompPoly", include_str!("fixtures/exposed_body_hides_definitions.lean"))]);
}

/// A type inferred at transparency `all` is not reused at `default`: the inference cache is keyed by the transparency
/// `withInferTypeConfig` puts in force.
#[test]
fn infer_type_cache_keeps_transparency() {
    check_project(&[("Aeneas", include_str!("fixtures/infer_type_cache_transparency.lean"))]);
}

/// Unification's quick check compares terms as Lean's `Expr.eqv` does, up to binder names: one `Meta.isDefEq` node.
#[test]
fn defeq_quick_ignores_binder_names() {
    check_project(&[("Aeneas", include_str!("fixtures/defeq_quick_binder_names.lean"))]);
}

/// A declaration's body context strips its locals' type annotations under the same FVarIds, so instance answers the
/// header found are cached for the body, with the header's binder names.
#[test]
fn synth_cache_spans_cleaned_locals() {
    check_project(&[("Aeneas", include_str!("fixtures/synth_cache_cleaned_locals.lean"))]);
}

/// Lean code's `dsimp` rewrites with an imported `@[backward_defeq]` equation lemma, added to the local simp set, only
/// under `backward.defeqAttrib.useBackward`.
#[test]
fn lean_dsimp_uses_backward_defeq_lemmas() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/dsimp_backward_producer.lean")),
        ("CompPoly", include_str!("fixtures/dsimp_backward_consumer.lean")),
    ]);
}

/// `SizeOf`'s auxiliary lemmas recurse under `withIncRecDepth`, and their recursion limit is not prefixed as a failure
/// to generate the instance.
#[test]
fn size_of_aux_lemma_counts_recursion_depth() {
    check_project(&[("CompPoly", include_str!("fixtures/size_of_aux_lemma_rec_depth.lean"))]);
}

/// `instantiateMVars` and `instantiateLevelMVars` rebuild a level Lean code made with the C++ `mk_max`, which keeps
/// `max 1 (u+1)`.
#[test]
fn instantiate_level_mvars_keeps_cpp_max() {
    check_project(&[("Aeneas", include_str!("fixtures/instantiate_level_mvars_cpp_max.lean"))]);
}

/// In the public scope a default instance of a privately imported module is not tried (`getDefaultInstances`).
#[test]
fn public_scope_skips_privately_imported_default_instances() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/default_instance_private_producer.lean")),
        ("CompPoly", include_str!("fixtures/default_instance_private_consumer.lean")),
    ]);
}

/// An inductive predicate whose type is a definition of a proposition-valued function has no `noConfusionType`.
#[test]
fn prop_former_inductive_has_no_no_confusion() {
    check_project(&[("CompPoly", include_str!("fixtures/prop_former_inductive_no_confusion.lean"))]);
}

/// A tactic starts on the unsolved goals: `swap` after an `apply` whose `by` argument it solved exchanges the two
/// goals left.
#[test]
fn tactics_start_on_the_unsolved_goals() {
    check_project(&[("CompPoly", include_str!("fixtures/tactic_info_prunes_goals.lean"))]);
}

#[test]
fn fin_cases_names_goals_by_index() {
    check_project(&[("CompPoly", include_str!("fixtures/fin_cases_tags.lean"))]);
}

/// A definition's compiler errors are logged at its declaration name, where Lean compiles it.
#[test]
fn compile_errors_at_the_declaration_reference() {
    check_project(&[("CompPoly", include_str!("fixtures/compile_error_reference.lean"))]);
}

/// An `Elab.step` trace prints a missing expected type as `<not-available>`.
#[test]
fn elab_step_trace_prints_missing_expected_type() {
    check_project(&[("CompPoly", include_str!("fixtures/elab_step_trace_no_expected_type.lean"))]);
}

/// The tactic `if` tags its branch goals as its expansion's `refine` does.
#[test]
fn tactic_if_tags_its_branches_as_refine() {
    check_project(&[("CompPoly", include_str!("fixtures/tactic_if_branch_tags.lean"))]);
}

/// An anonymous `replace` clears the `this` it shadows.
#[test]
fn replace_clears_the_hypothesis_it_shadows() {
    check_project(&[("CompPoly", include_str!("fixtures/replace_clears_this.lean"))]);
}

/// Equation statements are made under the options of the caller that first asks for them, with only the equation
/// options reset (`withEqnOptions`); their proofs under the definition's options.
#[test]
fn eqn_statements_use_caller_options() {
    check_project(&[("CompPoly", include_str!("fixtures/eqn_statement_caller_options.lean"))]);
}

/// `open _root_.A in` opens the root namespace `A`.
#[test]
fn open_root_namespace_in() {
    check_project(&[("CompPoly", include_str!("fixtures/open_root_namespace.lean"))]);
}

/// A scoped instance named `A.b` outside any namespace is declared in namespace `A`.
#[test]
fn scoped_instance_with_namespaced_name() {
    check_project(&[("CompPoly", include_str!("fixtures/scoped_instance_namespaced_name.lean"))]);
}

/// `decreasing_by` proves its goals outside the exported scope, where a private lemma is visible.
#[test]
fn decreasing_by_uses_private_lemma() {
    check_project(&[("CompPoly", include_str!("fixtures/decreasing_by_private_lemma.lean"))]);
}

/// A source with CRLF line endings parses as its LF form.
#[test]
fn crlf_sources_parse_as_lf() {
    check_project(&[("CompPoly", include_str!("fixtures/crlf_source.lean"))]);
}

/// `interpreter.prefer_native` is a known option.
#[test]
fn interpreter_prefer_native_is_an_option() {
    check_project(&[("CompPoly", include_str!("fixtures/interpreter_prefer_native_option.lean"))]);
}

/// `decide +kernel` gets the kernel's verdict on its lemma within the tactic.
#[test]
fn decide_kernel_checks_its_lemma_in_the_tactic() {
    check_project(&[("CompPoly", include_str!("fixtures/decide_kernel_verdict.lean"))]);
}

/// `Meta.check`'s application type mismatch prints in the local context it was thrown in.
#[test]
fn check_app_type_mismatch_in_its_context() {
    check_project(&[("CompPoly", include_str!("fixtures/check_app_type_mismatch_context.lean"))]);
}

/// A macro's `Macro.trace` messages are traced after its expansion.
#[test]
fn macro_trace_messages_are_traced() {
    check_project(&[("Aeneas", include_str!("fixtures/macro_trace_messages.lean"))]);
}

/// `reduceCtorEq` reads literals of a type that reduces to `Int` as `Int` constructors.
#[test]
fn ctor_eq_reads_literals_of_a_reduced_type() {
    check_project(&[("CompPoly", include_str!("fixtures/ctor_eq_literal_reduced_type.lean"))]);
}

/// A realization Lean code asks for reports its messages at the caller's reference.
#[test]
fn realization_messages_at_caller_reference() {
    check_project(&[("Aeneas", include_str!("fixtures/realization_message_reference.lean"))]);
}

/// An eta argument for a left-out explicit parameter has a fresh name: a named argument's value refers to the outer
/// local of the parameter's name.
#[test]
fn eta_arguments_take_fresh_names() {
    check_project(&[("CompPoly", include_str!("fixtures/eta_arg_fresh_name.lean"))]);
}

/// `evalTactic`'s `Elab.step` trace node for each tactic step.
#[test]
fn tactic_steps_are_traced() {
    check_project(&[("CompPoly", include_str!("fixtures/tactic_elab_step_trace.lean"))]);
}

/// A constructor's unassigned metavariables become fields (`extraCtorParams`), the constructor's own parameters
/// excepted: a field whose type is such a parameter's metavariable keeps it, and the declaration reports what it could
/// not synthesize.
#[test]
fn extra_ctor_params_except_ctor_params() {
    check_project(&[("CompPoly", include_str!("fixtures/ctor_param_mvar_field.lean"))]);
}

/// `match`'s `withToClear` keeps a generalized variable the alternative's type may depend on through a metavariable.
#[test]
fn match_keeps_variables_the_type_may_depend_on() {
    check_project(&[("CompPoly", include_str!("fixtures/match_keeps_generalized_var.lean"))]);
}

/// `deprecated_syntax`'s warning at each elaboration step of a deprecated kind, in terms, tactics and commands: at the
/// syntax the user wrote, else at the macro that produced it.
#[test]
fn deprecated_syntax_warns_at_each_step() {
    check_project(&[("Aeneas", include_str!("fixtures/deprecated_syntax_steps.lean"))]);
}

/// GuessLex's tactic runs on a recursive call's goal after `MVarId.cleanup`.
#[test]
fn guess_lex_tactic_goal_is_cleaned_up() {
    check_project(&[("CompPoly", include_str!("fixtures/guess_lex_cleanup.lean"))]);
}

/// A `partial_fixpoint` monotonicity term is elaborated without the definition's parameters in context.
#[test]
fn partial_fixpoint_hint_outside_parameters() {
    check_project(&[("CompPoly", include_str!("fixtures/partial_fixpoint_hint_context.lean"))]);
}

/// `#guard_msgs` around an `#eval` that derives the instance it needs restores the scope state the deriving added.
#[test]
fn guard_msgs_eval_deriving() {
    check_project(&[("CompPoly", include_str!("fixtures/guard_msgs_eval_deriving.lean"))]);
}

/// Each guarded check can render its saved matcher before the next check reuses its name.
#[test]
fn guarded_checks_reuse_matcher_names() {
    check_project(&[("CompPoly", include_str!("fixtures/guarded_check_matchers.lean"))]);
}

/// The native elaborator's info trees name their universe metavariables `_uniq.n`, as Lean's name generator does.
#[test]
fn info_tree_variables_take_uniq_names() {
    check_project(&[("CompPoly", include_str!("fixtures/info_tree_uniq_names.lean"))]);
}

/// Match branch variables retain their link to generalized binders for info-tree linters.
#[test]
fn match_generalized_binder_info() {
    check_project(&[("CompPoly", include_str!("fixtures/match_generalized_binder_info.lean"))]);
}

/// The existential form of a coinductive predicate's functor is traced under `trace.Meta.MkIffOfInductiveProp`.
#[test]
fn mk_iff_of_inductive_prop_traces() {
    check_project(&[("CompPoly", include_str!("fixtures/mk_iff_traces.lean"))]);
}

/// `isExprDefEqAuxImpl`'s `Meta.isDefEq` trace node for each unification, with a metavariable application's
/// assignability.
#[test]
fn is_def_eq_traces() {
    check_project(&[("Aeneas", include_str!("fixtures/is_def_eq_traces.lean"))]);
}

/// `#eval` of a term with `let rec`s: Lean code's `elabTerm` runs the native `let rec` elaborator, which registers
/// them in Lean code's term state for its `elabMutualDef` to lift.
#[test]
fn eval_let_rec() {
    check_project(&[("CompPoly", include_str!("fixtures/eval_let_rec.lean"))]);
}

/// A `let rec`'s parameters are the variables its value uses, for the unused variables linter.
#[test]
fn let_rec_parameter_info() {
    check_project(&[("CompPoly", include_str!("fixtures/let_rec_parameter_info.lean"))]);
}

/// A delayed let value records the uses of its binders when it is elaborated after the body.
#[test]
fn let_delayed_binder_info() {
    check_project(&[("CompPoly", include_str!("fixtures/let_delayed_binder_info.lean"))]);
}

/// A discrimination key names its constant so that the name reads back, a name with macro scopes and a digit-only
/// component included: its instances are found.
#[test]
fn key_names_read_back() {
    check_project(&[("Aeneas", include_str!("fixtures/key_name_escapes.lean"))]);
}

/// An `#eval`'s matcher is gone with the environment `#eval` goes back from: the next `#eval` makes its own under the
/// same name.
#[test]
fn eval_matcher_reuse() {
    check_project(&[("CompPoly", include_str!("fixtures/eval_matcher_reuse.lean"))]);
}

/// An erased variable without a type ascription: `withErasedProj` instantiates its carried binding's type.
#[test]
fn erased_variable_without_ascription() {
    check_project(&[("CompPoly", include_str!("fixtures/erased_unannotated.lean"))]);
}

/// Lean code's `elabTerm` resolves names in its Core reader's `currNamespace`.
#[test]
fn lean_code_elaborates_in_its_namespace() {
    check_project(&[("Aeneas", include_str!("fixtures/caller_namespace.lean"))]);
}

/// A term macro's expansion is elaborated under a term node of the macro, and an elaborator that does not take the
/// syntax leaves no node.
#[test]
fn macro_expansion_under_its_term_node() {
    check_project(&[("CompPoly", include_str!("fixtures/macro_term_info.lean"))]);
}

/// The delaborator's syntax, whose synthetic positions grow beyond 32 bits with a term's depth, elaborates.
#[test]
fn delaborated_syntax_with_large_positions() {
    check_project(&[("Aeneas", include_str!("fixtures/delab_large_positions.lean"))]);
}

/// `trivial` and `<;>` expand as Lean's macros where their nodes show: each step's `Elab.step` trace node.
#[test]
fn trivial_expands_as_its_macro() {
    check_project(&[("CompPoly", include_str!("fixtures/trivial_macro_steps.lean"))]);
}

/// The trees the native elaborator hands Lean code (`#check`'s `elabTerm`) show their terms' types under the
/// assignments Lean code's later synthesis makes (the coercions' `Int`).
#[test]
fn handed_tree_types() {
    check_project(&[("CompPoly", include_str!("fixtures/handed_tree_types.lean"))]);
}

/// `recordSimpUses` leaves out Lean's builtin simproc declarations, `grind`'s among them.
#[test]
fn extra_mod_uses_skip_builtin_simprocs() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_builtin_simprocs.lean"))]);
}

/// An `ext_iff` theorem's proof records its dependencies outside the exporting context.
#[test]
fn extra_mod_uses_of_ext_iff_proofs_are_private() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_ext_iff.lean"))]);
}

/// A simp set argument records its extension's module, and a theorem `simp` uses the module that gave it the set's
/// attribute.
#[test]
fn extra_mod_uses_of_simp_sets_and_attributes() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/extra_mod_uses_attribute_producer.lean")),
        ("CompPoly", include_str!("fixtures/extra_mod_uses_simp_set.lean")),
    ]);
}

/// `method_specs` on a definition whose type is not a class names that type, as `getMethodSpecsInfo` does.
#[test]
fn method_specs_non_class() {
    check_project(&[("CompPoly", include_str!("fixtures/method_specs_non_class.lean"))]);
}

/// Lean tactics read the same scoped simproc erasures as native `simp`.
#[test]
fn scoped_simproc_erasure_is_visible_to_lean_tactics() {
    check_project(&[("CompPoly", include_str!("fixtures/scoped_simproc_erasure.lean"))]);
}

/// Mathlib's `letI` records the macro of Lean's `letI`, which it evaluates, as an exported dependency in an exposed
/// definition's body.
#[test]
fn extra_mod_uses_of_mathlib_leti() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_mathlib_leti.lean"))]);
}

/// A `do` block's `if` records the `if-then-else` macro its term expands with, exported in an exposed body.
#[test]
fn extra_mod_uses_of_do_if() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_do_if.lean"))]);
}

/// `syntax_abbrev` names its parsers in the exporting view of its visibility: a public one's are exported `meta` uses.
#[test]
fn extra_mod_uses_of_public_syntax_abbrev() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_syntax_abbrev.lean"))]);
}

/// `norm_cast` proves numeral casts with the `down` set outside `Simp.main`: those lemmas are not recorded.
#[test]
fn extra_mod_uses_skip_norm_cast_down_proofs() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_mod_cast.lean"))]);
}

/// A macro is recorded by its declaration's name, a component of which may contain a dot (`Rat.«…term_/.__1»`).
#[test]
fn extra_mod_uses_of_dotted_macro_names() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_dotted_macro.lean"))]);
}

/// `match` expands the macros of every alternative of an overloaded pattern before collecting its variables.
#[test]
fn extra_mod_uses_of_pattern_choice_alternatives() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_pattern_choice.lean"))]);
}

/// A conv tactic records the macro or non-builtin elaborator Lean runs for its kind, as a tactic does.
#[test]
fn extra_mod_uses_of_conv_macros() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_conv_macro.lean"))]);
}

/// The theorems a simproc's own `simp` uses are the calling run's, recorded with its other simp uses.
#[test]
fn extra_mod_uses_of_simproc_nested_simps() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_simproc_nested_simp.lean"))]);
}

/// `syntax` evaluates its priority in its exporting view, `macro` and `notation` theirs at the command's.
#[test]
fn extra_mod_uses_of_syntax_priorities() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_syntax_prio.lean"))]);
}

/// A dynamic quotation names its parser without exporting, as a term and as a syntax match's pattern.
#[test]
fn extra_mod_uses_of_dynamic_quotations() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_dynamic_quot.lean"))]);
}

/// Native code Lean code calls runs in the caller's exporting view, `withoutExporting` included.
#[test]
fn extra_mod_uses_in_lean_callers_exporting_view() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_lean_without_exporting.lean"))]);
}

/// Well-founded recursion preprocesses in an environment it discards: what that records is not kept.
#[test]
fn extra_mod_uses_skip_wf_preprocessing() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_wf_preprocess.lean"))]);
}

/// A priority is evaluated by expanding its macros, which records them.
#[test]
fn extra_mod_uses_of_priority_macros() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_eval_prio.lean"))]);
}

/// A declaration elaborates the section variables in the scope's exporting view.
#[test]
fn extra_mod_uses_of_public_section_variables() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_section_vars.lean"))]);
}

/// An example elaborates the section variables in the scope's universe names, a `universe` among them.
#[test]
fn example_section_variables_take_scope_universes() {
    check_project(&[("CompPoly", include_str!("fixtures/example_section_universe.lean"))]);
}

/// The `ext` attribute evaluates `default` as its priority when it has none, which records the macro.
#[test]
fn extra_mod_uses_of_ext_default_priority() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_ext_default_prio.lean"))]);
}

/// The `ext` attribute proves `ext_iff` by elaborating Lean's tactic script, which records the macros it expands.
#[test]
fn extra_mod_uses_of_ext_iff_scripts() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_ext_iff_script.lean"))]);
}

/// `unfold` records the `eq_def` it rewrote with, as `Simp.tryTheorem?` does.
#[test]
fn extra_mod_uses_of_unfold_equations() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_unfold_eq_def.lean"))]);
}

/// A declaration that two imports realized independently is a use of the first of them in the importer's import order,
/// whichever the build installed first.
#[test]
fn extra_mod_uses_of_a_twice_realized_declaration() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_realized_twice_a.lean"))]);
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_realized_twice_b.lean"))]);
}

/// The same in lanes, whose processes restore both imports from their checkpoints: the importer sees both copies of the
/// declaration, and its use is one of the first of their modules in its import order.
#[test]
fn extra_mod_uses_of_a_twice_realized_declaration_in_lanes() {
    // Either import order: the build installs the two copies in one order, and stock takes the first import's.
    for user in [include_str!("fixtures/realized_twice_lanes_use.lean"), include_str!("fixtures/realized_twice_lanes_use_b.lean")] {
        let project = fixture(&[
            ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/realized_twice_lanes_a.lean")),
            ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/realized_twice_lanes_b.lean")),
            ("CompPoly", user),
        ]);
        let out = project.0.join("out");
        let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
        let mut built = statuses(&out, &stderr);
        built.sort();
        assert_eq!(built, ["CompPoly", "CompPoly.Data.Bytes.Bias", "CompPoly.Data.Classes.LawfulBEq"]);
    }
}

/// A simp theorem that matched and whose rewrite simp then rejected for unassigned metavariables counts as used: its
/// module is a dependency (`tryTheoremCore` records it before the rejection).
#[test]
fn extra_mod_uses_of_a_rejected_simp_rewrite() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/simp_rejected_rewrite_box.lean")),
        ("CompPoly", include_str!("fixtures/simp_rejected_rewrite_use.lean")),
    ]);
}

/// A macro that macro code expands through `expandMacro?` (`low`, inside `eval_prio`) is recorded with the macro that
/// ran it, as `liftMacroM` records `expandedMacroDecls`.
#[test]
fn extra_mod_uses_of_a_nested_macro() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_nested_macro.lean"))]);
}

/// A `dsimp` run on a recursor at `n + 1` reduces the recursor before visiting its reduction's constructor terms.
#[test]
fn extra_mod_uses_of_dsimp_on_a_recursor_at_a_literal() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_dsimp_nat_rec.lean"))]);
}

/// A `public instance`'s named priority outside a `public section` is expanded under the declaration's own visibility
/// (`mkDefView` under `isInferredPublic`), so the priority's macro is an exported use.
#[test]
fn extra_mod_uses_of_a_public_instance_priority() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_public_instance_priority.lean"))]);
}

/// A tactic elaborator over a quotation pattern records the `Init.Coe` use stock's expansion of its coercions does.
#[test]
fn extra_mod_uses_of_coercions_in_a_tactic() {
    check_project(&[("AeneasMeta", include_str!("fixtures/extra_mod_uses_coe_fcongr.lean"))]);
}

/// A hypothesis whose statement applies a `let`-bound predicate rewrites the predicate's occurrences to `True`, with or
/// without a `let` variable among the arguments to unfold.
#[test]
fn simp_uses_a_let_predicate_hypothesis() {
    check_project(&[("CompPoly", include_str!("fixtures/simp_let_predicate_hypothesis.lean"))]);
}

/// A `simp` run's callbacks into Lean code rebuild its simp sets without recording their extensions.
#[test]
fn simp_callbacks_record_no_simp_set_extension() {
    check_project(&[("CompPoly", include_str!("fixtures/extra_mod_uses_simp_callback_sets.lean"))]);
}

/// `instantiateMVars` of a metavariable Lean code assigned is the value it assigned, the same object wherever the
/// metavariable occurs (grind's pointer-keyed tables rely on it).
#[test]
fn instantiate_mvars_sharing() {
    check_project(&[("CompPoly", include_str!("fixtures/instantiate_mvars_sharing.lean"))]);
}

/// `inferType` of a free variable outside the local context throws: a variable that escaped its `withLetDecl` has no type.
#[test]
fn infer_fvar_scope() {
    check_project(&[("Aeneas", include_str!("fixtures/infer_fvar_scope.lean"))]);
}

/// A match alternative's constraints are solved in the goal's local context, where its discriminants are.
#[test]
fn match_leaf_goal_context() {
    check_project(&[("CompPoly", include_str!("fixtures/match_leaf_goal_context.lean"))]);
}

/// A native operation Lean code calls traces in Lean code's trace options, before Lean code's next own trace node.
#[test]
fn native_call_traces() {
    check_project(&[("Aeneas", include_str!("fixtures/native_call_traces.lean"))]);
}

#[test]
fn native_binding_uses_the_core_name_generator() {
    check_project(&[("AeneasMeta", include_str!("fixtures/native_binding_mvar_names.lean"))]);
}

/// `pp.macroStack` adds the macro stack an error was thrown under to its message.
#[test]
fn macro_stack() {
    check_project(&[("CompPoly", include_str!("fixtures/macro_stack.lean"))]);
}

/// A syntax-extending command traces the commands it expands to and their definitions' bodies.
#[test]
fn syntax_command_traces() {
    check_project(&[("Aeneas", include_str!("fixtures/syntax_command_traces.lean"))]);
}

/// Lean code's `Kernel.check` runs the kernel on the term itself, and a refusal is the kernel's structured exception
/// (`Kernel.Exception.invalidProj` for an out-of-range projection), as `addDecl`'s is.
#[test]
fn kernel_check_exception() {
    check_project(&[("CompPoly", include_str!("fixtures/kernel_check_exception.lean"))]);
}

/// Constants Lean code copies from a branch with `Environment.replayConsts` keep their realizations' records
/// (`congrKindsExt`'s argument kinds of a congruence theorem) in the export, as `replayKernel` replays them.
#[test]
fn replayed_constants_keep_realization_records() {
    check_project(&[("CompPoly", include_str!("fixtures/replayed_realization_records.lean"))]);
}

/// An instance found through a local instance whose type leaves a universe open fixes that universe (`check` in
/// `applyAbstractResult?`), also when the answer comes from another declaration's search.
#[test]
fn xcache_hit_fixes_local_instance_levels() {
    check_project(&[("CompPoly", include_str!("fixtures/xcache_hit_level_check.lean"))]);
}

/// Each of Lean code's frontend runs (`IO.processCommands`, Lake's `lakefile.lean` elaboration) names its
/// metavariables with a name generator of its own: the second run's coercion `"widget" : FilePath` finds its
/// instance, though its instance search names a metavariable as the first run named another.
/// A later run publishes an inductive block and its helpers using the declarations of that run's environment.
#[test]
fn frontend_runs_have_their_own_metavariable_names() {
    check_project(&[("AeneasMeta", include_str!("fixtures/frontend_run_metavariable_names.lean"))]);
}

/// The code Lean compiles does not depend on the Lean runs before it in the module: code whose compilation follows the
/// hashes of the compiler's free variables compiles to the same IR after one, two or three extra runs.
#[test]
fn compiled_code_is_independent_of_earlier_runs() {
    let source = include_str!("fixtures/join_point_context.lean");
    let (header, rest) = source.split_once('\n').unwrap();
    let ir = |runs: usize| {
        let project = check_project(&[("AeneasMeta", &format!("{header}\n{}{rest}", "run_cmd pure ()\n".repeat(runs)))]);
        ir_decls(&project, "AeneasMeta", |d| (lean_rt::name::name_string(unsafe { lean_rt::obj::ctor_get(d, 0) }), object_text(d)))
    };
    let plain = ir(0);
    assert!(plain.iter().any(|(n, _)| n == "postDefaultCopy"), "{plain:?}");
    for runs in 1..=3 {
        assert_eq!(ir(runs), plain, "after {runs} extra runs");
    }
}

/// Each lakefile elaborates with its own declarations, including Lake's generated `_package`.
#[test]
fn frontend_lakefiles_check_in_separate_environments() {
    use std::{fs, os::unix::fs::symlink};
    let fixture = Project::temporary("lakefiles");
    let root = &fixture.0;
    let home = PathBuf::from(std::env::var_os("HOME").unwrap());
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| home.join(".elan"), PathBuf::from);
    let toolchain = "leanprover--lean4---v4.35.0";
    let key_script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../bench/remote/leapmeta-key.py");
    let key = Command::new("python3").args(["-B", key_script.to_str().unwrap(), "dir", "HEAD"]).output().unwrap();
    assert!(key.status.success(), "{}", String::from_utf8_lossy(&key.stderr));
    let set = scratch().join("deps/leap").join(String::from_utf8_lossy(&key.stdout).trim());
    assert!(set.join("modules.txt").is_file(), "{}", set.display());

    let leap = root.join("bin/leap");
    fs::create_dir(leap.parent().unwrap()).unwrap();
    symlink(env!("CARGO_BIN_EXE_leap-elab"), &leap).unwrap();
    let leap_home = root.join("home");
    let cache = leap_home.join(".cache/leap");
    fs::create_dir_all(cache.join("toolchains")).unwrap();
    symlink(set, cache.join("toolchains").join(toolchain)).unwrap();
    symlink(home.join(".cache/leap/native"), cache.join("native")).unwrap();

    for (name, bin) in [("stock", elan.join("toolchains").join(toolchain).join("bin/lake")), ("leap", leap)] {
        let workspace = root.join(name);
        fs::create_dir_all(workspace.join("dependency")).unwrap();
        for (path, source) in [
            ("lean-toolchain", "leanprover/lean4:v4.35.0\n"),
            ("lakefile.lean", include_str!("fixtures/frontend_lakefiles/lakefile.lean")),
            ("dependency/lakefile.lean", include_str!("fixtures/frontend_lakefiles/dependency/lakefile.lean")),
            ("Root.lean", "import Dep\nexample : dependencyValue = 2 := rfl\n"),
            ("dependency/Dep.lean", "def dependencyValue : Nat := 2\n"),
        ] {
            fs::write(workspace.join(path), source).unwrap();
        }
        let mut command = Command::new(bin);
        if name == "leap" {
            command.env("HOME", &leap_home).env("ELAN_HOME", &elan).env("LEAP_BUILD_CACHE", run_cache());
        }
        command.current_dir(&workspace).args(["build", "Root"]).env("LAKE_NO_CACHE", "1")
            .env("LEAP_BUILD_LANES", "1").env_remove("LEAN_PATH").env_remove("LEAP_LEAN_PATH");
        let output = run_fixture_command(&mut command);
        assert!(output.status.success(), "{name}:\n{}\n{}", String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr));
    }
}

#[test]
fn grind_set_config_records() {
    check_project(&[("CompPoly", include_str!("fixtures/grind_set_config_records.lean"))]);
}

/// Lean's `cbv` under `conv` shares each step's terms with `shareCommonAlphaInc`. The terms it gets back from native
/// operations are handles, rebuilt from their children on every visit; with each handle's shared form remembered,
/// a step shares only its new nodes.
#[test]
fn conv_cbv_shares_handles_once() {
    check_project(&[("AeneasMeta", include_str!("fixtures/cbv_conv_dedup.lean"))]);
}

/// A `let rec` whose body elaboration postponed records its value as a metavariable delayed-assigned over the
/// parameters; the unused variables linter instantiates it through the info trees' metavariable context, so the
/// variables the body uses are used, as in stock. Its inferred type mentions no `let` of the enclosing body.
#[test]
fn postponed_let_rec_bodies_use_their_variables() {
    let project = check_project(&[("AeneasMeta", include_str!("fixtures/let_rec_postponed_uses.lean"))]);
    let messages = std::fs::read_to_string(project.0.join("out/AeneasMeta.messages")).unwrap_or_default();
    assert!(!messages.contains("is not explicitly referenced"), "{messages}");
}

/// An importer's Lean code finds a build module's definitions by well-founded recursion in `WF.eqnInfoExt`, private
/// ones included, with their clique, non-recursive definition, argument packer and fixed parameters.
#[test]
fn imported_wf_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/wf_eqn_info_a.lean")),
        ("CompPoly", include_str!("fixtures/wf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("half: #[wfHalf] wfHalf #[#[n]] 0 []"), "{messages}");
    assert!(messages.contains("down: #[_private.CompPoly.Data.Bytes.Bias.0.wfDown] _private.CompPoly.Data.Bytes.Bias.0.wfDown #[#[n]] 1 []"), "{messages}");
}

/// One `attribute [grind =]` command for 600 theorems costs each application what a fresh command's does, not more
/// the more the command has applied: it builds within stock's heartbeat budget.
#[test]
fn grind_attribute_applications_in_one_command() {
    check_project(&[("CompPoly", include_str!("fixtures/grind_attr_one_command.lean"))]);
}

/// Lean code's `mkEmptyEnvironment` (Duper's `main` builds its problem's environment from it) is the engine's
/// environment of no imports: declarations added to it, and Lean code run over it, see them.
/// `SizeOf` of a structure with a private constructor over a private structure's field, and of an inductive with
/// private constructors, in a module: the spec theorems' statements and proofs agree.
#[test]
fn size_of_specs_of_private_constructors() {
    check_project(&[("AeneasMeta", include_str!("fixtures/size_of_private_ctor.lean"))]);
}

#[test]
fn empty_environment_is_the_engines() {
    check_project(&[("AeneasMeta", include_str!("fixtures/empty_environment.lean"))]);
}

/// An import root of a running program may not import a module of the build its own module does not import: the
/// process building a module holds only its imports, so it has neither that module's constants nor its kernel section,
/// and `importModules` says so. Stock imports any module built before.
#[test]
fn an_import_root_refuses_a_build_module_its_module_does_not_import() {
    let files = [
        ("Aeneas", include_str!("fixtures/root_build_module_producer.lean")),
        ("AeneasMeta", include_str!("fixtures/root_build_module_consumer.lean")),
    ];
    let project = fixture(&files);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "AeneasMeta", &[]);
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_default();
    assert!(stderr.contains("importModules: Aeneas is not loaded in this process") || status.contains("importModules: Aeneas is not loaded in this process"),
        "{stderr}\n{status}");
}

/// A module that realizes a reserved name another module of the build already holds, behind a private import it
/// cannot see, lists the realization among its own constants, as stock's own realization of it is.
#[test]
fn hidden_realization_is_the_realizers_own() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/adopted_realization_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/adopted_realization_middle.lean")),
        ("CompPoly.Data.Option.Lemmas", include_str!("fixtures/adopted_realization_last.lean")),
        ("CompPoly.Multilinear.TransformEquiv", include_str!("fixtures/adopted_realization_hidden.lean")),
        ("CompPoly", include_str!("fixtures/adopted_realization_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("CompPoly.Data.Classes.LawfulBEq: true"), "{messages}");
    assert!(messages.contains("CompPoly.Multilinear.TransformEquiv: true"), "{messages}");
}

/// An importer's Lean code finds a build module's `partial_fixpoint` definition in `PartialFixpoint.eqnInfoExt`, with
/// its clique, packed non-recursive definition and fixed parameters.
#[test]
fn imported_partial_fixpoint_eqn_info() {
    let project = check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/pf_eqn_info_a.lean")),
        ("CompPoly", include_str!("fixtures/pf_eqn_info_root.lean")),
    ]);
    let messages = std::fs::read_to_string(project.0.join("out").join("CompPoly.messages")).unwrap();
    assert!(messages.contains("pf: [pfLoop] pfLoop 1 1 []"), "{messages}");
}

/// An importer's `#print axioms` of a structure reads the axioms its module exported for it, which stock collects
/// walking the module's constants in its constant map's order: a structure first reached from its constructor's
/// type has none of its fields' axioms (`S9`, `S15` and `S27` of the fixture's).
#[test]
fn exported_axioms_in_stocks_walk_order() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/exported_axioms_order_a.lean")),
        ("CompPoly", include_str!("fixtures/exported_axioms_order_root.lean")),
    ]);
}

/// A Lean command elaborator of a module the build compiled elaborates a parser declaration it made
/// (`elabCommand` of an `@[term_parser]` definition), as StrataDDM's `declare_tagged_region` does.
#[test]
fn lean_command_elaborates_parser_declaration() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/tagged_region_a.lean")),
        ("CompPoly", include_str!("fixtures/tagged_region_root.lean")),
    ]);
}

/// Each command Lean code elaborates (`elabCommand`) runs its steps on a heartbeat budget of their own, as
/// `Command.liftCoreM` starts one: many small generated declarations within one command stay within `maxHeartbeats`.
#[test]
fn nested_commands_have_their_own_heartbeat_budget() {
    check_project(&[("CompPoly", include_str!("fixtures/nested_command_heartbeats.lean"))]);
}

/// `grind`'s term argument `(by aesop : t)` leaves no extra module uses (`extraModUses`) of the lemmas aesop's simp
/// uses, as stock's doesn't: their records are in an environment the Lean code goes back from.
#[test]
fn grind_term_argument_module_uses() {
    check_project(&[("CompPoly", include_str!("fixtures/grind_aesop_param.lean"))]);
}

/// `fun_induction` of a private function defined by structural recursion through a nested inductive (a list of a
/// structure of the type), in a module, as of a public one.
#[test]
fn private_nested_structural_fun_induction() {
    check_project(&[("CompPoly", include_str!("fixtures/funind_private_nested.lean"))]);
}

/// Two modules that realize a function's match congruence equations (`fun_induction`) independently name the
/// auxiliary sparse `casesOn` their realizations make each under their own module, so that an importer of both has
/// no two declarations of one name.
#[test]
fn diamond_realizations_keep_auxiliary_names_apart() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/sparse_diamond_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/sparse_diamond_b.lean")),
        ("CompPoly.Multilinear.TransformEquiv", include_str!("fixtures/sparse_diamond_c.lean")),
        ("CompPoly", include_str!("fixtures/sparse_diamond_root.lean")),
    ]);
}

/// An exposed definition's equation, whose statement takes an instance its module imports only privately (re-synthesized
/// in a theorem's proof), is proved in the realization's exporting environment: `rfl` fails there, so the equation is
/// no `rfl` theorem to validate against the public view.
#[test]
fn equations_of_exposed_definitions_are_proved_in_the_public_view() {
    check_project(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("fixtures/private_instance_eqn_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("fixtures/private_instance_eqn_b.lean")),
        ("CompPoly.Multilinear.TransformEquiv", include_str!("fixtures/private_instance_eqn_c.lean")),
        ("CompPoly", include_str!("fixtures/private_instance_eqn_root.lean")),
    ]);
}
