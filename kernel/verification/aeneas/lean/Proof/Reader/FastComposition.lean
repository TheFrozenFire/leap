import Proof.Reader.FastTables
import Proof.Reader.Tables

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536

/-- A fast record adds precisely one fresh resolved source binding. -/
inductive FastTableStep (before : RecordTables) : RecordTables → Prop
  | name (index : Nat) (value : ConLeche.Name) : before.names index = none →
      FastTableStep before {before with names := fun k => if k = index then some value else before.names k}
  | expr (index : Nat) (value : ConLeche.Expr) : before.exprs index = none →
      FastTableStep before {before with exprs := fun k => if k = index then some value else before.exprs k}

/-- Fast record updates leave every earlier source entry unchanged. -/
theorem FastTableStep.extends {before after} (h : FastTableStep before after) : TablesExtend before after := by
  cases h <;> constructor <;> intro index value hv <;> simp_all
  all_goals intro hi; subst index; simp_all

/-- Successful fast freshness probes discharge mathematical expression-index freshness through table coverage. -/
theorem fresh_expr_source {before : parse.Input} {tables : RecordTables} {index : U64}
    (ht : RecordTablesRead before tables)
    (h : parse.IndexMap.fresh before.exprs index = ok (some ())) : tables.exprs index.val = none := by
  cases hs : tables.exprs index.val with
  | none => rfl
  | some e =>
    obtain ⟨id, _, hi, _⟩ := ht.exprs _ _ hs
    exact (index_fresh_absent h id hi).elim

/-- Successful fast freshness probes discharge mathematical name-index freshness through table coverage. -/
theorem fresh_name_source {before : parse.Input} {tables : RecordTables} {index : U64}
    (ht : RecordTablesRead before tables)
    (h : parse.IndexMap.fresh before.names index = ok (some ())) : tables.names index.val = none := by
  cases hs : tables.names index.val with
  | none => rfl
  | some n =>
    obtain ⟨id, hi, _⟩ := (ht.names _ _).mp hs
    exact (index_fresh_absent h id hi).elim

/-- A successful expression fast path has the original resolved syntax at its newly allocated handle. -/
theorem fast_expr_result {before : parse.Input} {tables : RecordTables}
    {index : U64} {id : U32} {terms : term.Terms} {dense : alloc.vec.Vec U32}
    {source value : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (hf : parse.IndexMap.fresh before.exprs index = ok (some ()))
    (he : ReadingExtends before.t terms before.env before.env)
    (hr : ExprReads terms before.env noLocals id value) (ha : SyntaxAgrees source value)
    (hp : alloc.vec.Vec.push before.exprs.dense id = ok dense) :
    ∃ next, FastTableStep tables next ∧
      RecordTablesRead {before with t := terms, exprs := {before.exprs with dense}} next ∧
      NamesCoherent before.env :=
  ⟨_, .expr _ source (fresh_expr_source ht hf), fast_expr_tables ht hf he hr ha hp, hw⟩

/-- A successful name fast path commits its canonical structural name at exactly the fresh index. -/
theorem fast_name_result {before : parse.Input} {tables : RecordTables}
    {index : U64} {id : U32} {environment : env.Environment} {dense : alloc.vec.Vec U32}
    {source : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent environment)
    (hf : parse.IndexMap.fresh before.names index = ok (some ()))
    (he : ArenaExtends before.env.name_keys environment.name_keys)
    (hr : CNameReads environment id source)
    (hp : alloc.vec.Vec.push before.names.dense id = ok dense) :
    ∃ next, FastTableStep tables next ∧
      RecordTablesRead {before with env := environment, names := {before.names with dense}} next ∧
      NamesCoherent environment :=
  ⟨_, .name _ source (fresh_name_source ht hf), fast_name_tables ht hf he hr hp, hw⟩

/-- Resolved source expressions are associated with the actual imported syntax node. -/
def FastNodeReads (before : parse.Input) (node : expr_ast.Node) : Prop :=
  ∃ source value, Terms.NodeReads before.t before.env noLocals node value ∧ SyntaxAgrees source value

theorem fast_app_reads {before tables f a} (ht : RecordTablesRead before tables)
    (hf : ∃ index, parse.IndexMap.next before.exprs index = ok (some f))
    (ha : ∃ index, parse.IndexMap.next before.exprs index = ok (some a)) :
    FastNodeReads before (.App f a) := by
  obtain ⟨fi, hf⟩ := hf
  obtain ⟨ai, ha⟩ := ha
  obtain ⟨F, fv, _, hF, hfa⟩ := expr_next_reads ht hf
  obtain ⟨A, av, _, hA, haa⟩ := expr_next_reads ht ha
  exact ⟨_, _, .app hF hA, .app hfa haa⟩

theorem fast_lam_reads {before tables d b cursor out} (ht : RecordTablesRead before tables)
    (h : parse.Input.binder_fields before cursor = ok (some (d, b), out)) :
    FastNodeReads before (.Lam d b) := by
  obtain ⟨D, B, dv, bv, hd, hda, hb, hba⟩ := binder_fields_reads ht h
  exact ⟨_, _, .lam hd hb, .lam hda hba⟩

theorem fast_pi_reads {before tables d b cursor out} (ht : RecordTablesRead before tables)
    (h : parse.Input.binder_fields before cursor = ok (some (d, b), out)) :
    FastNodeReads before (.Pi d b) := by
  obtain ⟨D, B, dv, bv, hd, hda, hb, hba⟩ := binder_fields_reads ht h
  exact ⟨_, _, .pi hd hb, .pi hda hba⟩

theorem fast_const_reads {before tables nm ua levels sources} (ht : RecordTablesRead before tables)
    (hn : ∃ index, parse.IndexMap.next before.names index = ok (some nm))
    (hu : expr_ast.universe_args.UniverseArgs.new levels = ok ua)
    (hs : List.Forall₂ (SourceLevelReads before) levels.val sources) :
    FastNodeReads before (.Const nm ua) := by
  obtain ⟨index, hn⟩ := hn
  obtain ⟨sourceName, _, parentName, hname, rfl⟩ := name_next_reads ht hn
  obtain ⟨values, hr, ha⟩ := source_levels_values hs
  exact ⟨_, _, .const hname (by simpa [Terms.universe_args_new hu] using hr), .const ha⟩

theorem compound_source_reads {before : parse.Input} {node id terms}
    (storage : ArenaWF before.t.scope.nodes)
    (h : term.Terms.import_compound before.t node = ok (id, terms))
    (hn : FastNodeReads before node) :
    ∃ source value, ReadingExtends before.t terms before.env before.env ∧
      ExprReads terms before.env noLocals id value ∧ SyntaxAgrees source value := by
  obtain ⟨source, value, hn, ha⟩ := hn
  obtain ⟨he, hr⟩ := import_compound_reads storage.base hn h
  exact ⟨source, value, he, hr, ha⟩

theorem node_source_reads {before : parse.Input} {node id terms}
    (storage : ArenaWF before.t.scope.nodes)
    (h : term.Terms.import_node before.t node = ok (id, terms))
    (hn : FastNodeReads before node) :
    ∃ source value, ReadingExtends before.t terms before.env before.env ∧
      ExprReads terms before.env noLocals id value ∧ SyntaxAgrees source value := by
  obtain ⟨source, value, hn, ha⟩ := hn
  obtain ⟨he, hr⟩ := import_node_reads storage hn h
  exact ⟨source, value, he, hr, ha⟩

/-- A successful optional pair component determines the complete returned pair. -/
theorem pair_result_some {α β} {call : Result (Option α × β)} {pair : Option α × β} {value : α}
    (h : call = ok pair) (hv : pair.1 = some value) : call = ok (some value, pair.2) := by
  cases pair with
  | mk found rest =>
    dsimp only at hv ⊢
    rw [hv] at h
    exact h

/-- Successful fast universe lists have complete ordered source readings. -/
theorem fast_loop_result_reads {before tables cursor tag constant us a a1 a2 s s1 s2 s3 out levels}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.fast_line_loop before cursor tag constant us a a1 a2 s s1 s2 s3 = ok (.inr (out, levels)))
    (hempty : us.val = []) : ∃ sources, List.Forall₂ (SourceLevelReads before) levels.val sources := by
  have hr := fast_line_loop_reads tables before cursor tag constant us a a1 a2 s s1 s2 s3 _ h ht []
    (by rw [hempty]; exact .nil)
  simpa only [List.nil_append] using hr

/-- A returning failed universe probe cannot report a committed fast line. -/
theorem fast_loop_no_success {before tables cursor tag constant us a a1 a2 s s1 s2 s3 after len}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.fast_line_loop before cursor tag constant us a a1 a2 s s1 s2 s3 = ok (.inl (some len, after)))
    (hempty : us.val = []) : False := by
  have hf := fast_line_loop_reads tables before cursor tag constant us a a1 a2 s s1 s2 s3 _ h ht []
    (by rw [hempty]; exact .nil)
  change some len = none at hf
  contradiction

/-- Composition of the generated fast reader preserves complete tables and canonical names while committing exactly one fresh binding. -/
theorem fast_line_tables {before after : parse.Input} {tables : RecordTables} {rest len}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (storage : ArenaWF before.t.scope.nodes)
    (h : parse.Input.fast_line before rest = ok (some len, after)) :
    ∃ next, FastTableStep tables next ∧ RecordTablesRead after next ∧ NamesCoherent after.env := by
  unfold parse.Input.fast_line at h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | (guard_cursor_call h term.Terms.import_compound
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, terms⟩, hi, h⟩ := step
       obtain ⟨source, value, he, hr, ha⟩ := compound_source_reads storage hi (by
         first
         | exact fast_app_reads ht ⟨_, by assumption⟩ ⟨_, by assumption⟩
         | exact fast_lam_reads ht (pair_result_some (by assumption) (by assumption))
         | exact fast_pi_reads ht (pair_result_some (by assumption) (by assumption))))
    | (guard_cursor_call h term.Terms.import_node
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, terms⟩, hi, h⟩ := step
       obtain ⟨source, value, he, hr, ha⟩ := node_source_reads storage hi (by
         apply fast_const_reads ht ⟨_, by assumption⟩ (by assumption)
         first
         | exact .nil
         | exact (fast_loop_result_reads ht (by assumption) rfl).choose_spec))
    | (guard_cursor_call h ingest.Exact.plain_string
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨found, cursor⟩, hp, h⟩ := step
       cases found
       · skip
       · obtain ⟨text, htext⟩ := plain_string_readable hp)
    | (guard_cursor_call h parse.Input.binder_fields
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨found, cursor⟩, hp, h⟩ := step
       cases found
       · skip
       · next fields => cases fields)
    | (guard_cursor_call h env.Environment.str_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, environment⟩, hi, h⟩ := step
       obtain ⟨sourceName, _, parentName, hn, rfl⟩ := name_next_reads ht (by assumption)
       obtain ⟨text, hs⟩ := plain_string_readable (pair_result_some (by assumption) (by assumption))
       obtain ⟨hw', he, hr⟩ := str_name_spec hw hn hs hi)
    | (guard_cursor_call h env.Environment.num_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨id, environment⟩, hi, h⟩ := step
       obtain ⟨sourceName, _, parentName, hn, rfl⟩ := name_next_reads ht (by assumption)
       obtain ⟨hw', he, hr⟩ := num_name_spec hw hn rfl hi)
    | split at h
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨value, hr, h⟩ := step))
  all_goals
    try (guard_cursor_bind h
         obtain ⟨dense, hp, h'⟩ := bind_eq_ok h
         clear h
         rename h' => h)
    cases Result.ok_injective h
    first
    | exact (fast_loop_no_success ht (by assumption) rfl).elim
    | exact fast_expr_result ht hw (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    | exact fast_name_result ht (by assumption) (by assumption) (by assumption) ⟨_, by assumption, rfl⟩ (by assumption)

end
end Kernel.Proof.Reader
