import Proof.Reader.FastComposition

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Appending a resolved name retains the complete ordered mathematical list. -/
theorem name_readings_push {before : parse.Input} {names out : alloc.vec.Vec U32}
    {sources : List ConLeche.Name} {id : U32} {source : ConLeche.Name}
    (hs : List.Forall₂ (CNameReads before.env) names.val sources)
    (hp : alloc.vec.Vec.push names id = ok out) (hr : CNameReads before.env id source) :
    List.Forall₂ (CNameReads before.env) out.val (sources ++ [source]) := by
  rw [Levels.vec_push_val hp]
  exact List.rel_append hs (.cons hr .nil)

/-- A successful name-list loop resolves every returned name in its original order. -/
theorem name_list_loop_reads (before : parse.Input) (tables : RecordTables) :
    ∀ cursor names found out,
      parse.Input.name_list_loop cursor before names = ok (found, out) →
      RecordTablesRead before tables → ∀ sources,
      List.Forall₂ (CNameReads before.env) names.val sources →
      match found with
      | none => True
      | some result => ∃ tail,
          List.Forall₂ (CNameReads before.env) result.val (sources ++ tail) := by
  partial_induct parse.Input.name_list_loop
  intro loop ih cursor names found out h ht sources hs
  dsimp only at h
  obtain ⟨⟨number, nextCursor⟩, _, h⟩ := bind_eq_ok h
  cases number with
  | none => cases Result.ok_injective h; trivial
  | some index =>
    try simp only [bind_ok] at h
    obtain ⟨next, hn, h⟩ := bind_eq_ok h
    cases next with
    | none => cases Result.ok_injective h; trivial
    | some id =>
      try simp only [bind_ok] at h
      obtain ⟨names', hp, h⟩ := bind_eq_ok h
      obtain ⟨source, _, hr⟩ := name_next_reads ht hn
      have hs' := name_readings_push hs hp hr
      repeat' dependency_step h
      all_goals first
      | (have hi := ih _ names' found out h ht (sources ++ [source]) hs'
         cases found with
         | none => trivial
         | some result =>
           obtain ⟨tail, hr⟩ := hi
           exact ⟨source :: tail, by simpa [List.append_assoc] using hr⟩)
      | (cases Result.ok_injective h
         first | trivial | exact ⟨[source], hs'⟩)

/-- Every name in a successful fast list has its structural reading in the parsing snapshot. -/
theorem name_list_reads {before : parse.Input} {tables : RecordTables} {cursor names out}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.name_list before cursor = ok (some names, out)) :
    ∃ sources, List.Forall₂ (CNameReads before.env) names.val sources := by
  unfold parse.Input.name_list at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨found, next⟩, _, h⟩ := bind_eq_ok h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  split at h
  · cases Result.ok_injective h
    exact ⟨[], .nil⟩
  · simpa only [List.nil_append] using
      name_list_loop_reads before tables next (alloc.vec.Vec.new _) _ out h ht [] .nil

/-- A successful optional list result exposes readings at its returned vector. -/
theorem name_list_result_reads {before : parse.Input} {tables : RecordTables} {cursor result}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.name_list before cursor = ok result) :
    ∀ names, result.1 = some names → ∃ sources, List.Forall₂ (CNameReads before.env) names.val sources := by
  intro names hn
  exact name_list_reads ht (pair_result_some h hn)

/-- Every successful fast declaration has complete signature and body readings before it is queued. The original mutual package is supplied by the byte interpretation. -/
theorem fast_declaration_job_reads {before : parse.Input} {tables : RecordTables}
    {rest decl value theoremFlag len}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.fast_declaration before rest = ok (some (decl, value, theoremFlag, len))) :
    ∃ source, JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source := by
  unfold parse.Input.fast_declaration at h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, false_and] at h; done)
    | (guard_cursor_call h parse.Input.name_list
       have step := bind_eq_ok h
       clear h
       obtain ⟨result, hn, h⟩ := step
       have hnames := name_list_result_reads ht hn)
    | dependency_step h)
  all_goals
    have htype : ∃ index, parse.IndexMap.next before.exprs index = ok (some decl.ty) := by
      have he := Option.some.inj (Result.ok_injective h)
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨_, by assumption⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective h)
    simp_all only [Bool.not_eq_true]
    obtain ⟨N, _, hn⟩ := name_next_reads ht (by assumption)
    obtain ⟨T, ty, _, hty, haty⟩ := expr_next_reads ht htype.choose_spec
    obtain ⟨V, val, _, hv, hav⟩ := expr_next_reads ht (id := value) (by assumption)
    obtain ⟨params, hparams⟩ := hnames _ rfl
    first
    | exact ⟨⟨N, .theoremK, params, T, some V, [], false⟩,
        hn, hparams, ⟨ty, hty, haty⟩, ⟨val, hv, hav⟩,
        rfl, .theoremK, rfl, rfl, rfl, trivial, by
          simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag]⟩
    | exact ⟨⟨N, .definition _ "safe", params, T, some V, [], false⟩,
        hn, hparams, ⟨ty, hty, haty⟩, ⟨val, hv, hav⟩,
        rfl, .definition, rfl, rfl, rfl, rfl, by
          simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag]⟩

end
end Kernel.Proof.Reader
