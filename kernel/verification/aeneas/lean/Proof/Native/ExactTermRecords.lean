import Proof.Native.LoaderRefinement
import Proof.Reader.NameFrames

open Aeneas Aeneas.Std Result Proof.Fixpoint ConLeche
namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A fixed decoded term record resolves all source indices in the complete
immutable source tables. Universe records certify the absence of structural
simplification, so the resulting reading retains the exact source syntax. -/
inductive ExactTermRecord (tables : RecordTables) : ingest.Record → Prop where
  | str {ix arg index argIndex part text source} :
      IndexValue ix index → tables.names index = some (.str source text) →
      IndexValue arg argIndex → tables.names argIndex = some source → StrReads part text →
      ExactTermRecord tables (.Name ix arg (.Str part))
  | num {ix arg index argIndex number k source} :
      IndexValue ix index → tables.names index = some (.num source k) →
      IndexValue arg argIndex → tables.names argIndex = some source → NatReads number k →
      ExactTermRecord tables (.Name ix arg (.Num number))
  | succ {ix arg index argIndex source} :
      IndexValue ix index → tables.levels index = some (.succ source) →
      IndexValue arg argIndex → tables.levels argIndex = some source →
      ExactTermRecord tables (.Level ix (.Succ arg))
  | param {ix arg index argIndex source} :
      IndexValue ix index → tables.levels index = some (.param source) →
      IndexValue arg argIndex → tables.names argIndex = some source →
      ExactTermRecord tables (.Level ix (.Param arg))
  | max {ix a b index ai bi u v} :
      IndexValue ix index → tables.levels index = some (.max u v) →
      IndexValue a ai → IndexValue b bi → tables.levels ai = some u → tables.levels bi = some v →
      u ≠ .zero → v ≠ .zero → u ≠ v →
      ExactTermRecord tables (.Level ix (.Max a b))
  | imax {ix a b index ai bi u v} :
      IndexValue ix index → tables.levels index = some (.imax u v) →
      IndexValue a ai → IndexValue b bi → tables.levels ai = some u → tables.levels bi = some v →
      u ≠ .zero → v ≠ .zero → u ≠ v → v.eval (fun _ => 0) = 0 →
      ExactTermRecord tables (.Level ix (.IMax a b))
  | expr {ix index record source} :
      IndexValue ix index → tables.exprs index = some source → DecodedExprReads tables record source →
      ExactTermRecord tables (.Expr ix record)

/-- Name records retain the entire term store. -/
theorem name_record_terms_frame {before after : parse.Input} {ix arg part result}
    (h : parse.Input.name_record before ix arg part = ok (result, after)) : after.t = before.t := by
  unfold parse.Input.name_record at h
  repeat' (first
    | (cases Result.ok_injective h; rfl)
    | dependency_step h)

/-- Every successful exact term record extends all arena readings, preserves
canonical names and universe well-formedness, and commits no declaration. -/
theorem ExactTermRecord.commit {tables record} (hr : ExactTermRecord tables record)
    {before after : parse.Input} {value}
    (ht : ExactTablesRead before tables) (hw : NamesCoherent before.env)
    (hu : Levels.UniversesWF before.env.name_keys before.t.u)
    (h : parse.Input.commit_term before record = ok (.Ok value, after)) :
    value = none ∧ ExactTablesRead after tables ∧ NamesCoherent after.env ∧
      Levels.UniversesWF after.env.name_keys after.t.u ∧
      ReadingExtends before.t after.t before.env after.env := by
  cases hr with
  | str hv hf ha hs hp =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hw, he⟩ := exact_str_record ht hw hv hf ha hs hp hc
      have hf := name_record_terms_frame hc
      exact ⟨ht, hw, by rw [hf]; exact universes_wf_names_mono hu he,
        ⟨by rw [hf]; exact .refl _, by rw [hf]; exact .refl _, he⟩⟩
  | num hv hf ha hs hp =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hw, he⟩ := exact_num_record ht hw hv hf ha hs hp hc
      have hf := name_record_terms_frame hc
      exact ⟨ht, hw, by rw [hf]; exact universes_wf_names_mono hu he,
        ⟨by rw [hf]; exact .refl _, by rw [hf]; exact .refl _, he⟩⟩
  | succ hv hf ha hs =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hu, he⟩ := exact_succ_record ht hu hv hf ha hs hc
      exact ⟨ht, level_record_names_coherent hw hc, hu, he⟩
  | param hv hf ha hs =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hu, he⟩ := exact_param_record ht hu hv hf ha hs hc
      exact ⟨ht, level_record_names_coherent hw hc, hu, he⟩
  | max hv hf ha hb hsA hsB hA hB hn =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hu, he⟩ := exact_max_record ht hu hv hf ha hb hsA hsB hA hB hn hc
      exact ⟨ht, level_record_names_coherent hw hc, hu, he⟩
  | imax hv hf ha hb hsA hsB hA hB hn hz =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, hu, he⟩ := exact_imax_record ht hu hv hf ha hb hsA hsB hA hB hn hz hc
      exact ⟨ht, level_record_names_coherent hw hc, hu, he⟩
  | expr hv hf hr =>
    simp only [parse.Input.commit_term] at h
    obtain ⟨⟨status, next⟩, hc, h⟩ := bind_eq_ok h
    cases status with
    | Err error => simp at h
    | Ok unit =>
      cases unit
      cases Result.ok_injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨ht, he, hu'⟩ := exact_expr_record ht hv hf hr hc
      have hn := expr_record_env_frame hc
      exact ⟨ht, hn ▸ hw, by rw [hn, hu']; exact hu, he⟩

/-- A kernel-checked decode and exact term certificate refine a loader record
without evaluating its symbolic arena handles, hashes or Arc ownership. -/
theorem exact_term_record_refinement {tables line record doc}
    (decoded : ingest.decode FixedData.document line = ok (.Ok record, doc))
    (hr : ExactTermRecord tables record) : FixedRecordRefinement tables line ⟨[], []⟩ := by
  intro before after next constants groups ht h
  unfold native.Reference.record at h
  simp only [decoded, bind_ok] at h
  obtain ⟨⟨status, input⟩, hc, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp [core.result.Result.expect] at h
  | Ok value =>
    obtain ⟨rfl, hs, hw, hu, he⟩ := hr.commit ht.tablesRead ht.coherent ht.universes hc
    dsimp! only at h
    simp only [core.result.Result.expect, bind_ok] at h
    cases Result.ok_injective h
    exact ht.term hs hw hu he rfl rfl

end
end Kernel.Proof.Native
