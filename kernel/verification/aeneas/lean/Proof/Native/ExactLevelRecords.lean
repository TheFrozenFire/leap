import Proof.Native.ExactTables
import Proof.Native.ExactUniverses
import Proof.Reader.LevelRecords

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Installing a source universe after arena growth preserves the exact
immutable source tables. -/
theorem exact_level_insert {before : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {source : ConLeche.Level}
    {t : term.Terms} {id : U32} {map : parse.IndexMap}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.levels index = some source)
    (he : ReadingExtends before.t t before.env before.env)
    (hr : LevelReads before.env.name_keys t.u.levels id source)
    (hm : parse.IndexMap.insert before.levels ix id = ok map) :
    ExactTablesRead {before with t, levels := map} tables :=
  (ht.mono (after := {before with t}) he rfl rfl rfl).add_level hv hs hr hm

/-- Every successful decoded successor record extends the source tables and retains complete coverage, including normalized argument universes. -/
theorem exact_succ_record {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Level}
    (ht : ExactTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index)
    (hf : tables.levels index = some (.succ source)) (ha : IndexValue arg argIndex)
    (hs : tables.levels argIndex = some source)
    (h : parse.Input.level_record before ix (.Succ arg) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
      Levels.UniversesWF after.env.name_keys after.t.u ∧
      ReadingExtends before.t after.t before.env after.env := by
  unfold parse.Input.level_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok id =>
      have hread := ht.level_index ha hs hlookup
      obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold term.Terms.succ at hbuild
      obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
      cases Result.ok_injective hbuild
      obtain ⟨hext, hlevel⟩ := Levels.succ_spec hread hu
      constructor
      · exact exact_level_insert ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel hmap
      · exact ⟨Levels.level_wf hw (.succ hread) hu, ⟨.refl _, hext, .refl _⟩⟩

/-- A successful parameter record uses the resolved structural name and preserves complete coverage. -/
theorem exact_param_record {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Name}
    (ht : ExactTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index)
    (hf : tables.levels index = some (.param source)) (ha : IndexValue arg argIndex)
    (hs : tables.names argIndex = some source)
    (h : parse.Input.level_record before ix (.Param arg) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
      Levels.UniversesWF after.env.name_keys after.t.u ∧
      ReadingExtends before.t after.t before.env after.env := by
  unfold parse.Input.level_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok id =>
      obtain ⟨lname, hread, rfl⟩ := ht.name_index ha hs hlookup
      obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold term.Terms.level at hbuild
      obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
      cases Result.ok_injective hbuild
      obtain ⟨hext, hlevel⟩ := Levels.level_spec (.param hread) hu
      exact ⟨exact_level_insert ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel hmap,
        ⟨Levels.level_wf hw (.param hread) hu, ⟨.refl _, hext, .refl _⟩⟩⟩

/-- Maximum records preserve the original constructor's value under every universe valuation, including simplifying branches. -/
theorem exact_max_record {before after : parse.Input} {tables : RecordTables}
    {ix a b : ingest.Index} {index ai bi : Nat} {sourceA sourceB : ConLeche.Level}
    (ht : ExactTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = some (.max sourceA sourceB))
    (ha : IndexValue a ai) (hb : IndexValue b bi)
    (hsA : tables.levels ai = some sourceA) (hsB : tables.levels bi = some sourceB)
    (hu : sourceA ≠ .zero) (hv' : sourceB ≠ .zero) (hne : sourceA ≠ sourceB)
    (h : parse.Input.level_record before ix (.Max a b) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
      Levels.UniversesWF after.env.name_keys after.t.u ∧
      ReadingExtends before.t after.t before.env after.env := by
  unfold parse.Input.level_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨resultA, hlookupA, h⟩ := bind_eq_ok h
    cases resultA with
    | Err error => simp at h
    | Ok idA =>
      obtain ⟨resultB, hlookupB, h⟩ := bind_eq_ok h
      cases resultB with
      | Err error => simp at h
      | Ok idB =>
        have hreadA := ht.level_index ha hsA hlookupA
        have hreadB := ht.level_index hb hsB hlookupB
        obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
        obtain ⟨map, hmap, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.max at hbuild
        obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
        cases Result.ok_injective hbuild
        have hwAfter := (Levels.max_spec hw hreadA hreadB hu).1
        obtain ⟨hext, hlevel⟩ := max_exact hw.zero_reads hreadA hreadB ‹sourceA ≠ .zero› hv' hne hu
        constructor
        · exact exact_level_insert ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel hmap
        · exact ⟨hwAfter, ⟨.refl _, hext, .refl _⟩⟩

/-- Impredicative maximum records preserve both the zero branch and the original source value. -/
theorem exact_imax_record {before after : parse.Input} {tables : RecordTables}
    {ix a b : ingest.Index} {index ai bi : Nat} {sourceA sourceB : ConLeche.Level}
    (ht : ExactTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = some (.imax sourceA sourceB))
    (ha : IndexValue a ai) (hb : IndexValue b bi)
    (hsA : tables.levels ai = some sourceA) (hsB : tables.levels bi = some sourceB)
    (hu : sourceA ≠ .zero) (hv' : sourceB ≠ .zero) (hne : sourceA ≠ sourceB)
    (hzero : sourceB.eval (fun _ => 0) = 0)
    (h : parse.Input.level_record before ix (.IMax a b) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
      Levels.UniversesWF after.env.name_keys after.t.u ∧
      ReadingExtends before.t after.t before.env after.env := by
  unfold parse.Input.level_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨resultA, hlookupA, h⟩ := bind_eq_ok h
    cases resultA with
    | Err error => simp at h
    | Ok idA =>
      obtain ⟨resultB, hlookupB, h⟩ := bind_eq_ok h
      cases resultB with
      | Err error => simp at h
      | Ok idB =>
        have hreadA := ht.level_index ha hsA hlookupA
        have hreadB := ht.level_index hb hsB hlookupB
        obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
        obtain ⟨map, hmap, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.imax at hbuild
        obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
        cases Result.ok_injective hbuild
        have hwAfter := (Levels.imax_spec hw hreadA hreadB hu).1
        obtain ⟨hext, hlevel⟩ := imax_exact hw.zero_reads hreadA hreadB ‹sourceA ≠ .zero› hv' hne hzero hu
        constructor
        · exact exact_level_insert ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel hmap
        · exact ⟨hwAfter, ⟨.refl _, hext, .refl _⟩⟩


end
end Kernel.Proof.Native
