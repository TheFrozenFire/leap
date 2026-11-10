import Proof.Reader.TableUpdates
import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A decoded universe record resolves each argument against the preceding source tables. -/
inductive LevelRecordReads (tables : RecordTables) : ingest.LevelRecord → ConLeche.Level → Prop
  | succ {ix index u} : IndexValue ix index → tables.levels index = some u →
      LevelRecordReads tables (.Succ ix) (.succ u)
  | param {ix index n} : IndexValue ix index → tables.names index = some n →
      LevelRecordReads tables (.Param ix) (.param n)
  | max {a b ai bi u v} : IndexValue a ai → IndexValue b bi →
      tables.levels ai = some u → tables.levels bi = some v →
      LevelRecordReads tables (.Max a b) (.max u v)
  | imax {a b ai bi u v} : IndexValue a ai → IndexValue b bi →
      tables.levels ai = some u → tables.levels bi = some v →
      LevelRecordReads tables (.IMax a b) (.imax u v)

private theorem level_lookup_source {before tables ix index source id}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.levels index = some source)
    (h : parse.Input.level_index before ix = ok (.Ok id)) :
    ∃ value, LevelReads before.env.name_keys before.t.u.levels id value ∧ LevelsAgree source value := by
  obtain ⟨u, value, hu, hr, ha⟩ := level_index_reads ht hv h
  have he : u = source := Option.some.inj (hu.symm.trans hs)
  subst u
  exact ⟨value, hr, ha⟩

private theorem name_lookup_source {before tables ix index source id}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.names index = some source)
    (h : parse.Input.name_index before ix = ok (.Ok id)) : CNameReads before.env id source := by
  obtain ⟨n, hn, hr⟩ := name_index_reads ht hv h
  have he : n = source := Option.some.inj (hn.symm.trans hs)
  simpa [he] using hr

private theorem level_insert_tables {before : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {source value : ConLeche.Level}
    {t : term.Terms} {id : U32} {map : parse.IndexMap}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.levels index = none) (he : ReadingExtends before.t t before.env before.env)
    (hr : LevelReads before.env.name_keys t.u.levels id value) (ha : LevelsAgree source value)
    (hmap : parse.IndexMap.insert before.levels ix id = ok map) :
    RecordTablesRead { before with t, levels := map }
      { tables with levels := fun k => if k = index then some source else tables.levels k } := by
  have habsent : indexLookup before.levels ix = none := by
    cases hg : indexLookup before.levels ix with
    | none => rfl
    | some handle =>
      have hi : IndexResolves before.levels index handle :=
        ⟨ix, hv, by simp [index_get_eq, hg]⟩
      obtain ⟨u, _, hu, _⟩ := ht.levelCoverage _ _ hi
      simp [hf] at hu
  have hbase := tables_read_mono (after := { before with t }) ht he rfl rfl rfl
  exact tables_read_add_level hbase hf (index_insert_adds hv habsent hmap) hr ha

/-- Every successful decoded successor record extends the source tables and retains complete coverage, including normalized argument universes. -/
theorem succ_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index)
    (hf : tables.levels index = none) (ha : IndexValue arg argIndex)
    (hs : tables.levels argIndex = some source)
    (h : parse.Input.level_record before ix (.Succ arg) = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with levels := fun k => if k = index then some (.succ source) else tables.levels k } ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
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
      obtain ⟨value, hread, hagree⟩ := level_lookup_source ht ha hs hlookup
      obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold term.Terms.succ at hbuild
      obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
      cases Result.ok_injective hbuild
      obtain ⟨hext, hlevel⟩ := Levels.succ_spec hw.storage hread hu
      constructor
      · apply level_insert_tables (t := { before.t with u := universes })
          ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel _ hmap
        intro φ
        simp [ConLeche.Level.eval, hagree φ]
      · exact Levels.level_wf hw (.succ hread) hu

/-- A successful parameter record uses the resolved structural name and preserves complete coverage. -/
theorem param_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index)
    (hf : tables.levels index = none) (ha : IndexValue arg argIndex)
    (hs : tables.names argIndex = some source)
    (h : parse.Input.level_record before ix (.Param arg) = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with levels := fun k => if k = index then some (.param source) else tables.levels k } ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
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
      obtain ⟨lname, hread, rfl⟩ := name_lookup_source ht ha hs hlookup
      obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold term.Terms.level at hbuild
      obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
      cases Result.ok_injective hbuild
      obtain ⟨hext, hlevel⟩ := Levels.level_spec hw.storage (.param hread) hu
      exact ⟨level_insert_tables (t := { before.t with u := universes })
        ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel (fun _ => rfl) hmap,
        Levels.level_wf hw (.param hread) hu⟩

/-- Maximum records preserve the original constructor's value under every universe valuation, including simplifying branches. -/
theorem max_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix a b : ingest.Index} {index ai bi : Nat} {sourceA sourceB : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = none)
    (ha : IndexValue a ai) (hb : IndexValue b bi)
    (hsA : tables.levels ai = some sourceA) (hsB : tables.levels bi = some sourceB)
    (h : parse.Input.level_record before ix (.Max a b) = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with levels := fun k => if k = index then some (.max sourceA sourceB) else tables.levels k } ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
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
        obtain ⟨valueA, hreadA, hagreeA⟩ := level_lookup_source ht ha hsA hlookupA
        obtain ⟨valueB, hreadB, hagreeB⟩ := level_lookup_source ht hb hsB hlookupB
        obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
        obtain ⟨map, hmap, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.max at hbuild
        obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
        cases Result.ok_injective hbuild
        obtain ⟨hwAfter, hext, value, hlevel, hagree⟩ := Levels.max_spec hw hreadA hreadB hu
        constructor
        · apply level_insert_tables (t := { before.t with u := universes })
            ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel _ hmap
          intro φ
          rw [hagree φ]
          simp [ConLeche.Level.eval, hagreeA φ, hagreeB φ]
        · exact hwAfter

/-- Impredicative maximum records preserve both the zero branch and the original source value. -/
theorem imax_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix a b : ingest.Index} {index ai bi : Nat} {sourceA sourceB : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = none)
    (ha : IndexValue a ai) (hb : IndexValue b bi)
    (hsA : tables.levels ai = some sourceA) (hsB : tables.levels bi = some sourceB)
    (h : parse.Input.level_record before ix (.IMax a b) = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with levels := fun k => if k = index then some (.imax sourceA sourceB) else tables.levels k } ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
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
        obtain ⟨valueA, hreadA, hagreeA⟩ := level_lookup_source ht ha hsA hlookupA
        obtain ⟨valueB, hreadB, hagreeB⟩ := level_lookup_source ht hb hsB hlookupB
        obtain ⟨⟨level, terms⟩, hbuild, h⟩ := bind_eq_ok h
        obtain ⟨map, hmap, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.imax at hbuild
        obtain ⟨⟨level', universes⟩, hu, hbuild⟩ := bind_eq_ok hbuild
        cases Result.ok_injective hbuild
        obtain ⟨hwAfter, hext, value, hlevel, hagree⟩ := Levels.imax_spec hw hreadA hreadB hu
        constructor
        · apply level_insert_tables (t := { before.t with u := universes })
            ht hv hf ⟨.refl _, hext, .refl _⟩ hlevel _ hmap
          intro φ
          rw [hagree φ]
          simp [ConLeche.Level.eval, hagreeA φ, hagreeB φ]
        · exact hwAfter

/-- Every successful decoded universe constructor extends the record-order source table with complete coverage and leaves existing entries unchanged. -/
theorem level_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {record : ingest.LevelRecord} {source : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = none)
    (hr : LevelRecordReads tables record source)
    (h : parse.Input.level_record before ix record = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with levels := fun k => if k = index then some source else tables.levels k } ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
  cases hr with
  | succ ha hs => exact succ_record_tables ht hw hv hf ha hs h
  | param ha hs => exact param_record_tables ht hw hv hf ha hs h
  | max ha hb hsA hsB => exact max_record_tables ht hw hv hf ha hb hsA hsB h
  | imax ha hb hsA hsB => exact imax_record_tables ht hw hv hf ha hb hsA hsB h

end

end Kernel.Proof.Reader
