import Proof.Reader.GeneralIndexUpdates
import Proof.Terms.Reading

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

/-- Extending the arenas preserves every source entry and complete generated-handle coverage when the export maps are unchanged. -/
theorem tables_read_mono {before after : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) (he : ReadingExtends before.t after.t before.env after.env)
    (hn : after.names = before.names) (hl : after.levels = before.levels)
    (hx : after.exprs = before.exprs) : RecordTablesRead after tables := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro index value
    constructor
    · intro hv
      obtain ⟨id, hi, hr⟩ := (ht.names _ _).mp hv
      exact ⟨id, by simpa [hn] using hi, hr.mono he⟩
    · rintro ⟨id, hi, hr⟩
      obtain ⟨source, hs, hsource⟩ := ht.nameCoverage _ _ (by simpa [hn] using hi)
      have hv := (hsource.mono he).functional hr
      simpa [hv] using hs
  · intro index source hs
    obtain ⟨id, value, hi, hr, ha⟩ := ht.levels _ _ hs
    exact ⟨id, value, by simpa [hl] using hi, hr.mono he.names he.levels, ha⟩
  · intro index source hs
    obtain ⟨id, value, hi, hr, ha⟩ := ht.exprs _ _ hs
    exact ⟨id, value, by simpa [hx] using hi, hr.mono he, ha⟩
  · intro index id hi
    obtain ⟨source, value, hs, hr, ha⟩ := ht.levelCoverage _ _ (by simpa [hl] using hi)
    exact ⟨source, value, hs, hr.mono he.names he.levels, ha⟩
  · intro index id hi
    obtain ⟨source, value, hs, hr, ha⟩ := ht.exprCoverage _ _ (by simpa [hx] using hi)
    exact ⟨source, value, hs, hr.mono he, ha⟩
  · intro index id hi
    obtain ⟨source, hs, hr⟩ := ht.nameCoverage _ _ (by simpa [hn] using hi)
    exact ⟨source, hs, hr.mono he⟩

/-- Adding a resolved name preserves the other tables and establishes complete coverage of the new name binding. -/
theorem tables_read_add_name {before : parse.Input} {tables : RecordTables}
    {map : parse.IndexMap} {index : Nat} {id : U32} {value : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hf : tables.names index = none)
    (hm : IndexAdds before.names map index id) (hr : CNameReads before.env id value) :
    RecordTablesRead { before with names := map }
      { tables with names := fun k => if k = index then some value else tables.names k } := by
  have coverage : ∀ k handle, IndexResolves map k handle →
      ∃ source, (if k = index then some value else tables.names k) = some source ∧
        CNameReads before.env handle source := by
    intro k handle hi
    rcases (hm _ _).mp hi with ⟨rfl, rfl⟩ | hi
    · exact ⟨value, by simp, hr⟩
    · obtain ⟨source, hs, hread⟩ := ht.nameCoverage _ _ hi
      have hne : k ≠ index := by intro he; subst k; simp [hf] at hs
      exact ⟨source, by simpa [hne] using hs, hread⟩
  refine ⟨?_, ht.levels, ht.exprs, ht.levelCoverage, ht.exprCoverage, coverage⟩
  intro k source
  constructor
  · intro hs
    change (if k = index then some value else tables.names k) = some source at hs
    by_cases he : k = index
    · subst k
      simp only [↓reduceIte, Option.some.injEq] at hs
      subst source
      exact ⟨id, (hm _ _).mpr (.inl ⟨rfl, rfl⟩), hr⟩
    · obtain ⟨handle, hi, hread⟩ := (ht.names _ _).mp (by simpa [he] using hs)
      exact ⟨handle, (hm _ _).mpr (.inr hi), hread⟩
  · rintro ⟨handle, hi, hread⟩
    obtain ⟨value', hs, hvalue⟩ := coverage _ _ hi
    have hv := hvalue.functional hread
    simpa [hv] using hs

/-- Adding a universe preserves normalization agreement and complete coverage of the new generated handle. -/
theorem tables_read_add_level {before : parse.Input} {tables : RecordTables}
    {map : parse.IndexMap} {index : Nat} {id : U32} {source value : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hf : tables.levels index = none)
    (hm : IndexAdds before.levels map index id)
    (hr : LevelReads before.env.name_keys before.t.u.levels id value)
    (ha : LevelsAgree source value) :
    RecordTablesRead { before with levels := map }
      { tables with levels := fun k => if k = index then some source else tables.levels k } := by
  refine ⟨ht.names, ?_, ht.exprs, ?_, ht.exprCoverage, ht.nameCoverage⟩
  · intro k u hu
    change (if k = index then some source else tables.levels k) = some u at hu
    by_cases he : k = index
    · subst k
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst u
      exact ⟨id, value, (hm _ _).mpr (.inl ⟨rfl, rfl⟩), hr, ha⟩
    · obtain ⟨handle, v, hi, hread, hagree⟩ := ht.levels _ _ (by simpa [he] using hu)
      exact ⟨handle, v, (hm _ _).mpr (.inr hi), hread, hagree⟩
  · intro k handle hi
    rcases (hm _ _).mp hi with ⟨rfl, rfl⟩ | hi
    · exact ⟨source, value, by simp, hr, ha⟩
    · obtain ⟨u, v, hu, hread, hagree⟩ := ht.levelCoverage _ _ hi
      have hne : k ≠ index := by intro he; subst k; simp [hf] at hu
      exact ⟨u, v, by simpa [hne] using hu, hread, hagree⟩

/-- Adding an expression preserves its source syntax up to universe normalization and covers its actual arena handle. -/
theorem tables_read_add_expr {before : parse.Input} {tables : RecordTables}
    {map : parse.IndexMap} {index : Nat} {id : U32} {source value : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (hf : tables.exprs index = none)
    (hm : IndexAdds before.exprs map index id)
    (hr : ExprReads before.t before.env noLocals id value) (ha : SyntaxAgrees source value) :
    RecordTablesRead { before with exprs := map }
      { tables with exprs := fun k => if k = index then some source else tables.exprs k } := by
  refine ⟨ht.names, ht.levels, ?_, ht.levelCoverage, ?_, ht.nameCoverage⟩
  · intro k expr hexpr
    change (if k = index then some source else tables.exprs k) = some expr at hexpr
    by_cases he : k = index
    · subst k
      simp only [↓reduceIte, Option.some.injEq] at hexpr
      subst expr
      exact ⟨id, value, (hm _ _).mpr (.inl ⟨rfl, rfl⟩), hr, ha⟩
    · obtain ⟨handle, v, hi, hread, hagree⟩ := ht.exprs _ _ (by simpa [he] using hexpr)
      exact ⟨handle, v, (hm _ _).mpr (.inr hi), hread, hagree⟩
  · intro k handle hi
    rcases (hm _ _).mp hi with ⟨rfl, rfl⟩ | hi
    · exact ⟨source, value, by simp, hr, ha⟩
    · obtain ⟨expr, v, hexpr, hread, hagree⟩ := ht.exprCoverage _ _ hi
      have hne : k ≠ index := by intro he; subst k; simp [hf] at hexpr
      exact ⟨expr, v, by simpa [hne] using hexpr, hread, hagree⟩

end

end Kernel.Proof.Reader
