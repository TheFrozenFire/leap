import Proof.Reader.NameAllocation
import Proof.Reader.TableUpdates

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 1000000

private theorem name_record_insert {before : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {e : env.Environment} {id : U32}
    {map : parse.IndexMap} {n : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.names index = none) (he : ArenaExtends before.env.name_keys e.name_keys)
    (hr : CNameReads e id n) (hm : parse.IndexMap.insert before.names ix id = ok map) :
    RecordTablesRead {before with env := e, names := map}
      {tables with names := fun k => if k = index then some n else tables.names k} := by
  have ha : indexLookup before.names ix = none := by
    cases hg : indexLookup before.names ix with
    | none => rfl
    | some handle =>
      obtain ⟨_, hs, _⟩ := ht.nameCoverage index handle
        ⟨ix, hv, by simp [index_get_eq, hg]⟩
      simp [hf] at hs
  have hbase := tables_read_mono (after := {before with env := e}) ht
    ⟨.refl _, .refl _, he⟩ rfl rfl rfl
  exact tables_read_add_name hbase hf (index_insert_adds hv ha hm) hr

/-- A decoded string-name record uses its resolved prefix and exact UTF-8 component, preserving complete table coverage and canonical handles. -/
theorem str_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {part : Str} {text : String}
    {source : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (hv : IndexValue ix index) (hf : tables.names index = none)
    (ha : IndexValue arg argIndex) (hs : tables.names argIndex = some source)
    (hp : StrReads part text)
    (h : parse.Input.name_record before ix arg (.Str part) = ok (.Ok (), after)) :
    RecordTablesRead after
      {tables with names := fun k => if k = index then some (.str source text) else tables.names k} ∧
      NamesCoherent after.env ∧ ArenaExtends before.env.name_keys after.env.name_keys := by
  unfold parse.Input.name_record at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨duplicate, _, h⟩ := step
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨result, hlookup, h⟩ := step
    cases result with
    | Err error => simp at h
    | Ok parent =>
      obtain ⟨n, hn, hr⟩ := name_index_reads ht ha hlookup
      have he : n = source := Option.some.inj (hn.symm.trans hs)
      subst n
      obtain ⟨parentName, hparent, rfl⟩ := hr
      have step := bind_eq_ok h
      clear h
      obtain ⟨⟨id, e⟩, hbuild, h⟩ := step
      have hb := str_name_spec hw hparent hp hbuild
      have step := bind_eq_ok h
      clear h
      obtain ⟨map, hmap, h⟩ := step
      cases Result.ok_injective h
      exact ⟨name_record_insert ht hv hf hb.2.1 ⟨_, hb.2.2, rfl⟩ hmap, hb.1, hb.2.1⟩

/-- A decoded numeric-name record preserves its arbitrary-size component and complete source-table coverage. -/
theorem num_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex k : Nat} {number : num_bigint.biguint.BigUint}
    {source : ConLeche.Name}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (hv : IndexValue ix index) (hf : tables.names index = none)
    (ha : IndexValue arg argIndex) (hs : tables.names argIndex = some source)
    (hp : NatReads number k)
    (h : parse.Input.name_record before ix arg (.Num number) = ok (.Ok (), after)) :
    RecordTablesRead after
      {tables with names := fun j => if j = index then some (.num source k) else tables.names j} ∧
      NamesCoherent after.env ∧ ArenaExtends before.env.name_keys after.env.name_keys := by
  unfold parse.Input.name_record at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨duplicate, _, h⟩ := step
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨result, hlookup, h⟩ := step
    cases result with
    | Err error => simp at h
    | Ok parent =>
      obtain ⟨n, hn, hr⟩ := name_index_reads ht ha hlookup
      have he : n = source := Option.some.inj (hn.symm.trans hs)
      subst n
      obtain ⟨parentName, hparent, rfl⟩ := hr
      have step := bind_eq_ok h
      clear h
      obtain ⟨⟨id, e⟩, hbuild, h⟩ := step
      have hb := num_name_spec hw hparent hp hbuild
      have step := bind_eq_ok h
      clear h
      obtain ⟨map, hmap, h⟩ := step
      cases Result.ok_injective h
      exact ⟨name_record_insert ht hv hf hb.2.1 ⟨_, hb.2.2, rfl⟩ hmap, hb.1, hb.2.1⟩

/-- Structural name-arena growth preserves the universe store's valid readings. -/
theorem universes_wf_names_mono {names names' : verified_arena.Arena env.NameKey}
    {u : term.Universes} (hw : Levels.UniversesWF names u)
    (he : ArenaExtends names names') : Levels.UniversesWF names' u := by
  refine ⟨hw.zero, hw.earlier, ?_, hw.storage⟩
  intro id node hg
  obtain ⟨v, hr⟩ := hw.reads id node hg
  exact ⟨v, hr.mono he (.refl _)⟩

end
end Kernel.Proof.Reader
