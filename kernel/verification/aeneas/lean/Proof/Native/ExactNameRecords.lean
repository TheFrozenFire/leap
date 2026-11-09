import Proof.Native.ExactTables

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A resolved name insertion preserves every exact fixed source-table
binding through structural name-arena growth. -/
theorem exact_name_insert {before : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {e : env.Environment} {id : U32}
    {map : parse.IndexMap} {n : ConLeche.Name}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.names index = some n) (he : ArenaExtends before.env.name_keys e.name_keys)
    (hr : CNameReads e id n) (hm : parse.IndexMap.insert before.names ix id = ok map) :
    ExactTablesRead {before with env := e, names := map} tables :=
  (ht.mono (after := {before with env := e}) ⟨.refl _, .refl _, he⟩ rfl rfl rfl).add_name hv hs hr hm

/-- A decoded string-name record uses its resolved prefix and exact UTF-8 component, preserving complete table coverage and canonical handles. -/
theorem exact_str_record {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {part : Str} {text : String}
    {source : ConLeche.Name}
    (ht : ExactTablesRead before tables) (hw : NamesCoherent before.env)
    (hv : IndexValue ix index) (hf : tables.names index = some (.str source text))
    (ha : IndexValue arg argIndex) (hs : tables.names argIndex = some source)
    (hp : StrReads part text)
    (h : parse.Input.name_record before ix arg (.Str part) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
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
      obtain ⟨parentName, hparent, rfl⟩ := ht.name_index ha hs hlookup
      have step := bind_eq_ok h
      clear h
      obtain ⟨⟨id, e⟩, hbuild, h⟩ := step
      have hb := str_name_spec hw hparent hp hbuild
      have step := bind_eq_ok h
      clear h
      obtain ⟨map, hmap, h⟩ := step
      cases Result.ok_injective h
      exact ⟨exact_name_insert ht hv hf hb.2.1 ⟨_, hb.2.2, rfl⟩ hmap, hb.1, hb.2.1⟩

/-- A decoded numeric-name record preserves its arbitrary-size component and complete source-table coverage. -/
theorem exact_num_record {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex k : Nat} {number : num_bigint.biguint.BigUint}
    {source : ConLeche.Name}
    (ht : ExactTablesRead before tables) (hw : NamesCoherent before.env)
    (hv : IndexValue ix index) (hf : tables.names index = some (.num source k))
    (ha : IndexValue arg argIndex) (hs : tables.names argIndex = some source)
    (hp : NatReads number k)
    (h : parse.Input.name_record before ix arg (.Num number) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧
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
      obtain ⟨parentName, hparent, rfl⟩ := ht.name_index ha hs hlookup
      have step := bind_eq_ok h
      clear h
      obtain ⟨⟨id, e⟩, hbuild, h⟩ := step
      have hb := num_name_spec hw hparent hp hbuild
      have step := bind_eq_ok h
      clear h
      obtain ⟨map, hmap, h⟩ := step
      cases Result.ok_injective h
      exact ⟨exact_name_insert ht hv hf hb.2.1 ⟨_, hb.2.2, rfl⟩ hmap, hb.1, hb.2.1⟩


end
end Kernel.Proof.Native
