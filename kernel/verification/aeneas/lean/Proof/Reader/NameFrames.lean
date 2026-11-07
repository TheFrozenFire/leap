import Proof.Reader.NameRecords
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Universe-record construction leaves the reader's name interner unchanged. -/
theorem level_record_env_frame {before after : parse.Input} {ix record result}
    (h : parse.Input.level_record before ix record = ok (result, after)) : after.env = before.env := by
  unfold parse.Input.level_record at h
  repeat' (first
    | (cases Result.ok_injective h; rfl)
    | dependency_step h)

/-- Resolving a constant's universe argument list preserves the entire reader state. -/
theorem expr_record_loop_input (before : parse.Input) : ∀ iter levels out,
    parse.Input.expr_record_loop iter before levels = ok out →
    match out with
    | .inl (after, _) => after = before
    | .inr (_, after) => after = before := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels out h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨next, rest⟩, _, h⟩ := step
  cases next with
  | none => cases Result.ok_injective h; rfl
  | some ix =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨result, _, h⟩ := step
    cases result with
    | Err error => cases Result.ok_injective h; rfl
    | Ok id =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨levels', _, h⟩ := step
      exact ih rest levels' out h

/-- Expression records preserve structural and display name arenas and both intern maps. -/
theorem expr_record_env_frame {before after : parse.Input} {ix record result}
    (h : parse.Input.expr_record before ix record = ok (result, after)) : after.env = before.env := by
  unfold parse.Input.expr_record at h
  repeat' (first
    | (cases Result.ok_injective h; rfl)
    | dependency_step h)

  all_goals
    have hf := expr_record_loop_input before _ _ _ (by assumption)
    dsimp only at hf
    cases Result.ok_injective h
    simpa only [] using congrArg parse.Input.env hf

/-- Every universe-record result preserves canonical name handles. -/
theorem level_record_names_coherent {before after : parse.Input} {ix record result}
    (hw : NamesCoherent before.env)
    (h : parse.Input.level_record before ix record = ok (result, after)) : NamesCoherent after.env :=
  level_record_env_frame h ▸ hw

/-- Every expression-record result preserves canonical name handles. -/
theorem expr_record_names_coherent {before after : parse.Input} {ix record result}
    (hw : NamesCoherent before.env)
    (h : parse.Input.expr_record before ix record = ok (result, after)) : NamesCoherent after.env :=
  expr_record_env_frame h ▸ hw

/-- A decoded string component has its actual UTF-8 structural reading; numeric components use the exact BigUint model. -/
def NamePartReadable : ingest.NamePart → Prop
  | .Str text => ∃ decoded, StrReads text decoded
  | .Num _ => True

/-- Every returning successful name record retains name coherence, independently of source-index freshness. -/
theorem name_record_names_coherent {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {part : ingest.NamePart}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (hp : NamePartReadable part)
    (h : parse.Input.name_record before ix arg part = ok (.Ok (), after)) :
    NamesCoherent after.env := by
  unfold parse.Input.name_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok parent =>
      have harg : ∃ n, IndexValue arg n := by
        cases arg with
        | Small n => exact ⟨n.val, .small⟩
        | Big n => exact ⟨n.val, .big rfl⟩
      obtain ⟨argIndex, hv⟩ := harg
      obtain ⟨source, _, parentName, hparent, _⟩ := name_index_reads ht hv hlookup
      cases part with
      | Str text =>
        obtain ⟨decoded, hs⟩ := hp
        obtain ⟨⟨id, environment⟩, hi, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (str_name_spec hw hparent hs hi).1
      | Num value =>
        obtain ⟨⟨id, environment⟩, hi, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (num_name_spec hw hparent rfl hi).1

/-- The decoded term dispatcher preserves the name interner on every successful name, universe and expression record. -/
theorem commit_term_names_coherent {before after : parse.Input} {tables : RecordTables}
    {record : ingest.Record} {value : Option json.Value}
    (ht : RecordTablesRead before tables) (hw : NamesCoherent before.env)
    (hp : ∀ ix arg part, record = .Name ix arg part → NamePartReadable part)
    (h : parse.Input.commit_term before record = ok (.Ok value, after)) :
    NamesCoherent after.env := by
  cases record with
  | Name ix arg part =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, hn, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases success
      cases Result.ok_injective h
      exact name_record_names_coherent ht hw (hp _ _ _ rfl) hn
  | Level ix level =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, hl, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases Result.ok_injective h
      exact level_record_names_coherent hw hl
  | Expr ix expr =>
    unfold parse.Input.commit_term at h
    obtain ⟨⟨result, state⟩, he, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok success =>
      cases Result.ok_injective h
      exact expr_record_names_coherent hw he
  | Other v =>
    cases Result.ok_injective h
    exact hw

end
end Kernel.Proof.Reader
