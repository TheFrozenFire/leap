import Proof.Reader.FieldSource
import Proof.Reader.TableLookups
import Proof.Reader.JsonArrays

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Successful JSON name lookup retains the source index and structural name at the returned handle. -/
theorem name_source {before tables value source id}
    (tablesRead : RecordTablesRead before tables) (reading : JsonValueReads value source)
    (called : parse.Input.name before value = ok (.Ok id)) :
    ∃ nm, source.nat.bind tables.names = some nm ∧ CNameReads before.env id nm := by
  unfold parse.Input.name at called
  repeat' first
    | simp only [core.option.OptionShared0T.copied, core.option.Option.ok_or_else, bind_ok] at called
    | dependency_step called
  all_goals cases Result.ok_injective called
  obtain ⟨number, natural, indexRead⟩ := index_reads reading (by assumption)
  obtain ⟨nm, nameAt, nameRead⟩ := tablesRead.nameCoverage number id ⟨_, indexRead, by assumption⟩
  exact ⟨nm, by rw [natural]; exact nameAt, nameRead⟩

/-- Successful JSON expression lookup retains the entire original source expression. -/
theorem expr_source {before tables value source id}
    (tablesRead : RecordTablesRead before tables) (reading : JsonValueReads value source)
    (called : parse.Input.expr before value = ok (.Ok id)) :
    ∃ original expression, source.nat.bind tables.exprs = some original ∧
      ExprReads before.t before.env noLocals id expression ∧ SyntaxAgrees original expression := by
  unfold parse.Input.expr at called
  repeat' first
    | simp only [core.option.OptionShared0T.copied, core.option.Option.ok_or_else, bind_ok] at called
    | dependency_step called
  all_goals cases Result.ok_injective called
  obtain ⟨number, natural, indexRead⟩ := index_reads reading (by assumption)
  obtain ⟨original, expression, sourceAt, expressionRead⟩ := tablesRead.exprCoverage number id ⟨_, indexRead, by assumption⟩
  exact ⟨original, expression, by rw [natural]; exact sourceAt, expressionRead⟩

/-- A name-array scan preserves source order and every accumulated structural name, or returns an actual reader error. -/
def NamesArraySource (before : parse.Input) (tables : RecordTables) (raw : List RecordJson)
    (accumSources : List ConLeche.Name) :
    Sum (alloc.vec.Vec U32 × json.Elements) (core.result.Result (alloc.vec.Vec U32) error_ast.Error) → Prop
  | .inl (names, _) => ∃ sources,
      raw.mapM (fun source : RecordJson => source.nat.bind tables.names) = some sources ∧
      List.Forall₂ (CNameReads before.env) names.val (accumSources ++ sources)
  | .inr result => ∃ error, result = .Err error

/-- The generated declaration-name loop resolves every original JSON array element in order. -/
theorem names_loop_source (before : parse.Input) (tables : RecordTables)
    (tablesRead : RecordTablesRead before tables) :
    ∀ iter names out raw accumSources,
      parse.Input.impl.names_loop iter before names = ok out → ElementsRead iter raw →
      List.Forall₂ (CNameReads before.env) names.val accumSources → NamesArraySource before tables raw accumSources out := by
  partial_induct parse.Input.impl.names_loop
  intro loop ih iter names out raw accumSources called remaining prefixRead
  dsimp only at called
  obtain ⟨⟨item, next⟩, stepped, called⟩ := bind_eq_ok called
  have step := elements_next_reads remaining
  rw [stepped, spec_ok] at step
  cases raw with
  | nil =>
    cases item with
    | some child => exact step.2.elim
    | none =>
      cases Result.ok_injective called
      exact ⟨[], rfl, by simpa using prefixRead⟩
  | cons source rest =>
    cases item with
    | none => exact step.2.elim
    | some child =>
      obtain ⟨result, looked, called⟩ := bind_eq_ok called
      cases result with
      | Err error => cases Result.ok_injective called; exact ⟨error, rfl⟩
      | Ok id =>
        obtain ⟨nm, sourceAt, nameRead⟩ := name_source tablesRead step.2 looked
        obtain ⟨nextNames, pushed, called⟩ := bind_eq_ok called
        have nextRead : List.Forall₂ (CNameReads before.env) nextNames.val (accumSources ++ [nm]) := by
          rw [Levels.vec_push_val pushed]
          exact List.rel_append prefixRead (.cons nameRead .nil)
        have scanRead := ih next nextNames out rest (accumSources ++ [nm]) called step.1 nextRead
        cases out with
        | inr error => exact scanRead
        | inl pair =>
          obtain ⟨sources, resolved, readings⟩ := scanRead
          refine ⟨nm :: sources, ?_, ?_⟩
          · simp only [List.mapM_cons]
            change (source.nat.bind tables.names).bind (fun n =>
              (rest.mapM (fun source : RecordJson => source.nat.bind tables.names)).bind (fun ns => some (n :: ns))) = _
            rw [sourceAt, resolved]
            rfl
          · simpa only [List.append_assoc, List.singleton_append] using readings

/-- Successful declaration-name array parsing retains every source name and its actual returned handle. -/
theorem names_source {before tables value source names}
    (tablesRead : RecordTablesRead before tables) (reading : JsonValueReads value source)
    (called : parse.Input.impl.names before value = ok (.Ok names)) :
    ∃ raw sources, source = .array raw ∧
      raw.mapM (fun source : RecordJson => source.nat.bind tables.names) = some sources ∧
      List.Forall₂ (CNameReads before.env) names.val sources := by
  unfold parse.Input.impl.names at called
  obtain ⟨result, accessed, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok iter =>
    obtain ⟨raw, sourceEq, elementsRead⟩ := elements_source reading accessed
    obtain ⟨out, scanned, called⟩ := bind_eq_ok called
    have scanRead := names_loop_source before tables tablesRead _ _ _ raw [] scanned elementsRead .nil
    cases out with
    | inl pair =>
      cases Result.ok_injective called
      obtain ⟨sources, resolved, readings⟩ := scanRead
      exact ⟨raw, sources, sourceEq, resolved, by simpa only [List.nil_append] using readings⟩
    | inr result =>
      cases Result.ok_injective called
      obtain ⟨_, impossible⟩ := scanRead
      cases impossible

end
end Kernel.Proof.Reader
