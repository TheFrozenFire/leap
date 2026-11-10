import Proof.Spec.HistoryModelProperties

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- A sequence of fresh package extensions preserves each resolved prefix
constant and its chosen value at every universe assignment. -/
theorem historyFold_retains {clean values} (entries : Spec.DeclHistory)
    (initial : HistoryModelState V)
    (ready : ∀ i entry, entries[i]? = some entry → PackageStepReady clean values
      ((entries.take i).foldl (historyModelStep values) initial) entry)
    {n ci} (found : initial.image.find? n = some ci) (φ : Name → Nat) :
    (entries.foldl (historyModelStep values) initial).image.find? n = some ci ∧
      (entries.foldl (historyModelStep values) initial).cval n φ = initial.cval n φ := by
  induction entries generalizing initial with
  | nil => exact ⟨found, rfl⟩
  | cons entry rest ih =>
    have first := ready 0 entry (by simp)
    have later : ∀ i next, rest[i]? = some next → PackageStepReady clean values
        ((rest.take i).foldl (historyModelStep values) (historyModelStep values initial entry)) next := by
      intro i next atNext
      simpa only [List.take_succ_cons, List.foldl_cons] using
        ready (i + 1) next (by simpa using atNext)
    obtain ⟨lookup, value⟩ := ih _ later (first.lookups.constants n ci found)
    exact ⟨lookup, value.trans (first.retains found φ)⟩

/-- Every resolved prefix leaf retains its value in the full history fold. -/
theorem historyModel_prefix_retains {history : Spec.DeclHistory}
    (inputs : HistoryModelInputs (V := V) history) (i : Nat)
    {n ci} (found : (historyModel inputs.values (history.take i)).image.find? n = some ci)
    (φ : Name → Nat) :
    (historyModel inputs.values history).cval n φ =
      (historyModel inputs.values (history.take i)).cval n φ := by
  have suffix : ∀ j entry, (history.drop i)[j]? = some entry → PackageStepReady
      (Spec.Clean history) inputs.values
      (((history.drop i).take j).foldl (historyModelStep inputs.values)
        (historyModel inputs.values (history.take i))) entry := by
    intro j entry atEntry
    have step := inputs.packages (i + j) entry (by simpa [List.getElem?_drop] using atEntry)
    have split : history.take (i + j) = history.take i ++ (history.drop i).take j := by
      exact List.take_add
    simpa only [split, historyModel, List.foldl_append] using step
  have retained := (historyFold_retains (history.drop i)
    (historyModel inputs.values (history.take i)) suffix found φ).2
  simpa only [historyModel, ← List.foldl_append, List.take_append_drop] using retained

/-- Completion at excluded constants leaves every clean retained prefix
value intact. This connects declaration-local agreement to the public valuation. -/
theorem historyValuation_prefix {history : Spec.DeclHistory}
    (inputs : HistoryModelInputs (V := V) history) (i : Nat)
    {n ci} (found : (historyModel inputs.values (history.take i)).image.find? n = some ci)
    (clean : Spec.Clean history n) (φ : Name → Nat) :
    historyValuation inputs n φ = (historyModel inputs.values (history.take i)).cval n φ := by
  rw [historyValuation, completeValuation_clean clean]
  exact historyModel_prefix_retains inputs i found φ

/-- A clean installed leaf has exactly its package's chosen interpretation
in the completed public valuation, independently of later packages. -/
theorem historyValuation_at_entry {history : Spec.DeclHistory}
    (inputs : HistoryModelInputs (V := V) history) {i : Nat} {entry : Spec.HistoryEntry}
    (atEntry : history[i]? = some entry) {ci}
    (member : ci ∈ packageConstants entry) (clean : Spec.Clean history ci.name)
    (φ : Name → Nat) :
    historyValuation inputs ci.name φ = inputs.values entry ci.name φ := by
  have split : history.take (i + 1) = history.take i ++ [entry] := by
    rw [List.take_add_one, atEntry]
    rfl
  have present : ci ∈ (historyModel inputs.values (history.take (i + 1))).image.consts := by
    simp only [split, historyModel, List.foldl_append, List.foldl_cons, List.foldl_nil,
      historyModelStep]
    exact List.mem_append_right _ member
  have occupied : ∃ declaration,
      (historyModel inputs.values (history.take (i + 1))).image.find? ci.name = some declaration := by
    cases found : (historyModel inputs.values (history.take (i + 1))).image.find? ci.name with
    | none =>
      have missing := List.find?_eq_none.mp found ci present
      simp at missing
    | some declaration => exact ⟨declaration, rfl⟩
  obtain ⟨declaration, found⟩ := occupied
  rw [historyValuation_prefix inputs (i + 1) found clean]
  simp only [split, historyModel, List.foldl_append, List.foldl_cons, List.foldl_nil,
    historyModelStep, packageValuation, ite_eq_left (List.mem_map.mpr ⟨ci, member, rfl⟩)]

/-- Retained package agreement at a constructed prefix survives every later
package and the completion used by the public history model. -/
theorem keptSupportAgreement_historyValuation {history : Spec.DeclHistory}
    (inputs : HistoryModelInputs (V := V) history) (i : Nat)
    {actual source : Env} {members : List Name} {sourceVal : Name → (Name → Nat) → V}
    (lookups : ∀ n ∈ members, actual.find? n =
      (historyModel inputs.values (history.take i)).image.find? n)
    (clean : ∀ n ∈ members, Spec.Clean history n)
    (agreement : KeptSupportAgreement actual source members
      (historyModel inputs.values (history.take i)).cval sourceVal) :
    KeptSupportAgreement actual source members (historyValuation inputs) sourceVal := by
  intro n member a b actualFound sourceFound us φ arity
  have prefixFound := (lookups n member).symm.trans actualFound
  rw [historyValuation_prefix inputs i prefixFound (clean n member)]
  exact agreement n member a b actualFound sourceFound us φ arity

end Kernel.Proof.ModelConstruction
