module

public import LeapRefinement.Statement.AnswerHolds
public import LeapRefinement.Host.Concurrent
public import Model.Consistency

/-!
# End-statement `DepClosed`, `StandardAxioms`, `Consistent`, `Runs`, `NonVacuous`, and `kernel_sound` (milestone 5.0, `kernel-end-statement-leap.md` §§1.4, 1.11)

Completes the Lean transcription of `ideas/kernel-end-statement-leap.md` Part 1:
- `Decl.declaresRec`, `DepClosed`, `propextType`, `choiceType`, `quotSoundType`, `StandardAxioms`,
  `Consistent` (§1.11),
- `Runs` (over M5.0b's `ExecPinnedConcurrent`),
- `NonVacuous` (exact Lean definition of the two concrete witness runs from §1.4 item 0),
- `standardAxioms_eq_expectedType` (bridging §1.11's trees to `Model.expectedType`),
- `kernel_sound` (§1.4 target theorem; proof completed in Milestone 5).
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl spelledNames)

/-! ### `DepClosed`, `StandardAxioms`, and `Consistent` (§1.11) -/

/-- `d` can generate recursor name `n` (`T.rec` for a type `T` of `d`, or `T₀.rec_k` under the
first type for a block with nested occurrences). -/
def Decl.declaresRec (d : Decl) (n : Name) : Prop :=
  match d with
  | .inductive _ types =>
      (∃ t ∈ types, n = .str t.sig.name "rec") ∨
      (∃ t₀ k, types.head? = some t₀ ∧ 1 ≤ k ∧ n = .str t₀.sig.name s!"rec_{k}")
  | _ => False

/-- `ds'` is a part of `ds` closed under dependency (§1.11). -/
def DepClosed (ds ds' : List Decl) : Prop :=
  (∀ d ∈ ds', Decl.safe d = true → ∀ n ∈ d.mentions,
    (∀ d₀ ∈ ds, n ∈ (Decl.sigs d₀).map (·.name) → d₀ ∈ ds') ∧
    ((∃ d₀ ∈ ds', n ∈ (Decl.sigs d₀).map (·.name)) ∨ ∃ d₀ ∈ ds', Decl.declaresRec d₀ n)) ∧
  (∀ d ∈ ds, (∃ n ∈ (Decl.sigs d).map (·.name), n ∈ spelledNames) → d ∈ ds')

def cTerm (n : Name) (us : List ULevel) : Term := .const n us
def app2 (f a b : Term) : Term := .app (.app f a) b
def app3 (f a b d : Term) : Term := .app (app2 f a b) d
def propTerm : Term := .sort .zero

/-- `propext : Π (a b : Prop), Iff a b → Eq.{1} Prop a b`. -/
def propextType : Term :=
  .pi propTerm (.pi propTerm (.pi (app2 (cTerm `Iff List.nil) (.bound 1) (.bound 0))
    (app3 (cTerm `Eq ([.succ .zero])) propTerm (.bound 2) (.bound 1))))

/-- `Classical.choice.{u} : Π (α : Sort u), Nonempty.{u} α → α`. -/
def choiceType (u : Name) : Term :=
  .pi (.sort (.param u)) (.pi (.app (cTerm `Nonempty ([.param u])) (.bound 0)) (.bound 1))

/-- `Quot.sound.{u} : Π (α : Sort u) (r : α → α → Prop) (x y : α), r x y →
Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r x) (Quot.mk.{u} α r y)`. -/
def quotSoundType (u : Name) : Term :=
  let U := ([ULevel.param u])
  .pi (.sort (.param u))
    (.pi (.pi (.bound 0) (.pi (.bound 1) propTerm))
      (.pi (.bound 1)
        (.pi (.bound 2)
          (.pi (app2 (.bound 2) (.bound 1) (.bound 0))
            (app3 (cTerm `Eq U)
              (app2 (cTerm `Quot U) (.bound 4) (.bound 3))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 2))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 1)))))))

/-- Every safe axiom is one of the three standard ones, at its standard statement. -/
def StandardAxioms (ds : List Decl) : Prop :=
  ∀ s, Decl.axiom s false ∈ ds →
    (s.name = `propext ∧ s.params = [] ∧ s.type = propextType) ∨
    (∃ u, s.name = `Classical.choice ∧ s.params = [u] ∧ s.type = choiceType u) ∨
    (∃ u, s.name = `Quot.sound ∧ s.params = [u] ∧ s.type = quotSoundType u)

/-- No closed term has type `∀ P : Prop, P` (`Expr.falseTy`). -/
def Consistent {ζ : Sigs} (E : Env ζ) : Prop :=
  ¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : .falseTy

/-! ### `Runs`, `NonVacuous`, and `kernel_sound` (§§1.1, 1.4) -/

/-- `tr` is what some run of build `b` showed: the normally returning public calls (including
concurrent overlapping spans on distinct receivers under Rust's aliasing rule), in return order. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop :=
  ∃ pref : RustPrefix,
    ExecPinnedConcurrent b pref ∧
    pref.map (fun ev => (⟨ev.call, ev.ret⟩ : Event)) = tr

/-- Non-vacuity (§1.4 item 0): build `b` has a run that builds `D : Type := Prop`, declares it
`Ok`, and flushes `Ok`, and a run that builds `D : Prop := Prop`, declares it `Ok`, and gets `Err`
from `flush`. -/
def NonVacuous (b : BuildIdentity) : Prop :=
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.level iid (.Succ 0#u32), l1⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.node iid (.«Sort» l1), eType⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Ok ()⟩
    ])) ∧
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Err err⟩
    ]))

/-! ### Exact bridge lemmas for `StandardAxioms` -/

theorem propextType_eq_expected : propextType = Model.expectedType `propext List.nil := by
  sorry

theorem choiceType_eq_expected (u : Name) : choiceType u = Model.expectedType `Classical.choice ([u]) := by
  sorry

theorem quotSoundType_eq_expected (u : Name) :
    quotSoundType u = Model.expectedType `Quot.sound ([u]) := by
  sorry

/-- Top-level single-process soundness statement (`kernel-end-statement-leap.md` §1.4).
(Target statement of Milestone 5; proved by assembling M1–M4.) -/
theorem kernel_sound (b : BuildIdentity) :
    NonVacuous b ∧
    InventoryModeled b ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, Readable tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
        (∀ i (hi : i ≤ tr.length) iid,
          let E := (envAt i hi iid).2.1
          let ρ := (envAt i hi iid).2.2
          EnvWF E ∧
          Realizes E ρ (accepted (tr.take i) ms iid) ∧
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
            InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
          (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
            DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
            ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
              EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
        (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
          QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
            (ms (j + 1) ev.input) ev) ∧
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
          i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
            (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  sorry

end Leap.Statement
