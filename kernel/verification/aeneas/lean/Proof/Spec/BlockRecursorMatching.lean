import Proof.Spec.BlockRecursorFamily
import Proof.Spec.BlockRuleReading

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- **The generated recursive calls are supported** at every fitting parameter frame: the graph's `supported` field for `recPred`. -/
theorem BlockReading.recPred_supported {r : BlockReading} (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V} :
    Sat V ((r.data (V := V)).params ψ).reverse ρp →
      BlockRecursorSupported (r.data (V := V)) ψ ρp (r.recPred ψ ρp) := by
  intro hs X hX c hc t ht j fs hfit u hu
  rw [BlockReading.data_params shape] at hs
  exact r.recursiveCall_supported shape positive holeGraded hs X hX c hc t ht j fs hfit u (mem_sep.mp hu).2

/-! ## The recursive fields of a constructor -/

/-- A Π-tower's domains and residual. -/
def stripPisT : Term → List Term × Term
  | .pi D B => ((D :: (stripPisT B).1), (stripPisT B).2)
  | t => ([], t)

theorem mkPisAV_stripPisT : ∀ (T : Term), mkPisAV (stripPisT T).1 (stripPisT T).2 = T
  | .pi D B => by simp [stripPisT, mkPisAV, mkPisAV_stripPisT B]
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ | .eqE _ _ | .fst _ | .snd _ | .prf => rfl

theorem stripPisT_mkPisAV : ∀ (args : List Term) (B : Term), (∀ D B', B ≠ .pi D B') →
    stripPisT (mkPisAV args B) = (args, B)
  | [], B, hB => by
    cases B <;> first | rfl | exact absurd rfl (hB _ _)
  | D :: args, B, hB => by simp [mkPisAV, stripPisT, stripPisT_mkPisAV args B hB]

theorem mkAppN_snoc : ∀ (es : List Term) (f a : Term), Term.mkAppN f (es ++ [a]) = .app (Term.mkAppN f es) a
  | [], _, _ => rfl
  | e :: es, f, a => mkAppN_snoc es (.app f e) a

theorem mkAppN_appHead_appArgs : ∀ (t : Term), Term.mkAppN (appHead t) (appArgs t) = t
  | .app f a => by
    simp only [appHead, appArgs]
    rw [mkAppN_snoc, mkAppN_appHead_appArgs f]
  | .bvar _ | .sort _ | .const _ _ | .pi _ _ | .lam _ _ | .letE _ _ | .eqE _ _ | .fst _ | .snd _ | .prf => rfl

/-- The recursive field a hole field at position `pos` is, when it has the positive hole shape: a Π-tower whose residual is a hole applied to indices. -/
def holeShape? (k pos : Nat) (T : Term) : Option RecursiveField :=
  match appHead (stripPisT T).2 with
  | .bvar h =>
    if (stripPisT T).1.length + pos ≤ h ∧ h < (stripPisT T).1.length + pos + k then
      some ⟨pos, k - 1 - (h - (stripPisT T).1.length - pos), (stripPisT T).1, appArgs (stripPisT T).2⟩
    else none
  | _ => none

theorem holeShape?_iff {k pos : Nat} {T : Term} {rf : RecursiveField} :
    holeShape? k pos T = some rf ↔ rf.pos = pos ∧ rf.target < k ∧ T = rf.holeField k := by
  constructor
  · intro h
    unfold holeShape? at h
    split at h
    · rename_i hh hhead
      split at h
      · rename_i hr
        obtain rfl := (Option.some.inj h).symm
        refine ⟨rfl, by dsimp only; omega, ?_⟩
        simp only [RecursiveField.holeField]
        conv => lhs; rw [← mkPisAV_stripPisT T, ← mkAppN_appHead_appArgs (stripPisT T).2, hhead]
        congr 3
        omega
      · exact nomatch h
    · exact nomatch h
  · rintro ⟨rfl, ht, rfl⟩
    have hstrip := stripPisT_mkPisAV rf.args
      (Term.mkAppN (.bvar (rf.args.length + rf.pos + (k - 1 - rf.target))) rf.indices)
      fun _ _ h => mkAppN_bvar_ne_pi h
    unfold holeShape?
    simp only [RecursiveField.holeField, hstrip, appHead_mkAppN, appHead, appArgs_mkAppN, appArgs,
      List.nil_append]
    obtain ⟨p, t, a, i⟩ := rf
    dsimp only at ht ⊢
    rw [ite_eq_left ⟨by omega, by omega⟩]
    congr 1
    simp only [RecursiveField.mk.injEq]
    exact ⟨trivial, by omega, trivial, trivial⟩

/-- A constructor's recursive fields, read off its hole fields. -/
def BlockReading.recursiveOf (r : BlockReading) (ψ : Name → Nat) (c j : Nat) : List RecursiveField :=
  (List.range (r.holeFields c j ψ).length).filterMap fun i =>
    ((r.holeFields c j ψ)[i]?).bind (holeShape? r.names.length i)

theorem BlockReading.recursiveOf_spec (r : BlockReading) (ψ : Name → Nat) (c j : Nat) :
    r.RecursiveFieldsOf ψ c j (r.recursiveOf ψ c j) := by
  refine ⟨?_, fun rf => ?_⟩
  · refine List.Pairwise.filterMap _ (fun {i i'} hii' rf hrf rf' hrf' => ?_) List.pairwise_lt_range
    obtain ⟨T, -, hT⟩ := Option.bind_eq_some_iff.mp hrf
    obtain ⟨T', -, hT'⟩ := Option.bind_eq_some_iff.mp hrf'
    rw [(holeShape?_iff.mp hT).1, (holeShape?_iff.mp hT').1]
    exact hii'
  · simp only [recursiveOf, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨i, -, hi⟩
      obtain ⟨T, hT, hsh⟩ := Option.bind_eq_some_iff.mp hi
      obtain ⟨rfl, ht, rfl⟩ := holeShape?_iff.mp hsh
      exact ⟨ht, hT⟩
    · rintro ⟨ht, hT⟩
      exact ⟨rf.pos, (List.getElem?_eq_some_iff.mp hT).1,
        Option.bind_eq_some_iff.mpr ⟨_, hT, holeShape?_iff.mpr ⟨rfl, ht, rfl⟩⟩⟩

end Kernel.Proof.ModelConstruction
