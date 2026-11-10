import Proof.Nbe.ProbePairs
import Proof.Nbe.Signature

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev SpinePairs := smallvec.SmallVec (Std.Array SpinePair 8#usize) SpinePair

/-- Each ignorable position is certified by a proof argument or an unused argument. -/
def IgnorableMask (W : World) (T : LocalTable) (h : CHead) (mask : U64) : Prop :=
  ∀ i, i < 64 → mask.val.testBit i = true →
    ∃ n us c, h = .const n us c ∧
      (Evidence W T .independent (.sigArg n i) ∨ AbsentArg W n i)

/-- The collected tail reconstructs a full spine comparison from its remaining prefix. -/
def SpineCompletion (W : World) (T : LocalTable) (o : LocalOrigin) (h : CHead)
    (fullX fullY prefixX prefixY : List CElim) (codes : List (CElim × CElim)) : Prop :=
  ∀ T', LocalTable.Grows T T' → ∀ Δ, Δ.Current T' → o.Allows Δ → Derives W Δ (.spines h prefixX prefixY) →
    ElimPairsD W Δ codes → Derives W Δ (.spines h fullX fullY)

/-- Every elimination sequence compares with itself. -/
theorem spines_refl (W : World) (Δ : Ctx) (h : CHead) (es : List CElim) :
    Derives W Δ (.spines h es es) := by
  induction es using List.reverseRecOn with
  | nil => exact .spinesNil
  | append_singleton es e ih =>
    cases e with
    | app a => exact .spinesApp (dir := true) ih (fun _ => .convRefl) (fun h => Bool.noConfusion h)
    | proj n i => exact .spinesProj ih

/-- Zero counted projections means every elimination is an application. -/
theorem noProj_of_count_zero {es : List CElim}
    (h : (es.countP fun | .app _ => false | .proj .. => true) = 0) : NoProj es := by
  induction es with
  | nil => intro e he; cases he
  | cons e es ih =>
    cases e with
    | proj n i => simp at h
    | app a =>
      have ht : (es.countP fun | .app _ => false | .proj .. => true) = 0 := by simpa using h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨a, rfl⟩
      · exact ih ht e he

/-- Appending a pair to the runtime buffer prepends it to its reverse reading. -/
theorem ElimPairsIn.push {R G key o pairs codes p c pairs'}
    (h : ElimPairsIn R G key o pairs.data.val.reverse codes)
    (hp : Reads R .elim p.2.1 c.1 ∧ Reads R .elim p.2.2 c.2 ∧
      (∀ k, key k → CElim.BelowAll k [c.1]) ∧ (∀ k, key k → CElim.BelowAll k [c.2]) ∧
      (∀ v, p.2.1 = .App v → UsableBy o (G.handles.val v)) ∧
      (∀ v, p.2.2 = .App v → UsableBy o (G.handles.val v)))
    (hc : smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray SpinePair) pairs p = ok pairs') :
    ElimPairsIn R G key o pairs'.data.val.reverse (c :: codes) := by
  unfold smallvec.SmallVec.push at hc
  obtain ⟨data, hd, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  have hv := vec_push hd
  rw [hv, List.reverse_append]
  exact .cons hp h

/-- Comparing a collected pair reconstructs the next larger prefix. -/
theorem SpineCompletion.compare {W T o h fullX fullY xs ys cx cy codes}
    (hcomp : SpineCompletion W T o h fullX fullY (xs ++ [cx]) (ys ++ [cy]) codes) :
    SpineCompletion W T o h fullX fullY xs ys ((cx, cy) :: codes) := by
  intro T' hg Δ hc ho hs hp
  obtain ⟨he, ht⟩ := hp
  apply hcomp T' hg Δ hc ho _ ht
  cases cx <;> cases cy <;> simp only [ElimPairD] at he
  · obtain ⟨dir, hf, hr⟩ := ConvD.oriented he
    exact .spinesApp (dir := dir) hs hf hr
  · obtain ⟨rfl, rfl⟩ := he
    exact .spinesProj hs

/-- An ignorable application extends the prefix using its signature certificate. -/
theorem SpineCompletion.skip {W T o h fullX fullY xs ys a b codes mask i}
    (hcomp : SpineCompletion W T o h fullX fullY (xs ++ [.app a]) (ys ++ [.app b]) codes)
    (hmask : IgnorableMask W T h mask) (hi : i < 64)
    (hb : mask.val.testBit i = true) (hpos : i = xs.length) (hp : NoProj xs) :
    SpineCompletion W T o h fullX fullY xs ys codes := by
  intro T' hg Δ hc ho hs ht
  obtain ⟨n, us, c, rfl, harg⟩ := hmask i hi hb
  apply hcomp T' hg Δ hc ho _ ht
  subst i
  rcases harg with harg | harg
  · exact .spinesProof hs hi hp (harg.grow hg Δ hc trivial)
  · exact .spinesAbsent hs hi hp harg

end Kernel.Proof.Nbe
