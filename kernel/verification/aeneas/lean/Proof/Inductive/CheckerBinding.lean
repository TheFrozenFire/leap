import Proof.Inductive.BinderInterval
import Proof.Inductive.CloseInterval

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Checker binder closure refines the mathematical telescope through both the general and contiguous-local paths, retaining every checker field except term storage. -/
theorem checker_bind_spec {before after vars handle out lambda locals expr binders}
    (types : Nat → ConLeche.Expr)
    (hi : Levels.NamesInjective before.en.env.name_keys)
    (hw : Terms.StoreInvariant before.en.t before.en.env locals)
    (hr : ExprReads before.en.t before.en.env locals handle expr)
    (bounded : vars.val.length ≤ U32.max)
    (readings : List.Forall₂ (BinderReading before.en.t before.en.env locals before.en.locals) vars.val binders)
    (agreement : ∀ binder ∈ binders, types binder.id = binder.type)
    (h : check.Checker.bind before vars handle lambda = ok (out, after)) :
    after = {en := {before.en with t := after.en.t}} ∧
    Terms.StoreInvariant after.en.t before.en.env locals ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ExprReads after.en.t before.en.env locals out
      (if lambda then bindLambda binders expr else bindPi binders expr) := by
  have accepted := h
  unfold check.Checker.bind at h
  simp only [core.slice.Slice.first, core.slice.Slice.last, bind_ok] at h
  by_cases empty : vars.val = []
  · have bindersEmpty : binders = [] := List.length_eq_zero_iff.mp (by rw [← readings.length_eq, empty]; rfl)
    simp only [empty, List.head?_nil, List.getLast?_nil, bind_ok, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default] at h
    obtain ⟨⟨terms, closed⟩, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, checker_bind_loop1_telescope_spec hi hw hr (by simpa using readings) hc⟩
  · have nonempty : 0 < vars.val.length := List.length_pos_iff.mpr empty
    have binderNonempty : 0 < binders.length := by rw [← readings.length_eq]; exact nonempty
    have first : vars.val.head? = some (vars.val[0]'nonempty) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem nonempty]
    have last : vars.val.getLast? = some (vars.val[vars.val.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [first, last, bind_ok] at h
    simp only [Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨flag, hc, h⟩ := bind_eq_ok h
    cases flag with
    | false => exact checker_bind_nonconsecutive_spec hi hw hr readings hc accepted
    | true =>
      simp only [↓reduceIte, Aeneas.Std.bind_assoc, bind_ok] at h
      obtain ⟨low, hlow, h⟩ := bind_eq_ok h
      obtain ⟨high, hhigh, h⟩ := bind_eq_ok h
      have firstRead := binderReading_at readings 0 nonempty
      have lastRead := binderReading_at readings (vars.val.length - 1) (by omega)
      have lowId := firstRead.free hw.terms.nodes hlow
      have highId := lastRead.free hw.terms.nodes hhigh
      have ids := checker_consecutive_spec readings hw.terms.nodes binderNonempty hc
      have highEq : high.val + 1 = low.val + binders.length := by
        have lastId := ids (vars.val.length - 1) (by rw [← readings.length_eq]; omega)
        rw [highId, lastId, ← lowId]
        have length := readings.length_eq
        omega
      obtain ⟨⟨abstracted, terms⟩, ha, h⟩ := bind_eq_ok h
      obtain ⟨_, growth, read⟩ := Terms.abstract_range_spec hi hw.terms hr ha
      have invariant := hw.abstract_range hi hr ha
      have count : high.val + 1 - low.val = binders.length := by omega
      simp only [count] at read
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [lift, bind_ok] at h
      simp only [Aeneas.Std.bind_assoc] at h
      let size := UScalar.cast .U32 (Slice.len vars)
      have sizeEq : size.val = binders.length := by
        have cast := UScalar.cast_inBounds_spec .U32 (Slice.len vars)
          (by simpa using bounded)
        have length := readings.length_eq
        simpa [size, lift, Aeneas.Std.WP.spec_ok, length] using cast
      obtain ⟨stop, hstop, h⟩ := bind_eq_ok h
      have add := UScalar.add_equiv low size
      rw [hstop] at add
      simp only [Result.match.ok] at add
      have stopEq : stop.val = low.val + binders.length := by rw [add.2.1, sizeEq]
      simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default, bind_ok] at h
      obtain ⟨⟨final, closed⟩, hb, h⟩ := bind_eq_ok h
      have interval := consecutive_binder_interval types readings hw.terms.nodes binderNonempty agreement hc
      obtain ⟨invariant', growth', read'⟩ := checker_bind_loop0_spec before.en.env locals
        before.en.locals lambda low types before.en.s before.en.params before.en.scope before.en.known
        before.en.eager before.en.d before.en.depth before.en.probe before.en.exhausted before.en.aborted
        vars.val[0] vars.val[vars.val.length - 1] vars.val[0] vars.val[vars.val.length - 1] hi
        _ terms abstracted final closed _ invariant read rfl (by change low.val ≤ stop.val; omega)
        (by
          intro var lower upper
          change low.val ≤ var.val at lower
          change var.val < stop.val at upper
          obtain ⟨ty, val, entry, reading⟩ := interval.2 var (by rw [← lowId]; exact lower)
            (by rw [← lowId]; omega)
          exact ⟨ty, val, entry, reading.mono growth⟩) hb
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      refine ⟨rfl, invariant', Terms.readingExtends_trans growth growth', ?_⟩
      have intervalCount : stop.val - low.val = binders.length := by omega
      simp only [intervalCount] at read'
      rw [wrap_interval_eq] at read'
      have telescope : intervalLocals types low.val binders.length = binders := by
        rw [lowId]
        exact interval.1.symm
      rw [telescope] at read'
      cases lambda <;> exact read'

end Kernel.Proof.Inductive
