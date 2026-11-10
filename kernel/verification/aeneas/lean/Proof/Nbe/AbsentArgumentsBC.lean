import Proof.Nbe.BinderMaskBT
import Proof.Nbe.DeclaredSignature
import Proof.Inductive.AppendTermInvariant

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A returning node query agrees with the evaluator world's syntax. -/
theorem Inv.viewNode {W G Δ names en view e node} (hi : Inv W G Δ names en)
    (hv : nbe.Engine.view en = ok view) (hn : nbe.View.node view e = ok node) :
    W.node e = some node := by
  cases Result.ok_injective hv
  exact hi.worldNode (Inductive.view_node_stored hi.termStore.choose_spec.1.nodes hi.termStore.choose_spec.2.1 hn)

/-- Lambda scanning records the exact number of peeled binders. -/
theorem absent_lambdas {W names} : ∀ self t e s v v1 i k b i1 i2 o b1 b2 body arity out,
    nbe.Engine.absent_arguments_loop0 self t e s v v1 i k b i1 i2 o b1 b2 body arity = ok out →
    ∀ G Δ, Inv W G Δ names { self with
      t, env := e, s, params := v, locals := v1, scope := i,
      known := k, eager := b, d := i1, depth := i2, probe := o, exhausted := b1, aborted := b2 } →
    0 ≤ arity.val → arity.val ≤ 64 →
    ∃ count, LamsTo W body count out.1 ∧ out.2.val = arity.val + count ∧ out.2.val ≤ 64 := by
  intro self t e s v v1 i k b i1 i2 o b1 b2
  partial_induct nbe.Engine.absent_arguments_loop0
  intro recurse ih body arity out hc G Δ hi hpos hbound
  dsimp only at hc
  split at hc
  · obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
    obtain ⟨node, hn, hc⟩ := bind_eq_ok hc
    have hnode := hi.viewNode hv hn
    cases node <;> simp only at hc
    all_goals try (cases Result.ok_injective hc; exact ⟨0, .zero, by simp, hbound⟩)
    rename_i dom tail
    obtain ⟨arity1, ha, hc⟩ := bind_eq_ok hc
    have ha' : arity1.val = arity.val + 1 := by
      have h := IScalar.add_equiv arity 1#i32
      rw [ha] at h
      exact h.2.1
    obtain ⟨count, hlams, hlen, hmax⟩ := ih _ _ _ hc G Δ hi (by omega) (by scalar_tac)
    refine ⟨count + 1, .succ hnode hlams, ?_, hmax⟩
    omega
  · cases Result.ok_injective hc
    exact ⟨0, .zero, by simp, hbound⟩


/-- A returning signed range step identifies its yielded index and successor. -/
theorem range_i32_next {iter out}
    (hc : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok out) :
    out.2.end = iter.end ∧ ∀ x, out.1 = some x →
      x = iter.start ∧ out.2.start.val = iter.start.val + 1 ∧ iter.start.val < iter.end.val := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32, core.cmp.PartialEqI32,
    core.clone.CloneI32, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked, bind_ok] at hc
  by_cases hlt : iter.start.val < iter.end.val
  · simp only [hlt, decide_true, ite_true] at hc
    split at hc
    · simp only [bind_ok] at hc
      cases Result.ok_injective hc
      refine ⟨rfl, ?_⟩
      intro x hx
      cases Option.some.inj hx
      exact ⟨rfl, by simp [IScalar.ofInt_val_eq], by simpa using hlt⟩
    · simp at hc
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hc
    cases Result.ok_injective hc
    exact ⟨rfl, fun _ hx => by cases hx⟩


/-- A Π telescope extends by its next syntactic binder. -/
theorem PisTo.snoc {W e k tail dom rest} (h : PisTo W e k tail)
    (hn : W.node tail = some (.Pi dom rest)) : PisTo W e (k + 1) rest := by
  induction h with
  | zero => exact .succ hn .zero
  | succ h _ ih => exact .succ h (ih hn)

/-- The generated absence scanner with its captured engine and declaration. -/
def absent_scan (self : nbe.Engine) (n : U32) (decl : env.Decl) (value body : U32)
    (hints : env.Hints) (arity : I32) (used : U64) (ty : U32) (absent : U64)
    (iter : core.ops.range.Range I32) : Result U64 :=
  nbe.Engine.absent_arguments_loop1 self self.t self.env self.s self.params self.locals
    self.scope self.known self.eager self.d self.depth self.probe self.exhausted self.aborted
    n decl.name decl.params decl.ty value hints decl.unsafe_ decl.partial decl.identity value body arity used ty absent
    iter scope_backend.ALL_VARIABLES self.nodes self.meta self.env

/-- Every selected bit of the generated scanner has an absent-argument certificate. -/
theorem absent_scan_cert {W names self n decl value body hints arity used G Δ di count}
    (hi : Inv W G Δ names self) (hd : W.decl n = some di)
    (hkind : di.kind = .Definition value hints) (hsafe : di.Safe)
    (hlams : LamsTo W value count body) (harity : arity.val = (count : Int))
    (hmax : arity.val ≤ 64)
    (hused : ∀ j, used.val.testBit j = false → Avoids W body j) :
    ∀ ty absent iter out, absent_scan self n decl value body hints arity used ty absent iter = ok out →
    0 ≤ iter.start.val → iter.start.val ≤ arity.val → iter.end = arity →
    PisTo W di.ty iter.start.val.toNat ty →
    (∀ j, j < 64 → absent.val.testBit j = true → AbsentArg W n j) →
    ∀ j, j < 64 → out.val.testBit j = true → AbsentArg W n j := by
  intro ty absent iter
  generalize hn : count + 1 - iter.start.val.toNat = remaining
  induction remaining using Nat.strong_induction_on generalizing ty absent iter with
  | h remaining ih =>
    intro out hc hpos hbound hend hpis hcert
    unfold absent_scan at hc
    rw [nbe.Engine.absent_arguments_loop1] at hc
    obtain ⟨⟨idx, iter1⟩, hnxt, hc⟩ := bind_eq_ok hc
    have hnext : iter1.end = iter.end ∧ ∀ x, idx = some x →
        x = iter.start ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < iter.end.val :=
      range_i32_next hnxt
    cases idx with
    | none =>
      repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
      cases Result.ok_injective hc
      exact hcert
    | some index =>
      have hidx := hnext.2 index rfl
      obtain ⟨hidxeq, hstep, hlt⟩ := hidx
      subst index
      have hlt : iter.start.val < arity.val := by simpa [hend] using hlt
      change iter1.start.val = iter.start.val + 1 at hstep
      have hp1 : 0 ≤ iter1.start.val := by omega
      have hb1 : iter1.start.val ≤ arity.val := by omega
      have he1 : iter1.end = arity := hnext.1.trans hend
      have hdec : count + 1 - iter1.start.val.toNat < remaining := by omega
      obtain ⟨chunk, hchunk, hc⟩ := bind_eq_ok hc
      obtain ⟨view, hv, hchunk⟩ := bind_eq_ok hchunk
      obtain ⟨node, hnode, hchunk⟩ := bind_eq_ok hchunk
      have hn := hi.viewNode hv hnode
      cases node <;> simp only at hchunk
      all_goals try (cases Result.ok_injective hchunk; cases Result.ok_injective hc; exact hcert)
      rename_i dom rest
      have hpis1 : PisTo W di.ty iter1.start.val.toNat rest := by
        have hp := hpis.snoc hn
        simpa only [show iter1.start.val.toNat = iter.start.val.toNat + 1 by omega] using hp
      have recur : ∀ mask,
          (∀ j, j < 64 → mask.val.testBit j = true → AbsentArg W n j) →
          nbe.Engine.absent_arguments_loop1 self self.t self.env self.s self.params self.locals
            self.scope self.known self.eager self.d self.depth self.probe self.exhausted self.aborted
            n decl.name decl.params decl.ty value hints decl.unsafe_ decl.partial decl.identity value body arity used rest mask
            iter1 scope_backend.ALL_VARIABLES self.nodes self.meta self.env = ok out →
          ∀ j, j < 64 → out.val.testBit j = true → AbsentArg W n j := by
        intro mask hm hcall
        exact ih _ hdec rest mask iter1 rfl out hcall hp1 hb1 he1 hpis1 hm
      obtain ⟨top, htop, hchunk⟩ := bind_eq_ok hchunk
      obtain ⟨offset, hoffset, hchunk⟩ := bind_eq_ok hchunk
      have hoff : offset.val = arity.val - 1 - iter.start.val := by
        have ht := IScalar.sub_equiv arity 1#i32
        rw [htop] at ht
        have ho := IScalar.sub_equiv top iter.start
        rw [hoffset] at ho
        have ht := ht.2.1
        have ho := ho.2.1
        scalar_tac
      obtain ⟨shifted, hshifted, hchunk⟩ := bind_eq_ok hchunk
      obtain ⟨low, hlow, hchunk⟩ := bind_eq_ok hchunk
      split at hchunk
      · rename_i hzero
        have hbit : used.val.testBit offset.val.toNat = false := by
          have hs := U64.ShiftRight_IScalar_spec used offset (by omega) (by omega)
          rw [hshifted, WP.spec_ok] at hs
          have hl : shifted.val &&& 1 = 0 :=
            congrArg UScalar.val ((Result.ok_injective hlow).trans hzero)
          have hz : (shifted.val).testBit 0 = false := by
            rw [Nat.and_one_is_mod] at hl
            simpa [Nat.testBit_zero] using hl
          simpa [hs.1, Nat.testBit_shiftRight] using hz
        obtain ⟨mask, hmask, hchunk⟩ := bind_eq_ok hchunk
        obtain ⟨masked, hmasked, hchunk⟩ := bind_eq_ok hchunk
        split at hchunk
        · rename_i hmasked0
          have hav : Avoids W rest 0 := (hi.maskBinder hv hmask).2 (by
            exact (Result.ok_injective hmasked).trans hmasked0)
          have hnew : AbsentArg W n iter.start.val.toNat := by
            refine ⟨di, value, hints, count, body, ty, dom, rest, hd, hkind, hsafe, hlams, ?_, ?_, hpis, hn, hav⟩
            · omega
            · convert hused offset.val.toNat hbit using 1; omega
          obtain ⟨bit, hbitshift, hchunk⟩ := bind_eq_ok hchunk
          obtain ⟨absent1, habsent, hchunk⟩ := bind_eq_ok hchunk
          cases Result.ok_injective hchunk
          apply recur absent1 ?_ hc
          intro j hj hbitj
          have hval : absent1.val = absent.val ||| bit.val := by
            simp only [lift, Result.ok.injEq] at habsent
            subst absent1
            rfl
          rw [hval, Nat.testBit_or, Bool.or_eq_true] at hbitj
          rcases hbitj with hb | hb
          · exact hcert j hj hb
          · have hs := U64.ShiftLeft_IScalar_spec 1#u64 iter.start hpos (by omega)
            rw [hbitshift, WP.spec_ok] at hs
            simp only [IScalar.toNat] at hs
            have hi64 : iter.start.val.toNat < 64 := by omega
            have hv : bit.val = 2 ^ iter.start.val.toNat := by
              rw [hs.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
                show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
                Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi64)]
            have hj' : iter.start.val.toNat = j := by simpa [hv, Nat.testBit_two_pow] using hb
            simpa [hj'] using hnew
        · cases Result.ok_injective hchunk
          exact recur absent hcert hc
      · cases Result.ok_injective hchunk
        exact recur absent hcert hc


/-- Absent-argument inspection preserves the engine and certifies every bit it returns. -/
theorem NeedsBC.absentArguments_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.AbsentArgumentsSpec W names := by
  intro self n result en hc G Δ hi
  have finish : ∀ mask : U64, (∀ j, j < 64 → mask.val.testBit j = true → AbsentArg W n j) →
      EnginePost W names G Δ self (.Ok mask, self) (fun _ _ _ r =>
        ∀ j, j < 64 → r.val.testBit j = true → AbsentArg W n j) := by
    intro mask hm
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr => by cases hr; exact hm⟩
  have zero : ∀ j, j < 64 → (0#u64 : U64).val.testBit j = true → AbsentArg W n j := by
    intro j hj hb
    simp at hb
  unfold nbe.Engine.absent_arguments at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨decl, hdecl, hc⟩ := bind_eq_ok hc
  cases decl with
  | Err err =>
    cases Result.ok_injective hc
    exact finish _ zero
  | Ok decl =>
    obtain ⟨di, hd, hread⟩ := declared_info hi hdecl
    cases hkind : decl.kind <;> simp only [hkind] at hc
    all_goals try (cases Result.ok_injective hc; exact finish _ zero)
    rename_i value hints
    split at hc
    · cases Result.ok_injective hc
      exact finish _ zero
    · rename_i hunsafe
      split at hc
      · cases Result.ok_injective hc
        exact finish _ zero
      · rename_i hpartial
        have hsafe : di.Safe := by
          constructor
          · rw [hread.unsafe_]; simpa using hunsafe
          · rw [hread.partial_]; simpa using hpartial
        obtain ⟨⟨body, arity⟩, hlams, hc⟩ := bind_eq_ok hc
        obtain ⟨count, hcount, ha, hmax⟩ := absent_lambdas self self.t self.env self.s self.params self.locals
          self.scope self.known self.eager self.d self.depth self.probe self.exhausted self.aborted
          value 0#i32 _ hlams G Δ hi (by decide) (by decide)
        have ha : arity.val = (count : Int) := by simpa using ha
        obtain ⟨used, hused, hc⟩ := bind_eq_ok hc
        split at hc
        · cases Result.ok_injective hc
          exact finish _ zero
        · rename_i hsat
          have hsat : used ≠ scope_backend.ALL_VARIABLES := hsat
          have hbody : (W.node body).isSome := by
            obtain ⟨locals, x, hx, _⟩ := hi.maskReading rfl hused
            have occupied : ∀ {e m}, VariableMask W e m → (W.node e).isSome := by
              intro e m h
              cases h <;> exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩
            exact occupied (hi.variableMask hx)
          have hus := NeedsBC.maskSound_of_inv hi _ body used rfl hbody hused hsat
          obtain ⟨mask, hscan, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc
          apply finish result
          have hty : di.ty = decl.ty := hread.ty
          exact absent_scan_cert (decl := decl) hi hd (hread.kind.trans hkind) hsafe hcount ha hmax hus
            decl.ty 0#u64 ⟨0#i32, arity⟩ result hscan (by change (0 : Int) ≤ 0; omega)
            (by change (0 : Int) ≤ arity.val; omega) rfl
            (by change PisTo W di.ty 0 decl.ty; rw [hty]; exact .zero) zero

end Kernel.Proof.Nbe
