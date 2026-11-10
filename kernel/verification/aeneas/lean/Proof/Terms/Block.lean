import Proof.Terms.BlockResult

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The recursive simultaneous substitution refines the ordered expression operation and preserves its argument-indexed cache. -/
theorem block_spec (t : term.Terms) (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (xs : List ConLeche.Expr) : ∀ s e depth out x,
      TermsWF {t with scope := s} env locals →
      BlockMemoWF {t with scope := s} env locals xs s.block_cache →
      ExprReads {t with scope := s} env locals e x →
      List.Forall₂ (ExprReads {t with scope := s} env locals) s.values.val xs →
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        s e depth = ok out →
      BlockResult t env locals s xs (instantiateMany xs depth.val x) out := by
  partial_induct verified_scope_engine.block
  intro rec ih s e depth out x hw hm hr hargs h
  dsimp only at h
  obtain ⟨bound, hb, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have hbound := bound_spec hw hr hb
  split at h
  · next hclosed =>
    cases Result.ok_injective h
    rw [instantiateMany_closed (by scalar_tac : x.bvarBound ≤ depth.val)]
    exact .keep hw hm hr
  · obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    cases cached with
    | some index =>
      cases Result.ok_injective h
      exact .keep hw hm (hm.sound hr hcached)
    | none =>
      obtain ⟨shape, hs, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      apply BlockChoice.finish hr (choice := choice) (out := out)
        (by cases choice with
            | inl p => cases p; exact h
            | inr p => exact h)
      have hshape := shape_spec hw hr hs
      cases hshape with
      | @bound index =>
        obtain ⟨count, hcount, hc⟩ := bind_eq_ok hc
        have hcount' : count.val = xs.length := by
          cases Result.ok_injective hcount
          exact hargs.length_eq
        split at hc
        · cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm rfl)
        · obtain ⟨⟨replace, j⟩, hi, hc⟩ := bind_eq_ok hc
          have hcast : (UScalar.cast .U32 count).val = xs.length := by
            have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
              simp [core.num.U32.MAX, U32.rMax]
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
            exact hcount'
          obtain hreplace | hkeep := substitution_block_index_spec hi
          · obtain ⟨rfl, hge, hlt, hj⟩ := hreplace
            obtain ⟨value, hvalue, hc⟩ := bind_eq_ok hc
            obtain ⟨⟨result, next⟩, hlift, hc⟩ := bind_eq_ok hc
            cases Result.ok_injective hc
            have hiLt : j.val < xs.length := by omega
            have hiLt' : j.val < s.values.val.length := by rw [hargs.length_eq]; exact hiLt
            have hvalue' : value = s.values.val[j.val] := by
              unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.argument at hvalue
              rw [alloc.vec.Vec.index_slice_index] at hvalue
              have hv := alloc.vec.Vec.index_usize_spec s.values (UScalar.cast .Usize j) (by simpa using hiLt')
              rw [hvalue, WP.spec_ok] at hv
              simpa using hv
            have hread : ExprReads {t with scope := s} env locals value xs[j.val] := by
              rw [hvalue']; exact hargs.get hiLt' hiLt
            have hl := shift_spec t env locals depth s value 0#u32 (result, next) xs[j.val] hw hread hlift
            have hf := shift_scope_frame depth s value 0#u32 (result, next) hlift
            have hm' := hm.mono (scope_extends (t := t) (env := env) hl.extension)
            rw [← hf.block] at hm'
            refine .done ⟨?_, hm', hf.values⟩
            simpa only [instantiateMany, ite_eq_right (show ¬ index.val < depth.val by omega),
              hcast, hcast ▸ hlt, ↓reduceDIte, hcast ▸ hj,
              show (0#u32 : U32).val = 0 from rfl] using hl
          · obtain ⟨rfl, houtside, hj⟩ := hkeep
            cases Result.ok_injective hc
            refine .rebuild hw (.refl _) ?_ hm rfl
            have hnot : ¬(index.val - depth.val < xs.length) ∨ index.val < depth.val := by omega
            rcases hnot with hn | hlt
            · simpa only [instantiateMany, hn, ↓reduceDIte, hj, hcast, apply_ite] using
                (ShapeReads.bound (t := {t with scope := s}) (env := env) (locals := locals) (i := j))
            · simpa only [instantiateMany, hlt, ↓reduceIte, hj, hcast] using
                (ShapeReads.bound (t := {t with scope := s}) (env := env) (locals := locals) (i := j))
      | rigid hrigid hx =>
        cases Result.ok_injective hc
        rw [hx.instantiateMany]
        exact .done (.keep hw hm hr)
      | @app a b A B ha hb =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A hw hm ha hargs hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo (hA.values))
        | some ia =>
          obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
          have hB := ih sa b depth (rb, sb) B hA.wf hA.memo
            (hb.mono (scope_extends hA.extension)) (hA.arguments hargs) hcb
          cases rb with
          | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo (hB.values.trans hA.values))
          | some ib =>
            cases Result.ok_injective hc
            exact .rebuild hB.wf (hA.extension.trans hB.extension)
              (.app ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)) hB.memo (hB.values.trans hA.values)
      | @lam a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm rfl)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hdepth := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hdepth
          have hnext : next.val = depth.val + 1 := hdepth.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A hw hm ha hargs hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo (hA.values))
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf hA.memo
              (hb.mono (scope_extends hA.extension)) (hA.arguments hargs) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo (hB.values.trans hA.values))
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo (hB.values.trans hA.values)
              simpa only [instantiateMany, hnext] using
                ShapeReads.lam ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @pi a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm rfl)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hdepth := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hdepth
          have hnext : next.val = depth.val + 1 := hdepth.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A hw hm ha hargs hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo (hA.values))
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf hA.memo
              (hb.mono (scope_extends hA.extension)) (hA.arguments hargs) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo (hB.values.trans hA.values))
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo (hB.values.trans hA.values)
              simpa only [instantiateMany, hnext] using
                ShapeReads.pi ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @letE a val b A V B ha hval hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm rfl)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hn' := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hn'
          have hnext : next.val = depth.val + 1 := hn'.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A hw hm ha hargs hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo (hA.values))
          | some ia =>
            obtain ⟨⟨rv, sv⟩, hcv, hc⟩ := bind_eq_ok hc
            have hV := ih sa val depth (rv, sv) V hA.wf hA.memo
              (hval.mono (scope_extends hA.extension)) (hA.arguments hargs) hcv
            cases rv with
            | none => cases Result.ok_injective hc; exact .done (.none hV.wf (hA.extension.trans hV.extension) hV.memo (hV.values.trans hA.values))
            | some iv =>
              obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
              have hB := ih sv b next (rb, sb) B hV.wf hV.memo
                (hb.mono (scope_extends (hA.extension.trans hV.extension)))
                (hV.arguments (hA.arguments hargs)) hcb
              cases rb with
              | none =>
                cases Result.ok_injective hc
                exact .done (.none hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) hB.memo (hB.values.trans (hV.values.trans hA.values)))
              | some ib =>
                cases Result.ok_injective hc
                refine .rebuild hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) ?_ hB.memo (hB.values.trans (hV.values.trans hA.values))
                simpa only [instantiateMany, hnext] using
                  ShapeReads.letE ((hA.reads ia rfl).mono (scope_extends (hV.extension.trans hB.extension)))
                    ((hV.reads iv rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @proj n index a nm A hn ha =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A hw hm ha hargs hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo (hA.values))
        | some ia =>
          cases Result.ok_injective hc
          exact .rebuild hA.wf hA.extension (.proj hn (hA.reads ia rfl)) hA.memo (hA.values)

end Kernel.Proof.Terms
