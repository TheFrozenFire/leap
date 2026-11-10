import Proof.Terms.SubstResult

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The recursive single substitution refines con-leche capture-avoiding instantiation and preserves its cache. -/
theorem subst_spec (t : term.Terms) (env : env.Environment) (locals : U32 → Option ConLeche.Expr) (value : U32) :
    ∀ s e depth out x v,
      TermsWF {t with scope := s} env locals →
      SubstMemoWF {t with scope := s} env locals s.subst_cache →
      ExprReads {t with scope := s} env locals e x → ExprReads {t with scope := s} env locals value v →
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        s e value depth = ok out →
      SubstResult t env locals s (x.instantiate1Lift v depth.val) out := by
  partial_induct verified_scope_engine.subst
  intro rec ih s e depth out x v hw hm hr hv h
  dsimp only at h
  obtain ⟨bound, hb, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have hbound := bound_spec hw hr hb
  split at h
  · next hclosed =>
    cases Result.ok_injective h
    rw [instantiate1Lift_closed (by scalar_tac : x.bvarBound ≤ depth.val)]
    exact .keep hw hm hr
  · obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    cases cached with
    | some index =>
      cases Result.ok_injective h
      exact .keep hw hm (hm.sound hr hv hcached)
    | none =>
      obtain ⟨shape, hs, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      apply SubstChoice.finish hr hv (choice := choice) (out := out)
        (by cases choice with
            | inl p => cases p; exact h
            | inr p => exact h)
      have hshape := shape_spec hw hr hs
      cases hshape with
      | @bound index =>
        obtain ⟨⟨replace, j⟩, hi, hc⟩ := bind_eq_ok hc
        obtain hreplace | hkeep := substitution_one_spec hi
        · obtain ⟨rfl, heq⟩ := hreplace
          obtain ⟨⟨result, next⟩, hlift, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc
          have hl := shift_spec t env locals depth s value 0#u32 (result, next) v hw hv hlift
          have hf := shift_scope_frame depth s value 0#u32 (result, next) hlift
          have hm' := hm.mono (scope_extends (t := t) (env := env) hl.extension)
          rw [← hf.subst] at hm'
          refine .done ⟨?_, hm'⟩
          simpa only [ConLeche.Expr.instantiate1Lift, heq, ↓reduceIte,
            show (0#u32 : U32).val = 0 from rfl] using hl
        · obtain ⟨rfl, hne, heq⟩ := hkeep
          cases Result.ok_injective hc
          refine .rebuild hw (.refl _) ?_ hm
          simpa only [ConLeche.Expr.instantiate1Lift, hne, ↓reduceIte, heq,
            show (index.val > depth.val) = (¬ index.val < depth.val) from propext (by omega),
            ite_not, apply_ite] using
              (ShapeReads.bound (t := {t with scope := s}) (env := env) (locals := locals) (i := j))
      | rigid hrigid hx =>
        cases Result.ok_injective hc
        rw [hx.instantiate]
        exact .done (.keep hw hm hr)
      | @app a b A B ha hb =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A v hw hm ha hv hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
        | some ia =>
          obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
          have hB := ih sa b depth (rb, sb) B v hA.wf hA.memo
            (hb.mono (scope_extends hA.extension)) (hv.mono (scope_extends hA.extension)) hcb
          cases rb with
          | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo)
          | some ib =>
            cases Result.ok_injective hc
            exact .rebuild hB.wf (hA.extension.trans hB.extension)
              (.app ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)) hB.memo
      | @lam a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hdepth := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hdepth
          have hnext : next.val = depth.val + 1 := hdepth.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A v hw hm ha hv hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B v hA.wf hA.memo
              (hb.mono (scope_extends hA.extension)) (hv.mono (scope_extends hA.extension)) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo)
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo
              simpa only [ConLeche.Expr.instantiate1Lift, hnext] using
                ShapeReads.lam ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @pi a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hdepth := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hdepth
          have hnext : next.val = depth.val + 1 := hdepth.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A v hw hm ha hv hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B v hA.wf hA.memo
              (hb.mono (scope_extends hA.extension)) (hv.mono (scope_extends hA.extension)) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo)
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo
              simpa only [ConLeche.Expr.instantiate1Lift, hnext] using
                ShapeReads.pi ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @letE a val b A V B ha hval hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add depth 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _) hm)
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hn' := U32.checked_add_bv_spec depth 1#u32
          rw [hn] at hn'
          have hnext : next.val = depth.val + 1 := hn'.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a depth (ra, sa) A v hw hm ha hv hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rv, sv⟩, hcv, hc⟩ := bind_eq_ok hc
            have hV := ih sa val depth (rv, sv) V v hA.wf hA.memo
              (hval.mono (scope_extends hA.extension)) (hv.mono (scope_extends hA.extension)) hcv
            cases rv with
            | none => cases Result.ok_injective hc; exact .done (.none hV.wf (hA.extension.trans hV.extension) hV.memo)
            | some iv =>
              obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
              have hB := ih sv b next (rb, sb) B v hV.wf hV.memo
                (hb.mono (scope_extends (hA.extension.trans hV.extension)))
                (hv.mono (scope_extends (hA.extension.trans hV.extension))) hcb
              cases rb with
              | none =>
                cases Result.ok_injective hc
                exact .done (.none hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) hB.memo)
              | some ib =>
                cases Result.ok_injective hc
                refine .rebuild hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) ?_ hB.memo
                simpa only [ConLeche.Expr.instantiate1Lift, hnext] using
                  ShapeReads.letE ((hA.reads ia rfl).mono (scope_extends (hV.extension.trans hB.extension)))
                    ((hV.reads iv rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @proj n index a nm A hn ha =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A v hw hm ha hv hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
        | some ia =>
          cases Result.ok_injective hc
          exact .rebuild hA.wf hA.extension (.proj hn (hA.reads ia rfl)) hA.memo

end Kernel.Proof.Terms
