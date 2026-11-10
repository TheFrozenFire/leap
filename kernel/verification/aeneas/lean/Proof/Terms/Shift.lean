import Proof.Terms.ScopeResult

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The generated recursive lifting traversal refines con-leche lifting, including representation failure and invariant preservation. -/
theorem shift_spec (t : term.Terms) (env : env.Environment) (locals : U32 → Option ConLeche.Expr) (amount : U32) :
    ∀ s e cutoff out x,
      TermsWF {t with scope := s} env locals → ExprReads {t with scope := s} env locals e x →
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        s e cutoff amount = ok out →
      ScopeResult t env locals s (x.liftLooseBVars amount.val cutoff.val) out := by
  partial_induct verified_scope_engine.shift
  intro rec ih s e cutoff out x hw hr h
  dsimp only at h
  split at h
  · next hz =>
    subst amount
    cases Result.ok_injective h
    simpa only [show (0#u32 : U32).val = 0 from rfl, liftLooseBVars_zero] using ScopeResult.keep hw hr
  · obtain ⟨bound, hb, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have hbound := bound_spec hw hr hb
    split at h
    · next hclosed =>
      cases Result.ok_injective h
      rw [liftLooseBVars_closed (by scalar_tac : x.bvarBound ≤ cutoff.val)]
      exact ScopeResult.keep hw hr
    · obtain ⟨shape, hs, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      apply ScopeChoice.finish (choice := choice) (out := out)
        (by cases choice with
            | inl p => cases p; exact h
            | inr p => exact h)
      have hshape := shape_spec hw hr hs
      cases hshape with
      | @bound index =>
        obtain ⟨shifted, hi, hc⟩ := bind_eq_ok hc
        cases shifted with
        | none => cases Result.ok_injective hc; exact .done (.none hw (.refl _))
        | some j =>
          cases Result.ok_injective hc
          have hv := shifted_index_spec hi
          refine .rebuild hw (.refl _) ?_
          simpa only [ConLeche.Expr.liftLooseBVars, hv, ge_iff_le, ← Nat.not_lt,
            ite_not, apply_ite] using (ShapeReads.bound (t := {t with scope := s}) (env := env) (locals := locals) (i := j))
      | rigid hrigid hx =>
        cases Result.ok_injective hc
        rw [hx.lift]
        exact .done (.keep hw hr)
      | @app a b A B ha hb =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a cutoff (ra, sa) A hw ha hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension)
        | some ia =>
          obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
          have hB := ih sa b cutoff (rb, sb) B hA.wf
            (hb.mono (scope_extends hA.extension)) hcb
          cases rb with
          | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension))
          | some ib =>
            cases Result.ok_injective hc
            exact .rebuild hB.wf (hA.extension.trans hB.extension)
              (.app ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl))
      | @lam a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add cutoff 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _))
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hv := U32.checked_add_bv_spec cutoff 1#u32
          rw [hn] at hv
          have hnext : next.val = cutoff.val + 1 := hv.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a cutoff (ra, sa) A hw ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf
              (hb.mono (scope_extends hA.extension)) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension))
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_
              simpa only [ConLeche.Expr.liftLooseBVars, hnext] using
                ShapeReads.lam ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @pi a b A B ha hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add cutoff 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _))
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hv := U32.checked_add_bv_spec cutoff 1#u32
          rw [hn] at hv
          have hnext : next.val = cutoff.val + 1 := hv.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a cutoff (ra, sa) A hw ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf
              (hb.mono (scope_extends hA.extension)) hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension))
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_
              simpa only [ConLeche.Expr.liftLooseBVars, hnext] using
                ShapeReads.pi ((hA.reads ia rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @letE a v b A V B ha hv hb =>
        simp only [lift, bind_ok] at hc
        cases hn : U32.checked_add cutoff 1#u32 with
        | none => rw [hn] at hc; cases Result.ok_injective hc; exact .done (.none hw (.refl _))
        | some next =>
          rw [hn] at hc
          simp only [bind_ok] at hc
          have hn' := U32.checked_add_bv_spec cutoff 1#u32
          rw [hn] at hn'
          have hnext : next.val = cutoff.val + 1 := hn'.2.1
          obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
          have hA := ih s a cutoff (ra, sa) A hw ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension)
          | some ia =>
            obtain ⟨⟨rv, sv⟩, hcv, hc⟩ := bind_eq_ok hc
            have hV := ih sa v cutoff (rv, sv) V hA.wf
              (hv.mono (scope_extends hA.extension)) hcv
            cases rv with
            | none => cases Result.ok_injective hc; exact .done (.none hV.wf (hA.extension.trans hV.extension))
            | some iv =>
              obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
              have hB := ih sv b next (rb, sb) B hV.wf
                (hb.mono (scope_extends (hA.extension.trans hV.extension))) hcb
              cases rb with
              | none =>
                cases Result.ok_injective hc
                exact .done (.none hB.wf (hA.extension.trans (hV.extension.trans hB.extension)))
              | some ib =>
                cases Result.ok_injective hc
                refine .rebuild hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) ?_
                simpa only [ConLeche.Expr.liftLooseBVars, hnext] using
                  ShapeReads.letE ((hA.reads ia rfl).mono (scope_extends (hV.extension.trans hB.extension)))
                    ((hV.reads iv rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @proj n index a nm A hn ha =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a cutoff (ra, sa) A hw ha hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension)
        | some ia =>
          cases Result.ok_injective hc
          exact .rebuild hA.wf hA.extension (.proj hn (hA.reads ia rfl))

end Kernel.Proof.Terms
