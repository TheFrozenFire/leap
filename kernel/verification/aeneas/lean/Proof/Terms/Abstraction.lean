import Proof.Terms.AbstractResult

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

private theorem source_shape {t env locals s e x shape}
    (hw : ArenaWF s.nodes)
    (hg : ArenaExtends t.scope.nodes s.nodes) (hr : ExprReads t env locals e x)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape s e = ok shape) :
    ShapeReads t env locals shape x := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hi, h⟩ := bind_eq_ok h
  have hindex : (arenaData s.nodes)[e.val]? = some node := by simpa using node_index hi hw
  obtain ⟨stored, hs, hn⟩ := exprReads_node hr
  have he : stored = node := Option.some.inj ((hg _ _ hs).symm.trans hindex)
  subst node
  cases hn with
  | bound => cases Result.ok_injective h; exact .bound
  | free hl => cases Result.ok_injective h; exact .rigid hr (.free _ _)
  | sort hu => cases Result.ok_injective h; exact .rigid hr (.sort _)
  | const hn hu => cases Result.ok_injective h; exact .rigid hr (.const _ _)
  | app ha hb => cases Result.ok_injective h; exact .app ha hb
  | lam ha hb => cases Result.ok_injective h; exact .lam ha hb
  | pi ha hb => cases Result.ok_injective h; exact .pi ha hb
  | letE ha hv hb => cases Result.ok_injective h; exact .letE ha hv hb
  | proj hn ha => cases Result.ok_injective h; exact .proj hn ha
  | nat hn => cases Result.ok_injective h; exact .rigid hr (.lit _)
  | str => cases Result.ok_injective h; exact .rigid hr (.lit _)

private theorem rigid_shape_key {s e key}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape s e = ok (.Rigid key)) : key = e := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, _, h⟩ := bind_eq_ok h
  cases node <;> simp_all [verified_metadata.shape]

/-- The recursive atom closer refines con-leche abstraction when the chosen local has one canonical source handle. Recursive construction retains the source arena and the abstraction memo. -/
theorem close_atom_spec (t : term.Terms) (env : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (target var : U32) (ty : ConLeche.Expr) (ht : FreeTarget t env locals target var ty) :
    ∀ s e depth out x,
      TermsWF {t with scope := s} env locals →
      AbstractMemoWF {t with scope := s} env locals s.abstract_cache →
      ArenaExtends t.scope.nodes s.nodes → ExprReads t env locals e x →
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
        s e target depth = ok out →
      AbstractResult t env locals s (x.abstract1 var.val depth.val) out := by
  partial_induct verified_scope_engine.close_atom
  intro rec ih s e depth out x hw hm hg hr h
  dsimp only at h
  have he : ReadingExtends t {t with scope := s} env env := ⟨hg, .refl _, .refl _⟩
  have hx := hr.mono he
  have hv := ht.reads.mono he
  obtain ⟨mayContain, hmay, h⟩ := bind_eq_ok h
  cases mayContain with
  | false =>
    cases Result.ok_injective h
    rw [ConLeche.Expr.abstract1_of_fvarRange_le x var.val depth.val (may_contain_atom_spec hw hx hv hmay rfl)]
    exact .keep hw hm hx
  | true =>
    obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
    cases cached with
    | some index =>
      cases Result.ok_injective h
      exact .keep hw hm (hm.sound hx hv hcached)
    | none =>
      obtain ⟨shape, hs, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      apply AbstractChoice.finish hx hv (choice := choice) (out := out)
        (by cases choice with
            | inl p => cases p; exact h
            | inr p => exact h)
      have hshape := source_shape hw.nodes hg hr hs
      cases hshape with
      | bound =>
        cases Result.ok_injective hc
        exact .done (.keep hw hm hx)
      | @rigid key x hrigid hxrigid =>
        have hkey := rigid_shape_key hs
        subst key
        simp only at hc
        have habstract := ht.rigid_abstract hr hxrigid depth.val
        split at hc
        · next hne =>
          cases Result.ok_injective hc
          have hne' : e ≠ target := by scalar_tac
          rw [habstract, ite_eq_right hne']
          exact .done (.keep hw hm hx)
        · next heq =>
          cases Result.ok_injective hc
          have heq' : e = target := by scalar_tac
          rw [habstract, ite_eq_left heq']
          exact .rebuild hw (.refl _) .bound hm
      | @app a b A B ha hb =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A hw hm hg ha hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
        | some ia =>
          obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
          have hB := ih sa b depth (rb, sb) B hA.wf hA.memo (hg.trans hA.extension) hb hcb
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
          have hA := ih s a depth (ra, sa) A hw hm hg ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf hA.memo (hg.trans hA.extension) hb hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo)
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo
              simpa only [ConLeche.Expr.abstract1, hnext] using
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
          have hA := ih s a depth (ra, sa) A hw hm hg ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
            have hB := ih sa b next (rb, sb) B hA.wf hA.memo (hg.trans hA.extension) hb hcb
            cases rb with
            | none => cases Result.ok_injective hc; exact .done (.none hB.wf (hA.extension.trans hB.extension) hB.memo)
            | some ib =>
              cases Result.ok_injective hc
              refine .rebuild hB.wf (hA.extension.trans hB.extension) ?_ hB.memo
              simpa only [ConLeche.Expr.abstract1, hnext] using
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
          have hA := ih s a depth (ra, sa) A hw hm hg ha hca
          cases ra with
          | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
          | some ia =>
            obtain ⟨⟨rv, sv⟩, hcv, hc⟩ := bind_eq_ok hc
            have hV := ih sa val depth (rv, sv) V hA.wf hA.memo (hg.trans hA.extension) hval hcv
            cases rv with
            | none => cases Result.ok_injective hc; exact .done (.none hV.wf (hA.extension.trans hV.extension) hV.memo)
            | some iv =>
              obtain ⟨⟨rb, sb⟩, hcb, hc⟩ := bind_eq_ok hc
              have hB := ih sv b next (rb, sb) B hV.wf hV.memo (hg.trans (hA.extension.trans hV.extension)) hb hcb
              cases rb with
              | none =>
                cases Result.ok_injective hc
                exact .done (.none hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) hB.memo)
              | some ib =>
                cases Result.ok_injective hc
                refine .rebuild hB.wf (hA.extension.trans (hV.extension.trans hB.extension)) ?_ hB.memo
                simpa only [ConLeche.Expr.abstract1, hnext] using
                  ShapeReads.letE ((hA.reads ia rfl).mono (scope_extends (hV.extension.trans hB.extension)))
                    ((hV.reads iv rfl).mono (scope_extends hB.extension)) (hB.reads ib rfl)
      | @proj n index a nm A hn ha =>
        obtain ⟨⟨ra, sa⟩, hca, hc⟩ := bind_eq_ok hc
        have hA := ih s a depth (ra, sa) A hw hm hg ha hca
        cases ra with
        | none => cases Result.ok_injective hc; exact .done (.none hA.wf hA.extension hA.memo)
        | some ia =>
          cases Result.ok_injective hc
          exact .rebuild hA.wf hA.extension (.proj hn (hA.reads ia rfl)) hA.memo


end Kernel.Proof.Terms
