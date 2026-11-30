import Probe.StepEval
import Metalean.Semantics.Inversion
import Metalean.Semantics.Soundness

/-!
# Step Proofs 19–26: `infer`, `infer_compound`, and their 6 closure wrappers
-/

open Aeneas Aeneas.Std Aeneas.Std.Result
open Metalean
open Probe.Mutual

namespace Probe

/-! ### Shared helpers for `StepInfer` -/

private theorem rename_zero_eq_wkClosed {ζ : Sigs} {ℓ : Nat} (r : Expr ζ ℓ 0) :
    ∀ {n : Nat} (ρ : Ren 0 n), r.rename ρ = r.wkClosed := by
  intro n; induction n with
  | zero =>
    intro ρ; simp only [Expr.wkClosed]
    have : ρ = Ren.id := by funext i; exact Fin.elim0 i
    rw [this, Expr.rename_id]
  | succ n ih =>
    intro ρ
    simp only [Expr.wkClosed, ← ih (fun i => Fin.elim0 i), Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext i; exact Fin.elim0 i

private theorem subst_zero_eq_wkClosed {ζ : Sigs} {ℓ n : Nat} (r : Expr ζ ℓ 0) (σ : Subst ζ ℓ 0 n) :
    r.subst σ = r.wkClosed := by
  have h1 : ∀ {m : Nat} (σ' : Subst ζ ℓ 0 m), r.subst σ' = r.rename (fun i => Fin.elim0 i) := by
    intro m σ'
    rw [← Expr.subst_id (r.rename (fun i => Fin.elim0 i)), Expr.rename_subst]
    congr 1; funext i; exact Fin.elim0 i
  rw [h1 σ, rename_zero_eq_wkClosed]

theorem repR_of_sort {W : EvalWorld} {s : Kernel.nbe.Store} {n : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {T : Expr W.ζ W.ps.length n} {l : U32}
    (hv : v.val < s.vals.val.length) (hval : (s.vals.val[v.val]'hv).val = .«Sort» l)
    (hr : RepR W s Γ v T) :
    ∃ u, T = .sort u ∧ UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u := by
  cases hr with
  | sort _ hval' hu => rw [hval] at hval'; cases hval'; exact ⟨_, rfl, hu⟩
  | var _ _ hval' _ | pi _ hval' _ _ _ _ _ | lam _ hval' _ _ _ _ _ | lamType _ hval' _ _ _ _ _ _ =>
    rw [hval] at hval'; cases hval'

theorem map_err_ok_inv {T E F O : Type}
    {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {v : T}
    (h : core.result.Result.map_err inst r op = Result.ok (.Ok v)) :
    r = .Ok v := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok x => have := Result.ok_injective h; cases this; rfl
  | Err e =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have := Result.ok_injective h; cases this

theorem engineMetas_eq_of_loose {e₁ e₂ : Kernel.nbe.Engine} (h : EngineExtendsLoose e₁ e₂) :
    engineMetas e₂ = engineMetas e₁ := by
  unfold engineMetas; rw [h.metaEq, h.tEq]

private theorem eval_var_whnf {W : EvalWorld} {s : Kernel.nbe.Store} {env e : U32}
    (hvar : ∀ i u, LooseIn W.nodes e i → EnvChainGet s.envs.val env i u →
      ∃ (hu : u.val < s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal s dv) :
    ∀ i u, LooseIn W.nodes e i → EnvChainGet s.envs.val env i u → IsCutWhnfVal s u := by
  intro i u hli hgu
  obtain ⟨hu, lvl, dv, hval, _⟩ := hvar i u hli hgu
  exact ⟨hu, by rw [hval]⟩

private theorem uLevels_len_mono {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    (hinv₁ : StoreInv W s₁) (hinv₂ : StoreInv W s₂) (hext : StoreExtends s₁ s₂) :
    s₁.u.levels.tail.val.length ≤ s₂.u.levels.tail.val.length := by
  by_contra hlt
  have hlt' := Nat.lt_of_not_le hlt
  have h1 : arenaCell s₁.u.levels s₂.u.levels.tail.val.length =
      some (s₁.u.levels.tail.val[s₂.u.levels.tail.val.length]'hlt') := by
    rw [uLevels_inMem_arenaCell hinv₁.uLevelsInMem, List.getElem?_eq_getElem hlt']
  have h2 := hext.uLevelsExt _ _ h1
  rw [uLevels_inMem_arenaCell hinv₂.uLevelsInMem, List.getElem?_eq_none (Nat.le_refl _)] at h2
  cases h2

/-- Helper for `infer_compound.{closure, closure_2}` (extend `env` with `x`, then `infer true`). -/
private theorem infer_under_body_aux {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f)
    {env body : U32} {en en' : Kernel.nbe.Engine} {x : Kernel.nbe.V}
    {res : core.result.Result Kernel.nbe.V Kernel.nbe.Failure}
    (hwf : EngineWF W en)
    (hbd : ∃ k bd, k + (bd + 1) ≤ 63 ∧ ConsChainEnv en.s.envs.val env k ∧ CutExprClosedComp (engineMetas en) W.nodes bd body)
    (hx : ∃ (hx : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
      (en.s.vals.val[x.val]'hx).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv)
    (hvar : ∀ i u, LooseIn W.nodes body (i + 1) → EnvChainGet en.s.envs.val env i u →
      ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv)
    (h : (do let (inner, en1) ← en.extend env x; proj_infer f en1 true inner body) = Result.ok (res, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    (∀ v, res = .Ok v →
      ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
        {D : Expr W.ζ W.ps.length n}
        {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n},
        en.d.val = n + 1 →
        W.E[Γ.snoc D] ⊢ ok →
        ConsChainEnv en.s.envs.val env k →
        CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
        (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
          (∃ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) ∧
          (∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u → RepR W en.s Γ u (σ i))) →
        (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
          ∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u →
            ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
              (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl ty) 0#u32 ∧
              σ i = .var ⟨lvl.val, hlvl⟩ ∧ RepR W en.s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)) →
        (∃ (hx' : x.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
          (en.s.vals.val[x.val]'hx').val = .Neutral (.Var lvl dv) 0#u32 ∧
          lvl.val = n ∧ RepR W en.s Γ dv D) →
        ∃ B, W.E[Γ.snoc D] ⊢ b.subst σ.lift : B ∧ RepR W en'.s (Γ.snoc D) v B) := by
  obtain ⟨k₀, bd, hk₀, hcc₀, hcb⟩ := hbd
  obtain ⟨hx_lt, xlvl, xdv, hx_val, hxdv⟩ := hx
  obtain ⟨⟨inner, en1⟩, hext_e, h⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hcc2, hget0, hgetS, hgetS_inv⟩ := engine_extend_spec hwf (by omega) hcc₀ hx_lt hext_e
  have hvar1 : ∀ i u, LooseIn W.nodes body i → EnvChainGet en1.s.envs.val inner i u →
      ∃ (hu : u.val < en1.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en1.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en1.s dv := by
    intro i u hli hgu
    cases i with
    | zero =>
      rw [EnvChainGet.functional hgu hget0]
      exact ⟨Nat.lt_of_lt_of_le hx_lt hext1.store.valsLen, xlvl, xdv,
        (hext1.store.valsSame x.val hx_lt).trans hx_val, hxdv.mono hext1.store⟩
    | succ j =>
      obtain ⟨hu, lvl, dv, hval, hdv⟩ := hvar j u hli (hgetS_inv j u hgu)
      exact ⟨Nat.lt_of_lt_of_le hu hext1.store.valsLen, lvl, dv,
        (hext1.store.valsSame u.val hu).trans hval, hdv.mono hext1.store⟩
  have hinf := ih.infer en1 true inner body hwf1
    ⟨k₀ + 1, bd, by omega, hcc2, engineMetas_eq_of_loose hext1.toLoose ▸ hcb⟩ hvar1 res en' h
  obtain ⟨hext2, hwf2, hok2⟩ := hinf
  refine ⟨hext1.trans hext2, hwf2, fun v hv {k n Γ D b σ} hd_eq hΓD hcc hden h1 h2 hx_ty => ?_⟩
  have hk_eq : k = k₀ := consChainEnv_len_eq hcc hcc₀
  subst hk_eq
  obtain ⟨hx_lt', lvl, dv, hx_val', hlvl_eq, hrep_dv⟩ := hx_ty
  have hx_ne : x ≠ Kernel.nbe.UNUSED := ne_unused_of_val_var hwf.storeInv hx_lt' hx_val'
  have hbr : EnvBoundRep W en1.s (Γ.snoc D) inner (k + 1) body σ.lift := by
    intro i
    refine Fin.lastCases (fun hli => ?_) (fun j hli => ?_) i
    · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
      rw [h0] at hli ⊢
      refine ⟨⟨x, hget0, hx_ne⟩, fun u hgu => ?_⟩
      rw [EnvChainGet.functional hgu hget0]
      simp only [Subst.lift_last]
      have hfn : Fin.last n = (⟨lvl.val, by omega⟩ : Var (n + 1)) := Fin.ext hlvl_eq.symm
      rw [hfn]
      refine .var (Nat.lt_of_lt_of_le hx_lt' hext1.store.valsLen) (by omega)
        ((hext1.store.valsSame x.val hx_lt').trans hx_val') ?_
      rw [← hfn, Ctx.get_last]
      exact RepR.wk D (RepR.mono hext1.store hrep_dv)
    · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
        have := j.isLt; simp only [Fin.val_castSucc]; omega
      rw [hidx] at hli ⊢
      obtain ⟨⟨w, hgw, hne_w⟩, hrep_w⟩ := h1 j hli
      refine ⟨⟨w, hgetS _ w hgw, hne_w⟩, fun u hgu => ?_⟩
      rw [EnvChainGet.functional hgu (hgetS _ w hgw), Subst.lift_castSucc]
      exact RepR.wk D (RepR.mono hext1.store (hrep_w w hgw))
  have hbt : EnvBoundTyped W en1.s (Γ.snoc D) inner (k + 1) body σ.lift := by
    intro i
    refine Fin.lastCases (fun hli u hgu => ?_) (fun j hli u hgu => ?_) i
    · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
      rw [h0] at hli hgu
      rw [EnvChainGet.functional hgu hget0]
      refine ⟨Nat.lt_of_lt_of_le hx_lt' hext1.store.valsLen, lvl, dv, by omega,
        (hext1.store.valsSame x.val hx_lt').trans hx_val',
        by rw [Subst.lift_last]; congr 1; exact Fin.ext hlvl_eq.symm, ?_⟩
      have hfn : (⟨lvl.val, by omega⟩ : Var (n + 1)) = Fin.last n := Fin.ext hlvl_eq
      rw [hfn, Ctx.get_last]
      exact RepR.wk D (RepR.mono hext1.store hrep_dv)
    · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
        have := j.isLt; simp only [Fin.val_castSucc]; omega
      rw [hidx] at hli hgu
      obtain ⟨⟨w, hgw, _⟩, _⟩ := h1 j hli
      rw [EnvChainGet.functional hgu (hgetS _ w hgw)]
      obtain ⟨hw, lvl', ty, hlvl', hw_val, hσj, hrep_ty⟩ := h2 j hli w hgw
      refine ⟨Nat.lt_of_lt_of_le hw hext1.store.valsLen, lvl', ty, by omega,
        (hext1.store.valsSame w.val hw).trans hw_val,
        by rw [Subst.lift_castSucc, hσj]; simp [Expr.wk, hlvl'], ?_⟩
      have hcs : Ctx.get ⟨lvl'.val, by omega⟩ (Γ.snoc D) = (Ctx.get ⟨lvl'.val, hlvl'⟩ Γ).wk :=
        Ctx.get_castSucc Γ D ⟨lvl'.val, hlvl'⟩
      rw [hcs]
      exact RepR.wk D (RepR.mono hext1.store hrep_ty)
  exact ((hok2 v hv).1 (by rw [hext1.dEq]; exact hd_eq) hΓD hcc2 hden hbr hbt).1 rfl

/-! ### 19–21. `infer_c`, `infer_c1`, `infer_c2` -/

theorem step_infer_c_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCSpec W (fun p => (true, p.1, p.2)) (step_infer_c f) := by
  intro ⟨env, e⟩ en hwf hbd hlp hvar res en' h
  exact ih.infer_compound en true env e hwf hbd hlp hvar res en' h

theorem step_infer_c1_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCSpec W id (step_infer_c1 f) := by
  intro ⟨chk, env, e⟩ en hwf hbd hlp hvar res en' h
  exact ih.infer_compound en chk env e hwf hbd hlp hvar res en' h

theorem step_infer_c2_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCSpec W id (step_infer_c2 f) := by
  intro ⟨chk, env, e⟩ en hwf hbd hlp hvar res en' h
  exact ih.infer_compound en chk env e hwf hbd hlp hvar res en' h

/-! ### 22–24. `infer_compound_c`, `infer_compound_c2`, `infer_compound_c4` -/

theorem step_infer_compound_c_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCompPairCSpec W id (step_infer_compound_c f) := by
  intro ⟨env, body⟩ en x hwf hbd hx hvar res en' h
  exact infer_under_body_aux ih hwf hbd hx hvar h

theorem step_infer_compound_c2_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCompPairCSpec W id (step_infer_compound_c2 f) := by
  intro ⟨env, body⟩ en x hwf hbd hx hvar res en' h
  exact infer_under_body_aux ih hwf hbd hx hvar h

theorem step_infer_compound_c4_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCompC4Spec W (step_infer_compound_c4 f) := by
  intro env chk body en x hwf ⟨k₀, bd, hk₀, hcc₀, hcb⟩ ⟨hx_lt, xlvl, xdv, hx_val, hxdv⟩ hvar res en' h
  unfold step_infer_compound_c4 at h
  obtain ⟨⟨inner, en1⟩, hext_e, h⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hcc2, hget0, hgetS, hgetS_inv⟩ := engine_extend_spec hwf (by omega) hcc₀ hx_lt hext_e
  have hvar1 : ∀ i u, LooseIn W.nodes body i → EnvChainGet en1.s.envs.val inner i u →
      ∃ (hu : u.val < en1.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
        (en1.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en1.s dv := by
    intro i u hli hgu
    cases i with
    | zero =>
      rw [EnvChainGet.functional hgu hget0]
      exact ⟨Nat.lt_of_lt_of_le hx_lt hext1.store.valsLen, xlvl, xdv,
        (hext1.store.valsSame x.val hx_lt).trans hx_val, hxdv.mono hext1.store⟩
    | succ j =>
      obtain ⟨hu, lvl, dv, hval, hdv⟩ := hvar j u hli (hgetS_inv j u hgu)
      exact ⟨Nat.lt_of_lt_of_le hu hext1.store.valsLen, lvl, dv,
        (hext1.store.valsSame u.val hu).trans hval, hdv.mono hext1.store⟩
  obtain ⟨⟨r0, en2⟩, hinf, h⟩ := bind_eq_ok h
  obtain ⟨hext2, hwf2, hok2⟩ := ih.infer en1 chk inner body hwf1
    ⟨k₀ + 1, bd, by omega, hcc2, engineMetas_eq_of_loose hext1.toLoose ▸ hcb⟩ hvar1 r0 en2 hinf
  cases r0 with
  | Err e1 =>
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext1.trans hext2, hwf2, fun _ hc => by cases hc⟩
  | Ok v0 =>
    have hwh0 : IsCutWhnfVal en2.s v0 := (hok2 v0 rfl).2.2.2.2.2 hvar1
    obtain ⟨hext3, hwf3, hok3⟩ := ih.source_sort_level en2 v0 inner body hwf2 hwh0 res en' h
    refine ⟨(hext1.trans hext2).trans hext3, hwf3, fun l hl => ?_⟩
    obtain ⟨hv0_lt, hv0_sort⟩ := hok3 l hl
    refine ⟨hwf3.storeInv.sortLevelsInBounds v0.val hv0_lt l hv0_sort, fun {k n Γ D b σ} hd_eq hΓD hcc hden h1 h2 hx_ty => ?_⟩
    have hk_eq : k = k₀ := consChainEnv_len_eq hcc hcc₀
    subst hk_eq
    obtain ⟨hx_lt', lvl, dv, hx_val', hlvl_eq, hrep_dv⟩ := hx_ty
    have hx_ne : x ≠ Kernel.nbe.UNUSED := ne_unused_of_val_var hwf.storeInv hx_lt' hx_val'
    have hbr : EnvBoundRep W en1.s (Γ.snoc D) inner (k + 1) body σ.lift := by
      intro i
      refine Fin.lastCases (fun hli => ?_) (fun j hli => ?_) i
      · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
        rw [h0] at hli ⊢
        refine ⟨⟨x, hget0, hx_ne⟩, fun u hgu => ?_⟩
        rw [EnvChainGet.functional hgu hget0]
        simp only [Subst.lift_last]
        have hfn : Fin.last n = (⟨lvl.val, by omega⟩ : Var (n + 1)) := Fin.ext hlvl_eq.symm
        rw [hfn]
        refine .var (Nat.lt_of_lt_of_le hx_lt' hext1.store.valsLen) (by omega)
          ((hext1.store.valsSame x.val hx_lt').trans hx_val') ?_
        rw [← hfn, Ctx.get_last]
        exact RepR.wk D (RepR.mono hext1.store hrep_dv)
      · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
          have := j.isLt; simp only [Fin.val_castSucc]; omega
        rw [hidx] at hli ⊢
        obtain ⟨⟨w, hgw, hne_w⟩, hrep_w⟩ := h1 j hli
        refine ⟨⟨w, hgetS _ w hgw, hne_w⟩, fun u hgu => ?_⟩
        rw [EnvChainGet.functional hgu (hgetS _ w hgw), Subst.lift_castSucc]
        exact RepR.wk D (RepR.mono hext1.store (hrep_w w hgw))
    have hbt : EnvBoundTyped W en1.s (Γ.snoc D) inner (k + 1) body σ.lift := by
      intro i
      refine Fin.lastCases (fun hli u hgu => ?_) (fun j hli u hgu => ?_) i
      · have h0 : k + 1 - 1 - (Fin.last k).val = 0 := by simp
        rw [h0] at hli hgu
        rw [EnvChainGet.functional hgu hget0]
        refine ⟨Nat.lt_of_lt_of_le hx_lt' hext1.store.valsLen, lvl, dv, by omega,
          (hext1.store.valsSame x.val hx_lt').trans hx_val',
          by rw [Subst.lift_last]; congr 1; exact Fin.ext hlvl_eq.symm, ?_⟩
        have hfn : (⟨lvl.val, by omega⟩ : Var (n + 1)) = Fin.last n := Fin.ext hlvl_eq
        rw [hfn, Ctx.get_last]
        exact RepR.wk D (RepR.mono hext1.store hrep_dv)
      · have hidx : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
          have := j.isLt; simp only [Fin.val_castSucc]; omega
        rw [hidx] at hli hgu
        obtain ⟨⟨w, hgw, _⟩, _⟩ := h1 j hli
        rw [EnvChainGet.functional hgu (hgetS _ w hgw)]
        obtain ⟨hw, lvl', ty, hlvl', hw_val, hσj, hrep_ty⟩ := h2 j hli w hgw
        refine ⟨Nat.lt_of_lt_of_le hw hext1.store.valsLen, lvl', ty, by omega,
          (hext1.store.valsSame w.val hw).trans hw_val,
          by rw [Subst.lift_castSucc, hσj]; simp [Expr.wk, hlvl'], ?_⟩
        have hcs : Ctx.get ⟨lvl'.val, by omega⟩ (Γ.snoc D) = (Ctx.get ⟨lvl'.val, hlvl'⟩ Γ).wk :=
          Ctx.get_castSucc Γ D ⟨lvl'.val, hlvl'⟩
        rw [hcs]
        exact RepR.wk D (RepR.mono hext1.store hrep_ty)
    have htyp := (hok2 v0 rfl).1 (by rw [hext1.dEq]; exact hd_eq) hΓD hcc2 hden hbr hbt
    have mkSort : ∀ T, W.E[Γ.snoc D] ⊢ b.subst σ.lift : T → RepR W en2.s (Γ.snoc D) v0 T →
        ∃ u, UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l u ∧
          W.E[Γ.snoc D] ⊢ b.subst σ.lift : .sort u := by
      intro T hT hrep
      obtain ⟨u, rfl, hu⟩ := repR_of_sort hv0_lt hv0_sort (RepR.mono hext3.store hrep)
      exact ⟨u, hu, hT⟩
    exact ⟨fun hc => let ⟨T, hT, hr⟩ := htyp.1 hc; mkSort T hT hr,
           fun hex => let ⟨T, hT, hr⟩ := htyp.2 hex; mkSort T hT hr⟩

/-! ### 25. `infer_compound` -/

theorem step_infer_compound_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferCompSpec W (step_infer_compound f) := by
  intro en chk env e hwf ⟨k₀, bd, hk₀, hcc₀, hce⟩ hlp hvar res en' h
  unfold step_infer_compound at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hW := view_node_spec hwf hnd
  rcases hlp with ⟨dom, body, hlam | hpi⟩
  · -- Lam dom body
    rw [hlam] at hW; cases hW
    cases hce with
    | bound hn | sort hn | pi hn _ _ _ => rw [hlam] at hn; cases hn
    | @lam bd' _ d' b' hln hcl hcd hcb =>
      rw [hlam] at hln; cases hln
      have hvar_dom : ∀ i u, LooseIn W.nodes dom i → EnvChainGet en.s.envs.val env i u →
          ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv :=
        fun i u hli => hvar i u (.lamDom hlam hli)
      have hvar_body : ∀ i u, LooseIn W.nodes body (i + 1) → EnvChainGet en.s.envs.val env i u →
          ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv :=
        fun i u hli => hvar i u (.lamBody hlam hli)
      obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
      have hs0_spec : match s0 with
          | .inr p => p = (res, en') → EngineExtends en en' ∧ EngineWF W en' ∧ ∀ v, res = .Ok v → False
          | .inl (en1, dom1, body1) =>
            dom1 = dom ∧ body1 = body ∧ EngineExtends en en1 ∧ EngineWF W en1 ∧
            (chk = true → ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
              {d : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
              en.d.val = n → W.E[Γ] ⊢ ok → ConsChainEnv en.s.envs.val env k →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom d →
              EnvBoundRep W en.s Γ env k dom σ → EnvBoundTyped W en.s Γ env k dom σ →
              ∃ u, W.E[Γ] ⊢ d.subst σ : .sort u) := by
        cases chk
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs0
          have := Result.ok_injective hs0; subst this
          exact ⟨rfl, rfl, .refl en, hwf, fun hc => by cases hc⟩
        · simp only [↓reduceIte] at hs0
          obtain ⟨⟨r1, en1⟩, hinf1, hs0⟩ := bind_eq_ok hs0
          obtain ⟨he1, hwf1, hok1⟩ := ih.infer en true env dom hwf ⟨k₀, bd', by omega, hcc₀, hcd⟩ hvar_dom r1 en1 hinf1
          cases r1 with
          | Err e1 =>
            have := Result.ok_injective hs0; subst this
            intro hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨he1, hwf1, fun _ hc => by cases hc⟩
          | Ok v1 =>
            obtain ⟨⟨r2, en2⟩, hsl, hs0⟩ := bind_eq_ok hs0
            obtain ⟨he2, hwf2, hok2⟩ := ih.source_sort_level en1 v1 env dom hwf1 ((hok1 v1 rfl).2.2.2.2.2 hvar_dom) r2 en2 hsl
            cases r2 with
            | Err e2 =>
              have := Result.ok_injective hs0; subst this
              intro hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              exact ⟨he1.trans he2, hwf2, fun _ hc => by cases hc⟩
            | Ok l2 =>
              have := Result.ok_injective hs0; subst this
              refine ⟨rfl, rfl, he1.trans he2, hwf2, fun _ {_ _ Γ d σ} hd hΓ hcc hden hbr hbt => ?_⟩
              obtain ⟨T, hT, hrep⟩ := ((hok1 v1 rfl).1 hd hΓ hcc hden hbr hbt).1 rfl
              obtain ⟨hv1, hv1_sort⟩ := hok2 l2 rfl
              obtain ⟨u, rfl, _⟩ := repR_of_sort hv1 hv1_sort (RepR.mono he2.store hrep)
              exact ⟨u, hT⟩
      cases s0 with
      | inr p =>
        have hp := Result.ok_injective h
        obtain ⟨he, hwf', hno⟩ := hs0_spec hp
        exact ⟨he, hwf', fun v hv => (hno v hv).elim⟩
      | inl t =>
        obtain ⟨en1, dom1, body1⟩ := t
        obtain ⟨hdom1, hbody1, he1, hwf1, hdom_ty⟩ := hs0_spec; subst dom1; subst body1
        change (do
          let (r, self2) ← proj_eval f en1 env dom
          match r with
          | core.result.Result.Ok val =>
            if chk then do
              let (result, self3) ← Kernel.nbe.Engine.under { call_once := proj_infer_compound_c2 f } self2 val (env, body)
              let r1 ← core.result.Result.map_err Kernel.nbe.Engine.infer_compound.closure_3.Insts.CoreOpsFunctionFnOnceTupleFailureFailure result e
              match r1 with
              | core.result.Result.Ok _ => do
                let (v1, self4) ← self3.push (Kernel.nbe.Val.LamType val env body)
                Result.ok (core.result.Result.Ok v1, self4)
              | core.result.Result.Err _ => Result.ok (r1, self3)
            else do
              let (v1, self3) ← self2.push (Kernel.nbe.Val.LamType val env body)
              Result.ok (core.result.Result.Ok v1, self3)
          | core.result.Result.Err _ => Result.ok (r, self2)) = Result.ok (res, en') at h
        obtain ⟨⟨r2, en2⟩, heval, h⟩ := bind_eq_ok h
        obtain ⟨he2, hwf2, hok2⟩ := ih.eval en1 env dom hwf1 ⟨bd', engineMetas_eq_of_loose he1.toLoose ▸ hcd⟩ ⟨k₀, hcc₀.mono he1.store⟩ r2 en2 heval
        cases r2 with
        | Err e2 =>
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨he1.trans he2, hwf2, fun _ hc => by cases hc⟩
        | Ok val =>
          have hwh_val : IsCutWhnfVal en2.s val := (hok2 val rfl).2 (fun i u hli hgu =>
            (eval_var_whnf hvar_dom i u hli (envChainGet_restrict hwf.storeInv he1.store (consChainEnv_in_bounds hcc₀) hgu).1).mono he1.store)
          have finish_push : ∀ (en3 : Kernel.nbe.Engine) (he3 : EngineExtends en2 en3) (hwf3 : EngineWF W en3)
              (hbody_chk : chk = true → ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
                {D : Expr W.ζ W.ps.length n} {b : Expr W.ζ W.ps.length (k + 1)} {σ : Subst W.ζ W.ps.length k n},
                en.d.val = n → W.E[Γ.snoc D] ⊢ ok → ConsChainEnv en.s.envs.val env k →
                CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
                (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                  (∃ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) ∧
                  (∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u → RepR W en.s Γ u (σ i))) →
                (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
                  ∀ u, EnvChainGet en.s.envs.val env (k - 1 - i.val) u →
                    ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (ty : Kernel.nbe.V) (hlvl : lvl.val < n),
                      (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl ty) 0#u32 ∧
                      σ i = .var ⟨lvl.val, hlvl⟩ ∧ RepR W en.s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ)) →
                RepR W en2.s Γ val D →
                ∃ B, W.E[Γ.snoc D] ⊢ b.subst σ.lift : B)
              {v1 : Kernel.nbe.V} {en4 : Kernel.nbe.Engine},
              en3.push (.LamType val env body) = Result.ok (v1, en4) →
              InferPost W en en4 chk env e (.Ok v1) := by
            intro en3 he3 hwf3 hbody_chk v1 en4 hpush
            have hacyc : val.val < en3.s.vals.val.length ∧
                ∀ i u, EnvChainGet en3.s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < en3.s.vals.val.length :=
              ⟨Nat.lt_of_lt_of_le hwh_val.1 he3.store.valsLen, fun i u hgu hne =>
                envNodesInv_get hwf3.storeInv (hcc₀.mono ((he1.store.trans he2.store).trans he3.store)) hgu hne⟩
            obtain ⟨he4, hwf4, hv1, hv1_val⟩ := engine_push_spec hwf3 hacyc
              (consChainEnv_in_bounds (hcc₀.mono ((he1.store.trans he2.store).trans he3.store))) (fun _ h => by cases h) hpush
            have he_all := ((he1.trans he2).trans he3).trans he4
            refine ⟨he_all, hwf4, fun v hv0 => ?_⟩
            cases hv0
            have hlt_lam : ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
                {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
                en.d.val = n → W.E[Γ] ⊢ ok → ConsChainEnv en.s.envs.val env k →
                CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
                EnvBoundRep W en.s Γ env k e σ → EnvBoundTyped W en.s Γ env k e σ →
                (chk = true → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en4.s Γ v1 T) ∧
                ((∃ T₀, W.E[Γ] ⊢ r.subst σ : T₀) → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en4.s Γ v1 T) := by
              intro k n Γ r σ hd_eq hΓ hcc hden hbr hbt
              cases hden with
              | bound _ hnl | sort hnl _ | pi hnl _ _ => rw [hlam] at hnl; cases hnl
              | @lam _ _ _ _ d b hnl hdd hdb =>
                rw [hlam] at hnl; cases hnl
                have hbr_d : EnvBoundRep W en.s Γ env k dom σ := fun i hli => hbr i (.lamDom hlam hli)
                have hbt_d : EnvBoundTyped W en.s Γ env k dom σ := fun i hli => hbt i (.lamDom hlam hli)
                have hrep_d : RepR W en2.s Γ val (d.subst σ) := (hok2 val rfl).1 (hcc.mono he1.store) hdd (fun i hli =>
                  let h1 := hbr_d i hli
                  ⟨⟨h1.1.choose, h1.1.choose_spec.1.mono he1.store, h1.1.choose_spec.2⟩,
                   fun u hgu => RepR.mono he1.store (h1.2 u (envChainGet_restrict hwf.storeInv he1.store (consChainEnv_in_bounds hcc) hgu).1)⟩)
                have mkLam : ∀ (uD : Level W.ps.length) (B : Expr W.ζ W.ps.length (n + 1)),
                    W.E[Γ] ⊢ d.subst σ : .sort uD → W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : B →
                    ∃ T, W.E[Γ] ⊢ (Expr.lam d b).subst σ : T ∧ RepR W en4.s Γ v1 T := by
                  intro uD B hD hB
                  obtain ⟨uB, hBty⟩ := Defeq.regular hB
                  refine ⟨.forallE (d.subst σ) B, DefeqR.lamDF hD hBty hBty hB hB, ?_⟩
                  exact .lamType hv1 hv1_val (hcc.mono he_all.store)
                    (RepR.mono (he3.store.trans he4.store) hrep_d) hdb
                    (fun i hli => let h1 := (hbr i (.lamBody hlam hli)).1; ⟨h1.choose, h1.choose_spec.1.mono he_all.store, h1.choose_spec.2⟩)
                    (fun i hli u hgu => RepR.mono he_all.store ((hbr i (.lamBody hlam hli)).2 u (envChainGet_restrict hwf.storeInv he_all.store (consChainEnv_in_bounds hcc) hgu).1))
                    hB
                refine ⟨fun hc => ?_, fun ⟨T₀, hT0⟩ => ?_⟩
                · obtain ⟨uD, hD⟩ := hdom_ty hc hd_eq hΓ hcc hdd hbr_d hbt_d
                  have hΓD : W.E[Γ.snoc (d.subst σ)] ⊢ ok := .snoc hΓ ⟨uD, hD⟩
                  obtain ⟨B, hB⟩ := hbody_chk hc hd_eq hΓD hcc hdb
                    (fun i hli => hbr i (.lamBody hlam hli))
                    (fun i hli => hbt i (.lamBody hlam hli)) hrep_d
                  exact mkLam uD B hD hB
                · obtain ⟨B, hB, hteq⟩ := DefeqR.lam_inv hT0 hΓ
                  obtain ⟨⟨uD, hD⟩, _⟩ := DefeqR.forallE_inv (TypeEq.right hteq).choose_spec
                  exact mkLam uD B hD hB
            refine ⟨hlt_lam,
              fun _ hn => (by rw [hlam] at hn; cases hn),
              fun _ _ hn => (by rw [hlam] at hn; cases hn),
              fun d' b' hn => (by
                rw [hlam] at hn; cases hn
                refine ⟨hv1, val, env, Or.inl rfl, hv1_val, hwh_val.mono (he3.store.trans he4.store), ?_⟩
                intro n' Γ' d₀ hroot hd₀
                have hrep0 : RepR W en2.s Γ' val (d₀.subst (fun i => Fin.elim0 i)) :=
                  (hok2 val rfl).1 (Γ := Γ') (σ := fun i => Fin.elim0 i)
                    (hroot ▸ root_consChain hwf1.storeInv) hd₀ (fun i => Fin.elim0 i)
                have hsub : d₀.subst (fun i => Fin.elim0 i) = d₀.wkClosed (n := n') :=
                  subst_zero_eq_wkClosed d₀ _
                rw [hsub] at hrep0; exact RepR.mono (he3.store.trans he4.store) hrep0),
              fun hn => (by rw [hlam] at hn; cases hn),
              fun _ => ⟨hv1, by rw [hv1_val]; trivial⟩⟩
          cases chk
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨⟨v1, en3⟩, hpush, h⟩ := bind_eq_ok h
            have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact finish_push en2 (.refl en2) hwf2 (fun hc => by cases hc) hpush
          · simp only [↓reduceIte] at h
            obtain ⟨⟨result, en3⟩, hunder, h⟩ := bind_eq_ok h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
            have hwf_c2 : ∀ en0 x res0 en0', EngineWF W en0 → EngineExtendsLoose en2 en0 →
                en0.d.val = en2.d.val + 1 →
                (∃ hx : x.val < en0.s.vals.val.length, (en0.s.vals.val[x.val]'hx).val = .Neutral (.Var en2.d val) 0#u32) →
                proj_infer_compound_c2 f (env, body) (en0, x) = Result.ok (res0, en0') →
                EngineExtends en0 en0' ∧ EngineWF W en0' := by
              intro en0 x res0 en0' hwf0 he0 _ ⟨hx0, hx0_val⟩ hc0
              have he0_all := (he1.toLoose.trans he2.toLoose).trans he0
              have hres0 := ih.infer_compound_c2 (env, body) en0 x hwf0
                ⟨k₀, bd', by omega, hcc₀.mono he0_all.store, engineMetas_eq_of_loose he0_all ▸ hcb⟩
                ⟨hx0, en2.d, val, hx0_val, hwh_val.mono he0.store⟩
                (fun i u hli hgu => by
                  obtain ⟨hu, lvl, dv, hvu, hdv⟩ := hvar_body i u hli (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc₀) hgu).1
                  exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, dv, (he0_all.store.valsSame u.val hu).trans hvu, hdv.mono he0_all.store⟩)
                res0 en0' hc0
              exact ⟨hres0.1, hres0.2.1⟩
            obtain ⟨he3, hwf3, hok3⟩ := engine_under_spec hwf2 hwh_val.1 hwf_c2 hunder
            cases r1 with
            | Err e1 =>
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨(he1.trans he2).trans he3, hwf3, fun _ hc => by cases hc⟩
            | Ok v_body =>
              obtain ⟨⟨v1, en4⟩, hpush, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have hres_ok := map_err_ok_inv hr1
              obtain ⟨en0, x, en0', he0, hwf0, hd0, ⟨hx0, hx0_val⟩, hc0, _, _⟩ := hok3 v_body hres_ok
              have he0_all := (he1.toLoose.trans he2.toLoose).trans he0
              have hres0 := ih.infer_compound_c2 (env, body) en0 x hwf0
                ⟨k₀, bd', by omega, hcc₀.mono he0_all.store, engineMetas_eq_of_loose he0_all ▸ hcb⟩
                ⟨hx0, en2.d, val, hx0_val, hwh_val.mono he0.store⟩
                (fun i u hli hgu => by
                  obtain ⟨hu, lvl, dv, hvu, hdv⟩ := hvar_body i u hli (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc₀) hgu).1
                  exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, dv, (he0_all.store.valsSame u.val hu).trans hvu, hdv.mono he0_all.store⟩)
                (.Ok v_body) en0' hc0
              refine finish_push en3 he3 hwf3 (fun _ {k n Γ D b σ} hd_eq hΓD hcc hden h1 h2 hrep_d => ?_) hpush
              have hd2 : en2.d.val = n := by rw [he2.dEq, he1.dEq]; exact hd_eq
              obtain ⟨B, hB, _⟩ := hres0.2.2 v_body rfl (by omega) hΓD (hcc.mono he0_all.store) hden
                (fun i hli => let hi := h1 i hli;
                  ⟨⟨hi.1.choose, hi.1.choose_spec.1.mono he0_all.store, hi.1.choose_spec.2⟩,
                   fun u hgu => RepR.mono he0_all.store (hi.2 u (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc) hgu).1)⟩)
                (fun i hli u hgu => by
                  obtain ⟨hu, lvl, ty, hlvl, hvu, hσi, hrty⟩ := h2 i hli u (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc) hgu).1
                  exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, ty, hlvl, (he0_all.store.valsSame u.val hu).trans hvu, hσi, RepR.mono he0_all.store hrty⟩)
                ⟨hx0, en2.d, val, hx0_val, hd2, RepR.mono he0.store hrep_d⟩
              exact ⟨B, hB⟩
  · -- Pi dom body
    rw [hpi] at hW; cases hW
    cases hce with
    | bound hn | sort hn | lam hn _ _ _ => rw [hpi] at hn; cases hn
    | @pi bd' _ d' b' hln hcl hcd hcb =>
      rw [hpi] at hln; cases hln
      have hvar_dom : ∀ i u, LooseIn W.nodes dom i → EnvChainGet en.s.envs.val env i u →
          ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv :=
        fun i u hli => hvar i u (.piDom hpi hli)
      have hvar_body : ∀ i u, LooseIn W.nodes body (i + 1) → EnvChainGet en.s.envs.val env i u →
          ∃ (hu : u.val < en.s.vals.val.length) (lvl : U32) (dv : Kernel.nbe.V),
            (en.s.vals.val[u.val]'hu).val = .Neutral (.Var lvl dv) 0#u32 ∧ IsCutWhnfVal en.s dv :=
        fun i u hli => hvar i u (.piBody hpi hli)
      obtain ⟨⟨r1, en1⟩, hinf1, h⟩ := bind_eq_ok h
      obtain ⟨he1, hwf1, hok1⟩ := ih.infer en chk env dom hwf ⟨k₀, bd', by omega, hcc₀, hcd⟩ hvar_dom r1 en1 hinf1
      cases r1 with
      | Err e1 =>
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨he1, hwf1, fun _ hc => by cases hc⟩
      | Ok v1 =>
        obtain ⟨⟨r2, en2⟩, hsl1, h⟩ := bind_eq_ok h
        obtain ⟨he2, hwf2, hok2⟩ := ih.source_sort_level en1 v1 env dom hwf1 ((hok1 v1 rfl).2.2.2.2.2 hvar_dom) r2 en2 hsl1
        cases r2 with
        | Err e2 =>
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨he1.trans he2, hwf2, fun _ hc => by cases hc⟩
        | Ok l1 =>
          obtain ⟨⟨r3, en3⟩, heval, h⟩ := bind_eq_ok h
          have he12 := he1.trans he2
          obtain ⟨he3, hwf3, hok3⟩ := ih.eval en2 env dom hwf2 ⟨bd', engineMetas_eq_of_loose he12.toLoose ▸ hcd⟩ ⟨k₀, hcc₀.mono he12.store⟩ r3 en3 heval
          cases r3 with
          | Err e3 =>
            have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨he12.trans he3, hwf3, fun _ hc => by cases hc⟩
          | Ok val2 =>
            have hwh_val2 : IsCutWhnfVal en3.s val2 := (hok3 val2 rfl).2 (fun i u hli hgu =>
              (eval_var_whnf hvar_dom i u hli (envChainGet_restrict hwf.storeInv he12.store (consChainEnv_in_bounds hcc₀) hgu).1).mono he12.store)
            obtain ⟨⟨result, en4⟩, hunder, h⟩ := bind_eq_ok h
            obtain ⟨r4, hr4, h⟩ := bind_eq_ok h
            have he123 := he12.trans he3
            have hwf_c4 : ∀ en0 x res0 en0', EngineWF W en0 → EngineExtendsLoose en3 en0 →
                en0.d.val = en3.d.val + 1 →
                (∃ hx : x.val < en0.s.vals.val.length, (en0.s.vals.val[x.val]'hx).val = .Neutral (.Var en3.d val2) 0#u32) →
                proj_infer_compound_c4 f (env, chk, body) (en0, x) = Result.ok (res0, en0') →
                EngineExtends en0 en0' ∧ EngineWF W en0' := by
              intro en0 x res0 en0' hwf0 he0 _ ⟨hx0, hx0_val⟩ hc0
              have he0_all := he123.toLoose.trans he0
              have hres0 := ih.infer_compound_c4 env chk body en0 x hwf0
                ⟨k₀, bd', by omega, hcc₀.mono he0_all.store, engineMetas_eq_of_loose he0_all ▸ hcb⟩
                ⟨hx0, en3.d, val2, hx0_val, hwh_val2.mono he0.store⟩
                (fun i u hli hgu => by
                  obtain ⟨hu, lvl, dv, hvu, hdv⟩ := hvar_body i u hli (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc₀) hgu).1
                  exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, dv, (he0_all.store.valsSame u.val hu).trans hvu, hdv.mono he0_all.store⟩)
                res0 en0' hc0
              exact ⟨hres0.1, hres0.2.1⟩
            obtain ⟨he4, hwf4, hok4⟩ := engine_under_spec hwf3 hwh_val2.1 hwf_c4 hunder
            cases r4 with
            | Err e4 =>
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨he123.trans he4, hwf4, fun _ hc => by cases hc⟩
            | Ok l2 =>
              obtain ⟨⟨l_im, u'⟩, himax, h⟩ := bind_eq_ok h
              obtain ⟨⟨v_sort, en5⟩, hsort, h⟩ := bind_eq_ok h
              have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have hres_ok := map_err_ok_inv hr4
              obtain ⟨en0, x, en0', he0, hwf0, hd0, ⟨hx0, hx0_val⟩, hc0, he_back, hs_back⟩ := hok4 l2 hres_ok
              have he0_all := he123.toLoose.trans he0
              have hres0 := ih.infer_compound_c4 env chk body en0 x hwf0
                ⟨k₀, bd', by omega, hcc₀.mono he0_all.store, engineMetas_eq_of_loose he0_all ▸ hcb⟩
                ⟨hx0, en3.d, val2, hx0_val, hwh_val2.mono he0.store⟩
                (fun i u hli hgu => by
                  obtain ⟨hu, lvl, dv, hvu, hdv⟩ := hvar_body i u hli (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc₀) hgu).1
                  exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, dv, (he0_all.store.valsSame u.val hu).trans hvu, hdv.mono he0_all.store⟩)
                (.Ok l2) en0' hc0
              obtain ⟨hv1_lt, hv1_sort⟩ := hok2 l1 rfl
              have hl1_lt2 := hwf2.storeInv.sortLevelsInBounds v1.val hv1_lt l1 hv1_sort
              have hl1_lt4 : l1.val < en4.s.u.levels.tail.val.length :=
                Nat.lt_of_lt_of_le hl1_lt2 (uLevels_len_mono hwf2.storeInv hwf4.storeInv (he3.store.trans he4.store))
              have hl2_lt4 : l2.val < en4.s.u.levels.tail.val.length := by
                rw [hs_back]; exact (hres0.2.2 l2 rfl).1
              obtain ⟨hse_im, hsinv_im, hlim_lt, hlim_den⟩ := universes_imax_spec hwf4.storeInv hl1_lt4 hl2_lt4 himax
              have he_im : EngineExtends en4 { en4 with s := { en4.s with u := u' } } := {
                store := hse_im, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
                localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
              have hwf_im := hwf4.of_ext he_im.toLoose hsinv_im
              obtain ⟨he5, hwf5, hvs_lt, hvs_val⟩ := engine_sort_spec hwf_im hlim_lt hsort
              have he_all := ((he123.trans he4).trans he_im).trans he5
              refine ⟨he_all, hwf5, fun v hv0 => ?_⟩
              cases hv0
              have hlt_pi : ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
                  {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
                  en.d.val = n → W.E[Γ] ⊢ ok → ConsChainEnv en.s.envs.val env k →
                  CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
                  EnvBoundRep W en.s Γ env k e σ → EnvBoundTyped W en.s Γ env k e σ →
                  (chk = true → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en5.s Γ v_sort T) ∧
                  ((∃ T₀, W.E[Γ] ⊢ r.subst σ : T₀) → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W en5.s Γ v_sort T) := by
                intro k n Γ r σ hd_eq hΓ hcc hden hbr hbt
                cases hden with
                | bound _ hnp | sort hnp _ | lam hnp _ _ => rw [hpi] at hnp; cases hnp
                | @pi _ _ _ _ d b hnp hdd hdb =>
                  rw [hpi] at hnp; cases hnp
                  have hbr_d : EnvBoundRep W en.s Γ env k dom σ := fun i hli => hbr i (.piDom hpi hli)
                  have hbt_d : EnvBoundTyped W en.s Γ env k dom σ := fun i hli => hbt i (.piDom hpi hli)
                  have hrep_d : RepR W en3.s Γ val2 (d.subst σ) := (hok3 val2 rfl).1 (hcc.mono he12.store) hdd (fun i hli =>
                    let h1 := hbr_d i hli
                    ⟨⟨h1.1.choose, h1.1.choose_spec.1.mono he12.store, h1.1.choose_spec.2⟩,
                     fun u hgu => RepR.mono he12.store (h1.2 u (envChainGet_restrict hwf.storeInv he12.store (consChainEnv_in_bounds hcc) hgu).1)⟩)
                  have hdom_ok := (hok1 v1 rfl).1 hd_eq hΓ hcc hdd hbr_d hbt_d
                  have mkPi : ∀ (u1 : Level W.ps.length),
                      W.E[Γ] ⊢ d.subst σ : .sort u1 → UnivDenotes (arenaCell en2.s.u.levels) W.ps W.hnodup l1 u1 →
                      (chk = true → ∃ u2, UnivDenotes (arenaCell en0'.s.u.levels) W.ps W.hnodup l2 u2 ∧ W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : .sort u2) →
                      ((∃ T₀, W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : T₀) → ∃ u2, UnivDenotes (arenaCell en0'.s.u.levels) W.ps W.hnodup l2 u2 ∧ W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : .sort u2) →
                      (∀ u2, UnivDenotes (arenaCell en0'.s.u.levels) W.ps W.hnodup l2 u2 → W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : .sort u2 →
                        ∃ T, W.E[Γ] ⊢ (Expr.forallE d b).subst σ : T ∧ RepR W en5.s Γ v_sort T) := by
                    intro u1 hD hu1 _ _ u2 hu2 hB
                    have hu1_4 := hu1.mono_ext (he3.store.trans he4.store).uLevelsExt
                    have hu2_4 : UnivDenotes (arenaCell en4.s.u.levels) W.ps W.hnodup l2 u2 := by rw [hs_back]; exact hu2
                    have him_den := (hlim_den u1 u2 hu1_4 hu2_4).mono_ext he5.store.uLevelsExt
                    exact ⟨.sort (Level.imax u1 u2), DefeqR.forallEDF hD hB hB, .sort hvs_lt hvs_val him_den⟩
                  have hd3 : en3.d.val = n := by rw [he3.dEq, he2.dEq, he1.dEq]; exact hd_eq
                  have get_body : ∀ (hΓD : W.E[Γ.snoc (d.subst σ)] ⊢ ok),
                      (chk = true → ∃ u2, UnivDenotes (arenaCell en0'.s.u.levels) W.ps W.hnodup l2 u2 ∧ W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : .sort u2) ∧
                      ((∃ T₀, W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : T₀) → ∃ u2, UnivDenotes (arenaCell en0'.s.u.levels) W.ps W.hnodup l2 u2 ∧ W.E[Γ.snoc (d.subst σ)] ⊢ b.subst σ.lift : .sort u2) := fun hΓD =>
                    (hres0.2.2 l2 rfl).2 (by omega) hΓD (hcc.mono he0_all.store) hdb
                      (fun i hli => let hi := hbr i (.piBody hpi hli);
                        ⟨⟨hi.1.choose, hi.1.choose_spec.1.mono he0_all.store, hi.1.choose_spec.2⟩,
                         fun u hgu => RepR.mono he0_all.store (hi.2 u (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc) hgu).1)⟩)
                      (fun i hli u hgu => by
                        obtain ⟨hu, lvl, ty, hlvl, hvu, hσi, hrty⟩ := hbt i (.piBody hpi hli) u (envChainGet_restrict hwf.storeInv he0_all.store (consChainEnv_in_bounds hcc) hgu).1
                        exact ⟨Nat.lt_of_lt_of_le hu he0_all.store.valsLen, lvl, ty, hlvl, (he0_all.store.valsSame u.val hu).trans hvu, hσi, RepR.mono he0_all.store hrty⟩)
                      ⟨hx0, en3.d, val2, hx0_val, hd3, RepR.mono he0.store hrep_d⟩
                  refine ⟨fun hc => ?_, fun ⟨T₀, hT0⟩ => ?_⟩
                  · obtain ⟨Td, hTd, hrepTd⟩ := hdom_ok.1 hc
                    obtain ⟨u1, rfl, hu1⟩ := repR_of_sort hv1_lt hv1_sort (RepR.mono he2.store hrepTd)
                    obtain ⟨u2, hu2, hB⟩ := (get_body (.snoc hΓ ⟨u1, hTd⟩)).1 hc
                    exact mkPi u1 hTd hu1 (fun _ => ⟨u2, hu2, hB⟩) (fun _ => ⟨u2, hu2, hB⟩) u2 hu2 hB
                  · obtain ⟨⟨uD0, hD0⟩, ⟨uB0, hB0⟩⟩ := DefeqR.forallE_inv hT0
                    obtain ⟨Td, hTd, hrepTd⟩ := hdom_ok.2 ⟨_, hD0⟩
                    obtain ⟨u1, rfl, hu1⟩ := repR_of_sort hv1_lt hv1_sort (RepR.mono he2.store hrepTd)
                    obtain ⟨u2, hu2, hB⟩ := (get_body (.snoc hΓ ⟨u1, hTd⟩)).2 ⟨_, hB0⟩
                    exact mkPi u1 hTd hu1 (fun _ => ⟨u2, hu2, hB⟩) (fun _ => ⟨u2, hu2, hB⟩) u2 hu2 hB
              refine ⟨hlt_pi,
                fun _ hn => (by rw [hpi] at hn; cases hn),
                fun _ _ _ => ⟨hvs_lt, l_im, hvs_val⟩,
                fun _ _ hn => (by rw [hpi] at hn; cases hn),
                fun hn => (by rw [hpi] at hn; cases hn),
                fun _ => ⟨hvs_lt, by rw [hvs_val]; trivial⟩⟩

/-! ### Closed-term `s.infer` cache `d`-independence (`type0Ctx` + `cutExpr_closed_strengthen`) -/

private def type0Ctx {W : EvalWorld} : (m : Nat) → Ctx W.ζ W.ps.length 0 m
  | 0 => .nil
  | m + 1 => (type0Ctx m).snoc (.sort (.succ .zero))

private theorem type0Ctx_wf {W : EvalWorld} : ∀ m, W.E[type0Ctx (W := W) m] ⊢ ok
  | 0 => .nil
  | m + 1 => .snoc (type0Ctx_wf m) ⟨.succ (.succ .zero), DefeqR.sortDF⟩

private theorem type0Ctx_get {W : EvalWorld} : ∀ (m : Nat) (v : Var m),
    (type0Ctx (W := W) m).get v = .sort (.succ .zero)
  | 0, v => Fin.elim0 v
  | m + 1, v => Fin.lastCases (by simp [type0Ctx, Ctx.get_last, Expr.wk, Expr.wkFrom])
      (fun j => by simp [type0Ctx, Ctx.get_castSucc, type0Ctx_get m j, Expr.wk, Expr.wkFrom]) v

private theorem type0Subst_wf {W : EvalWorld} {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
    (m : Nat) : W.E[Γ] ⊢ (fun _ : Fin m => .sort .zero) ⊣ type0Ctx (W := W) m := by
  intro v; rw [type0Ctx_get]; exact DefeqR.sortDF

private theorem typeEq_forallE_sort_false {W : EvalWorld} {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
    (hΓ : W.E[Γ] ⊢ ok) {d : Expr W.ζ W.ps.length n} {b : Expr W.ζ W.ps.length (n + 1)}
    {u : Level W.ps.length} (h : W.E[Γ] ⊢ .forallE d b ≡ .sort u typ) : False := by
  open CategoryTheory CoherentShape CodeAssignment Presheaf in
  have ⟨_, hl⟩ := h.left
  have ⟨⟨_, ht₁⟩, ⟨_, ht₁'⟩⟩ := hl.forallE_inv
  have hp : (piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat W.E W.ps.length).as ht₁ ht₁') ∈
      ((rawInterpret (piLimit W.E W.ps.length) (⟨Γ, hΓ⟩ : CtxCat W.E W.ps.length) (.forallE d b)).app _ (𝟙 _).op
        fun _ => ⊥).app (𝟙 _)) := by
    rw [rawInterpret_forallE _ ht₁ ht₁', RawFamily.mem_piAtom_pi_value_iff]; simp
  rw [h.rawInterpret_eq hΓ W.hE, rawInterpret_sort, RawFamily.sort_value] at hp
  simp at hp
  cases hp with | collapse hc => nomatch hc

private theorem typeEq_var_sort_false {W : EvalWorld} {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
    (hΓ : W.E[Γ] ⊢ ok) {v : Var n} {u : Level W.ps.length}
    (h : W.E[Γ] ⊢ .var v ≡ .sort u typ) : False := by
  open CategoryTheory CoherentShape CodeAssignment Presheaf in
  have heq := h.rawInterpret_eq hΓ W.hE
  rw [rawInterpret_var, rawInterpret_sort, RawFamily.sort_value] at heq
  have hmem : (sortAtom u ∈
      (principalIdeal (sortAtom u : CoherentShape (⟨Γ, hΓ⟩ : CtxCat W.E W.ps.length))).app (𝟙 _)) := by
    simp
  rw [ΩIdeal.mem_app, ← heq, RawFamily.lookup_app_hom_coe] at hmem
  have hle : (sortAtom u : CoherentShape (⟨Γ, hΓ⟩ : CtxCat W.E W.ps.length)) ≤ ⊥ := (ΩIdeal.mem_bot _ _).mp hmem
  cases hle with | collapse hc => nomatch hc

private def shiftRen (n k : Nat) : Ren k (n + k) := fun i => ⟨n + i.val, by omega⟩

private theorem shiftRen_lift (n k : Nat) : (shiftRen n k).lift = shiftRen n (k + 1) := by
  funext i; refine Fin.lastCases ?_ ?_ i
  · simp [Ren.lift, shiftRen, Fin.last]
  · intro j; simp [Ren.lift, shiftRen, Fin.castSucc]

private theorem rename_shiftRen_zero {ζ : Sigs} {ℓ n : Nat} (r : Expr ζ ℓ 0) :
    r.rename (shiftRen n 0) = r.wkClosed := rename_zero_eq_wkClosed r _

private inductive CutSyntax {ζ : Sigs} {ℓ : Nat} : {k : Nat} → Expr ζ ℓ k → Prop where
  | var {k : Nat} (i : Var k) : CutSyntax (.var i)
  | sort {k : Nat} (u : Level ℓ) : CutSyntax (.sort u)
  | lam {k : Nat} {d : Expr ζ ℓ k} {b : Expr ζ ℓ (k + 1)} : CutSyntax d → CutSyntax b → CutSyntax (.lam d b)
  | forallE {k : Nat} {d : Expr ζ ℓ k} {b : Expr ζ ℓ (k + 1)} : CutSyntax d → CutSyntax b → CutSyntax (.forallE d b)

private theorem CutSyntax.rename {ζ : Sigs} {ℓ k m : Nat} {r : Expr ζ ℓ k} {ρ : Ren k m}
    (h : CutSyntax r) : CutSyntax (r.rename ρ) := by
  induction h generalizing m with
  | var i => exact .var _
  | sort u => exact .sort (k := m) u
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | forallE _ _ ihd ihb => exact .forallE ihd ihb

private theorem cutExprDenotes_syntax {W : EvalWorld} {k : Nat} {e : U32} {r : Expr W.ζ W.ps.length k}
    (h : CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r) : CutSyntax r := by
  induction h with
  | bound _ _ => exact .var _
  | @sort k' _ _ _ _ => exact .sort (k := k') _
  | lam _ _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ _ ihd ihb => exact .forallE ihd ihb

private inductive CutTelescope (W : EvalWorld) (n m : Nat) :
    (k : Nat) → Ctx W.ζ W.ps.length 0 (n + k) → Ctx W.ζ W.ps.length 0 (m + k) → Prop where
  | nil {Γ Δ} : W.E[Γ] ⊢ ok → W.E[Δ] ⊢ ok → CutTelescope W n m 0 Γ Δ
  | snoc {k Γ Δ} {d : Expr W.ζ W.ps.length k} {u : Level W.ps.length} :
      CutTelescope W n m k Γ Δ → CutSyntax d →
      W.E[Γ] ⊢ d.rename (shiftRen n k) : .sort u →
      W.E[Δ] ⊢ d.rename (shiftRen m k) : .sort u →
      CutTelescope W n m (k + 1) (Γ.snoc (d.rename (shiftRen n k))) (Δ.snoc (d.rename (shiftRen m k)))

private theorem CutTelescope.wf {W : EvalWorld} {n m k : Nat} {Γ Δ}
    (h : CutTelescope W n m k Γ Δ) : W.E[Γ] ⊢ ok ∧ W.E[Δ] ⊢ ok := by
  cases h with
  | nil hΓ hΔ => exact ⟨hΓ, hΔ⟩
  | snoc htel _ hdΓ hdΔ => exact ⟨.snoc htel.wf.1 ⟨_, hdΓ⟩, .snoc htel.wf.2 ⟨_, hdΔ⟩⟩

private theorem CutTelescope.get {W : EvalWorld} {n m k : Nat} {Γ Δ}
    (h : CutTelescope W n m k Γ Δ) (i : Fin k) :
    ∃ A : Expr W.ζ W.ps.length k, CutSyntax A ∧
      Γ.get (shiftRen n k i) = A.rename (shiftRen n k) ∧
      Δ.get (shiftRen m k i) = A.rename (shiftRen m k) := by
  induction h with
  | nil _ _ => exact Fin.elim0 i
  | @snoc k' Γ' Δ' d u htel hd _ _ ih =>
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨d.wk, hd.rename, ?_, ?_⟩
      · have hlast : shiftRen n (k' + 1) (Fin.last k') = Fin.last (n + k') := by
          ext; simp [shiftRen, Fin.last]
        rw [hlast, Ctx.get_last]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext j; simp [Ren.comp, Ren.wkFrom, Fin.castSucc, shiftRen]
      · have hlast : shiftRen m (k' + 1) (Fin.last k') = Fin.last (m + k') := by
          ext; simp [shiftRen, Fin.last]
        rw [hlast, Ctx.get_last]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext j; simp [Ren.comp, Ren.wkFrom, Fin.castSucc, shiftRen]
    · intro j
      obtain ⟨A, hA, hΓA, hΔA⟩ := ih j
      refine ⟨A.wk, hA.rename, ?_, ?_⟩
      · have hcast : shiftRen n (k' + 1) j.castSucc = (shiftRen n k' j).castSucc := by
          ext; simp [shiftRen, Fin.castSucc]
        rw [hcast, Ctx.get_castSucc, hΓA]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext l; simp [Ren.comp, Ren.wkFrom, Fin.castSucc, shiftRen]
      · have hcast : shiftRen m (k' + 1) j.castSucc = (shiftRen m k' j).castSucc := by
          ext; simp [shiftRen, Fin.castSucc]
        rw [hcast, Ctx.get_castSucc, hΔA]
        simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext l; simp [Ren.comp, Ren.wkFrom, Fin.castSucc, shiftRen]

private theorem cutSyntax_transfer {W : EvalWorld} {n m k : Nat} {Γ Δ}
    {r : Expr W.ζ W.ps.length k} (hr : CutSyntax r) (htel : CutTelescope W n m k Γ Δ) :
    (∀ u, W.E[Γ] ⊢ r.rename (shiftRen n k) : .sort u → W.E[Δ] ⊢ r.rename (shiftRen m k) : .sort u) ∧
    ((∃ T, W.E[Γ] ⊢ r.rename (shiftRen n k) : T) → ∃ T', W.E[Δ] ⊢ r.rename (shiftRen m k) : T') := by
  induction hr with
  | var i =>
    refine ⟨fun u hu => ?_, fun _ => let ⟨_, hty⟩ := htel.wf.2.get (shiftRen m _ i); ⟨_, DefeqR.var hty⟩⟩
    have hteq := (DefeqR.var_inv hu).symm
    obtain ⟨A, hA, hΓA, hΔA⟩ := htel.get i
    rw [hΓA] at hteq
    cases hA with
    | sort v =>
      simp only [Expr.rename] at hteq hΔA
      have hv := TypeEq.sort_inj W.hE htel.wf.1 hteq; subst hv
      simpa [Expr.rename, hΔA] using (DefeqR.var (E := W.E) (Γ := Δ) (v := shiftRen m _ i) (by rw [hΔA]; exact DefeqR.sortDF))
    | var j => exact (typeEq_var_sort_false htel.wf.1 hteq).elim
    | forallE _ _ => exact (typeEq_forallE_sort_false htel.wf.1 hteq).elim
    | lam _ _ =>
      obtain ⟨_, hlam_s⟩ := hteq.left
      obtain ⟨_, _, hteq'⟩ := DefeqR.lam_inv hlam_s htel.wf.1
      exact (typeEq_forallE_sort_false htel.wf.1 hteq'.symm).elim
  | sort v =>
    refine ⟨fun u hu => ?_, fun _ => ⟨.sort (.succ v), DefeqR.sortDF⟩⟩
    have hteq := (DefeqR.sort_inv hu).symm
    have hv := TypeEq.sort_inj W.hE htel.wf.1 hteq; subst hv
    exact DefeqR.sortDF
  | @lam _ d b hd hb ihd ihb =>
    refine ⟨fun u hu => ?_, fun ⟨T, hT⟩ => ?_⟩
    · obtain ⟨_, _, hteq⟩ := DefeqR.lam_inv hu htel.wf.1
      exact (typeEq_forallE_sort_false htel.wf.1 hteq.symm).elim
    · obtain ⟨B, hB, hteq⟩ := DefeqR.lam_inv hT htel.wf.1
      obtain ⟨⟨uD, hD⟩, _⟩ := DefeqR.forallE_inv (TypeEq.right hteq).choose_spec
      have hD' := (ihd htel).1 uD hD
      have htel' := htel.snoc hd hD hD'
      rw [shiftRen_lift] at hB
      obtain ⟨B', hB'⟩ := (ihb htel').2 ⟨B, hB⟩
      obtain ⟨_, hB'_ty⟩ := Defeq.regular hB'
      refine ⟨.forallE (d.rename (shiftRen m _)) B', ?_⟩
      simpa [Expr.rename, shiftRen_lift] using DefeqR.lamDF hD' hB'_ty hB'_ty hB' hB'
  | @forallE k d b hd hb ihd ihb =>
    have build : ∀ T, W.E[Γ] ⊢ (Expr.forallE d b).rename (shiftRen n k) : T →
        ∃ u1 u2, W.E[Δ] ⊢ (Expr.forallE d b).rename (shiftRen m k) : .sort (.imax u1 u2) ∧
          W.E[Γ] ⊢ .sort (.imax u1 u2) ≡ T typ := by
      intro T hT
      obtain ⟨u1, u2, hD, hB, hty⟩ := DefeqR.forallE_ty_inv hT
      have hD' := (ihd htel).1 u1 hD
      have htel' := htel.snoc hd hD hD'
      rw [shiftRen_lift] at hB
      have hB' := (ihb htel').1 u2 hB
      exact ⟨u1, u2, by simpa [Expr.rename, shiftRen_lift] using DefeqR.forallEDF hD' hB' hB', hty.symm⟩
    refine ⟨fun u hu => ?_, fun ⟨T, hT⟩ => let ⟨_, _, h, _⟩ := build T hT; ⟨_, h⟩⟩
    obtain ⟨u1, u2, hΔ, hty⟩ := build (.sort u) hu
    have hu_eq := TypeEq.sort_inj W.hE htel.wf.1 hty; subst hu_eq; exact hΔ

private theorem cutExpr_closed_strengthen {W : EvalWorld} {n m : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {Δ : Ctx W.ζ W.ps.length 0 m}
    (hΓ : W.E[Γ] ⊢ ok) (hΔ : W.E[Δ] ⊢ ok) {e : U32} {r₀ : Expr W.ζ W.ps.length 0}
    (hden : CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r₀)
    {T : Expr W.ζ W.ps.length n} (hT : W.E[Γ] ⊢ r₀.wkClosed : T) :
    ∃ T', W.E[Δ] ⊢ r₀.wkClosed : T' := by
  have h1 := (cutSyntax_transfer (cutExprDenotes_syntax hden) (.nil hΓ hΔ)).2
  rw [rename_shiftRen_zero, rename_shiftRen_zero] at h1
  exact h1 ⟨T, hT⟩

/-! ### 26. `infer` -/

theorem step_infer_proof {W : EvalWorld} {f : MutualTuple} (ih : CutContract W f) :
    InferSpec W (step_infer f) := by
  intro en chk env e hwf ⟨k₀, bd, hk₀, hcc₀, hce⟩ hvar res en' h
  unfold step_infer at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hW := view_node_spec hwf hnd
  cases hce with
  | @bound _ _ idx hn =>
    rw [hn] at hW; cases hW
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Err e1 =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨.refl en, hwf, fun _ hc => by cases hc⟩
    | Ok val =>
      obtain ⟨_, hget⟩ := view_lookup_spec hwf hcc₀ hr
      obtain ⟨hval_lt, lvl, dv, hval_eq, hdv_wh⟩ := hvar idx.val val (.bound hn) hget
      have hres_eq : EngineExtends en en' ∧ EngineWF W en' ∧ (∀ v, res = .Ok v → v = dv) := by
        cases chk
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact ih.value_type en val lvl dv hwf ⟨hval_lt, hval_eq⟩ res en' h
        · simp only [↓reduceIte] at h
          obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
          obtain ⟨_, hv1_eq⟩ := view_val_spec hv1
          rw [hval_eq] at hv1_eq; subst hv1_eq
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨.refl en, hwf, fun _ hv => (core.result.Result.Ok.inj hv).symm⟩
      obtain ⟨he, hwf', hveq⟩ := hres_eq
      refine ⟨he, hwf', fun v hv => ?_⟩
      have hdv_eq := hveq v hv; subst hdv_eq
      refine ⟨fun {k n Γ r' σ} _ hΓ hcc hden _ hbt => ?_,
        fun _ h0 => (by rw [hn] at h0; cases h0),
        fun _ _ h0 => (by rw [hn] at h0; cases h0),
        fun _ _ h0 => (by rw [hn] at h0; cases h0),
        fun h0 u hgu hu lvl' dv' huv => (by
          rw [hn] at h0; cases h0
          have hu_eq := EnvChainGet.functional hgu hget; subst hu_eq
          rw [hval_eq] at huv; cases huv; rfl),
        fun _ => hdv_wh.mono he.store⟩
      cases hden with
      | sort h0 _ | lam h0 _ _ | pi h0 _ _ => rw [hn] at h0; cases h0
      | @bound _ _ _ hlt h0 =>
        rw [hn] at h0; cases h0
        have hk_eq : k = k₀ := consChainEnv_len_eq hcc hcc₀
        subst hk_eq
        have hli : LooseIn W.nodes e (k - 1 - (k - 1 - idx.val)) := by
          have : k - 1 - (k - 1 - idx.val) = idx.val := by omega
          rw [this]; exact .bound hn
        have hget' : EnvChainGet en.s.envs.val env (k - 1 - (k - 1 - idx.val)) val := by
          have : k - 1 - (k - 1 - idx.val) = idx.val := by omega
          rwa [this]
        obtain ⟨_, lvl', ty', hlvl', hval', hσ, hrep_ty⟩ := hbt ⟨k - 1 - idx.val, by omega⟩ hli val hget'
        rw [hval_eq] at hval'; cases hval'
        have hty_var : W.E[Γ] ⊢ (Expr.var ⟨k - 1 - idx.val, by omega⟩).subst σ : Ctx.get ⟨lvl.val, hlvl'⟩ Γ := by
          simp only [Expr.subst, hσ]
          exact DefeqR.var (hΓ.get ⟨lvl.val, hlvl'⟩).choose_spec
        exact ⟨fun _ => ⟨_, hty_var, RepR.mono he.store hrep_ty⟩,
               fun _ => ⟨_, hty_var, RepR.mono he.store hrep_ty⟩⟩
  | @sort _ _ l hn =>
    rw [hn] at hW; cases hW
    obtain ⟨⟨l1, en1⟩, himp, h⟩ := bind_eq_ok h
    obtain ⟨⟨l2, en2⟩, hsub_l, h⟩ := bind_eq_ok h
    obtain ⟨u₀, hu₀⟩ := W.sortLevelsValid e.val l hn
    obtain ⟨he1, hwf1, hl1_lt, hl1_den⟩ := engine_import_level_spec hwf hu₀ himp
    have hsub_eq := engine_subst_level_spec (l := l1) (hcc₀.mono he1.store)
    rw [hsub_eq] at hsub_l
    have heq2 := Result.ok_injective hsub_l; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
    have finish_sort : ∀ {l3 : U32} {u' : Kernel.term.Universes} {v1 : Kernel.nbe.V} {en3 : Kernel.nbe.Engine},
        Kernel.term.Universes.succ en1.s.u l1 = Result.ok (l3, u') →
        Kernel.nbe.Engine.sort { en1 with s := { en1.s with u := u' } } l3 = Result.ok (v1, en3) →
        InferPost W en en3 chk env e (.Ok v1) := by
      intro l3 u' v1 en3 hsucc hsort
      obtain ⟨hse_su, hsinv_su, hl3_lt, hl3_den⟩ := universes_succ_spec hwf1.storeInv hl1_den hsucc
      have he_su : EngineExtends en1 { en1 with s := { en1.s with u := u' } } := {
        store := hse_su, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
        localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
      obtain ⟨he3, hwf3, hv1, hv1_val⟩ := engine_sort_spec (hwf1.of_ext he_su.toLoose hsinv_su) hl3_lt hsort
      refine ⟨(he1.trans he_su).trans he3, hwf3, fun v hv0 => ?_⟩
      cases hv0
      refine ⟨fun {k n Γ r' σ} _ _ _ hden _ _ => ?_,
        fun _ _ => ⟨hv1, l3, hv1_val⟩,
        fun _ _ h0 => (by rw [hn] at h0; cases h0),
        fun _ _ h0 => (by rw [hn] at h0; cases h0),
        fun h0 => (by rw [hn] at h0; cases h0),
        fun _ => ⟨hv1, by rw [hv1_val]; trivial⟩⟩
      cases hden with
      | bound _ h0 | lam h0 _ _ | pi h0 _ _ => rw [hn] at h0; cases h0
      | sort h0 hu =>
        rw [hn] at h0; cases h0
        have hueq := UnivDenotes.functional hu₀ hu; subst hueq
        have hrep : RepR W en3.s Γ v1 (.sort (.succ u₀)) := .sort hv1 hv1_val (hl3_den.mono_ext he3.store.uLevelsExt)
        exact ⟨fun _ => ⟨.sort (.succ u₀), DefeqR.sortDF, hrep⟩,
               fun _ => ⟨.sort (.succ u₀), DefeqR.sortDF, hrep⟩⟩
    cases chk
    · change (do
        let (l3, u) ← Kernel.term.Universes.succ en1.s.u l1
        let (v1, self3) ← Kernel.nbe.Engine.sort { en1 with s := { en1.s with u } } l3
        Result.ok (core.result.Result.Ok v1, self3)) = Result.ok (res, en') at h
      obtain ⟨⟨l3, u'⟩, hsucc, h⟩ := bind_eq_ok h
      obtain ⟨⟨v1, en3⟩, hsort, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact finish_sort hsucc hsort
    · change (do
        let b ← Kernel.term.Universes.level_allowed en1.s.u l1 (alloc.vec.Vec.deref en1.params)
        if b then do
          let (l3, u) ← Kernel.term.Universes.succ en1.s.u l1
          let (v1, self3) ← Kernel.nbe.Engine.sort { en1 with s := { en1.s with u } } l3
          Result.ok (core.result.Result.Ok v1, self3)
        else do
          let e1 ← Kernel.error.undefined_universe en1.env en1.s.u.levels l1 (alloc.vec.Vec.deref en1.params)
          let f ← core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromErrorDiagnostic e1
          Result.ok (core.result.Result.Err f, en1)) = Result.ok (res, en') at h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨he1, hwf1, fun _ hc => by cases hc⟩
      · simp only [↓reduceIte] at h
        obtain ⟨⟨l3, u'⟩, hsucc, h⟩ := bind_eq_ok h
        obtain ⟨⟨v1, en3⟩, hsort, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact finish_sort hsucc hsort
  | @lam bd' _ d b hn hcl hd hb | @pi bd' _ d b hn hcl hd hb =>
    -- Both Lam and Pi enter the `_ =>` compound memoization path of `infer`!
    have hlp : ∃ d b, W.nodes e.val = some (.Lam d b) ∨ W.nodes e.val = some (.Pi d b) := by
      first | exact ⟨d, b, Or.inl hn⟩ | exact ⟨d, b, Or.inr hn⟩
    have hce_orig : CutExprClosedComp (engineMetas en) W.nodes (bd' + 1) e := by
      first | exact .lam hn hcl hd hb | exact .pi hn hcl hd hb
    rw [hn] at hW; cases hW
    obtain ⟨⟨rhb, en1⟩, hhb, h⟩ := bind_eq_ok h
    obtain ⟨he1, hwf1, hs1_eq⟩ := engine_heartbeat_spec hwf hhb
    cases rhb with
    | Err e1 =>
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨he1, hwf1, fun _ hc => by cases hc⟩
    | Ok _ =>
      obtain ⟨v1, hv1_view, h⟩ := bind_eq_ok h
      have hv1_eq := Result.ok_injective (hv1_view.symm.trans (engine_view_spec en1)); subst hv1_eq
      obtain ⟨b_hf, hb_hf, h⟩ := bind_eq_ok h
      have hb_eq := Result.ok_injective (hb_hf.symm.trans (view_has_free_spec hwf1.noLocals e)); subst hb_eq
      obtain ⟨s0_hf, hs0_hf, h⟩ := bind_eq_ok h
      simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at hs0_hf
      have hs0_eq := Result.ok_injective hs0_hf; subst hs0_eq
      obtain ⟨m, hm, h⟩ := bind_eq_ok h
      obtain ⟨sb, _, h⟩ := bind_eq_ok h
      obtain ⟨scope, hscope, h⟩ := bind_eq_ok h
      have hscope_nz : chk = true → scope ≠ 0#u32 := by
        intro hc; subst hc; simp only [↓reduceIte] at hscope
        split at hscope
        · have := Result.ok_injective hscope; subst this; exact hwf1.scopeNZ
        · split at hscope
          · split at hscope
            · have := Result.ok_injective hscope; subst this; exact hwf1.scopeNZ
            · have := Result.ok_injective hscope; subst this; unfold Kernel.nbe.ANY_SCOPE; decide
          · have := Result.ok_injective hscope; subst this; exact hwf1.scopeNZ
      obtain ⟨⟨rfke, en2⟩, hfke, h⟩ := bind_eq_ok h
      have hcl_m : ∀ m', engineMetas en1 e.val = some m' → m'.key_support = .Closed := by
        intro m' hm'
        rw [engineMetas_eq_of_loose he1.toLoose] at hm'
        obtain ⟨m₀, hm₀, hk₀'⟩ := hcl; rw [hm'] at hm₀; cases hm₀; exact hk₀'
      obtain ⟨hen2_eq, hrfke_eq, m1, hm1⟩ := engine_fast_key_env_closed_spec (hcc₀.mono he1.store) hcl_m hfke
      rw [hen2_eq, hrfke_eq] at h
      have hclosed : ∀ i, ¬ LooseIn W.nodes e i := (hwf1.metaWF e m1 hm1).1 (hcl_m m1 hm1)
      have hroot1 : ConsChainEnv en1.s.envs.val Kernel.nbe.ROOT 0 := root_consChain hwf1.storeInv
      change (do
        let i1 ← Kernel.table.pack Kernel.nbe.ROOT e
        let o ← Kernel.table.Table.get (BuiltinCopy (Kernel.nbe.V × U32))
          (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) en1.s.infer i1
        let s1 : _root_.Sum Unit ((core.result.Result Kernel.nbe.V Kernel.nbe.Failure) × Kernel.nbe.Engine) ← match o with
          | none => Result.ok (Sum.inl ())
          | some p => let (t, s2) := p; if chk then if s2 = scope then Result.ok (Sum.inr (core.result.Result.Ok t, en1)) else Result.ok (Sum.inl ()) else Result.ok (Sum.inr (core.result.Result.Ok t, en1))
        match s1 with
        | Sum.inl _ => do
          let (r2, self3) ← Kernel.nbe.Engine.guarded { call_once := proj_infer_c2 f } en1 (chk, Kernel.nbe.ROOT, e)
          match r2 with
          | core.result.Result.Ok val1 => do
            let t ← Kernel.table.Table.insert (BuiltinCopy (Kernel.nbe.V × U32))
              (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) self3.s.infer i1 (val1, scope)
            Result.ok (r2, { self3 with s := { self3.s with infer := t } })
          | core.result.Result.Err _ => Result.ok (r2, self3)
        | Sum.inr p => Result.ok p) = Result.ok (res, en') at h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      have hkw := table_words_pack Kernel.nbe.ROOT e hkey
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr p =>
        have hp_eq := Result.ok_injective h; subst hp_eq
        cases o with
        | none => have := Result.ok_injective hs1; cases this
        | some pr =>
          obtain ⟨t, s2⟩ := pr
          have hhit := table_get_spec hwf1.storeInv.inferInv ho _ hkw Kernel.nbe.ROOT e rfl (.refl en1.s)
          have ht_eq : res = .Ok t ∧ en' = en1 ∧ (chk = true → s2 ≠ 0#u32) := by
            cases chk
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              have := Sum.inr.inj (Result.ok_injective hs1)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, rfl, fun hc => by cases hc⟩
            · change (if s2 = scope then Result.ok (Sum.inr (core.result.Result.Ok t, en1)) else Result.ok (Sum.inl ())) = Result.ok (Sum.inr (res, en')) at hs1
              split at hs1
              · rename_i hs2; have := Sum.inr.inj (Result.ok_injective hs1)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, rfl, fun _ => hs2 ▸ hscope_nz rfl⟩
              · have := Result.ok_injective hs1; cases this
          obtain ⟨rfl, rfl, hs2_nz⟩ := ht_eq
          refine ⟨he1, hwf1, fun v hv => ?_⟩
          cases hv
          refine ⟨fun {k n Γ r σ} _ hΓ _ hden _ _ => ?_,
            fun _ h0 => (by rw [hn] at h0; cases h0),
            fun d' b' h0 => hhit.2.1 d' b' h0,
            fun d' b' h0 => (by
              obtain ⟨ht_lt, dv, ht_val, hdv, hdv_cl⟩ := hhit.2.2.1 d' b' h0
              exact ⟨ht_lt, dv, Kernel.nbe.ROOT, Or.inr rfl, ht_val, hdv, hdv_cl⟩),
            fun h0 => (by rw [hn] at h0; cases h0),
            fun _ => hhit.2.2.2⟩
          obtain ⟨r₀, hr₀⟩ := cutExprDenotes_closed_zero hden 0 (fun i _ => hclosed i)
          rw [← subst_zero_eq_of_closed hr₀ hden hclosed]
          have hty := hhit.1 (σ := fun i => Fin.elim0 i) hΓ hroot1 hr₀ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          exact ⟨fun hc => hty.1 (hs2_nz hc), hty.2⟩
      | inl _ =>
        obtain ⟨⟨r2, en3⟩, hguard, h⟩ := bind_eq_ok h
        have hcall_wf : ∀ en0 res0 en0', EngineWF W en0 → en0.s = en1.s → EngineExtends en1 en0 →
            proj_infer_c2 f (chk, Kernel.nbe.ROOT, e) en0 = Result.ok (res0, en0') →
            EngineExtends en0 en0' ∧ EngineWF W en0' := fun en0 res0 en0' hwf0 _ he0 hc0 =>
          let hres0 := ih.infer_c2 (chk, Kernel.nbe.ROOT, e) en0 hwf0
            ⟨0, bd' + 1, by omega, root_consChain hwf0.storeInv, engineMetas_eq_of_loose (he1.toLoose.trans he0.toLoose) ▸ hce_orig⟩
            hlp (fun i _ hli => (hclosed i hli).elim) res0 en0' hc0
          ⟨hres0.1, hres0.2.1⟩
        obtain ⟨he3, hwf3, hok3⟩ := engine_guarded_spec hwf1 hcall_wf hguard
        cases r2 with
        | Err e2 =>
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨he1.trans he3, hwf3, fun _ hc => by cases hc⟩
        | Ok val1 =>
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨en0, en0', he0, hwf0, hs0, hc0, hs0', _, he0'⟩ := hok3 val1 rfl
          have hres0 := ih.infer_c2 (chk, Kernel.nbe.ROOT, e) en0 hwf0
            ⟨0, bd' + 1, by omega, root_consChain hwf0.storeInv, engineMetas_eq_of_loose (he1.toLoose.trans he0.toLoose) ▸ hce_orig⟩
            hlp (fun i _ hli => (hclosed i hli).elim) (.Ok val1) en0' hc0
          have hok0 := hres0.2.2 val1 rfl
          have hchk_of_scope : scope ≠ 0#u32 → chk = true := by
            intro hnz; cases chk
            · simp only [Bool.false_eq_true, ↓reduceIte] at hscope
              exact (hnz (Result.ok_injective hscope).symm).elim
            · rfl
          have hclosed_ty : ∀ {s'' : Kernel.nbe.Store} (he_to : StoreExtends en0'.s s'')
              {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {r₀ : Expr W.ζ W.ps.length 0},
              W.E[Γ] ⊢ ok →
              CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r₀ →
              (scope ≠ 0#u32 → ∃ T, W.E[Γ] ⊢ r₀.wkClosed : T ∧ RepR W s'' Γ val1 T) ∧
              ((∃ T₀, W.E[Γ] ⊢ r₀.wkClosed : T₀) → ∃ T, W.E[Γ] ⊢ r₀.wkClosed : T ∧ RepR W s'' Γ val1 T) := by
            intro s'' he_to n Γ r₀ hΓ hr₀
            have hsub0 : ∀ {m : Nat} (σ0 : Subst W.ζ W.ps.length 0 m), r₀.subst σ0 = r₀.wkClosed := by
              intro m σ0; exact subst_zero_eq_wkClosed r₀ σ0
            have htrans : ∀ T0, W.E[type0Ctx (W := W) en0.d.val] ⊢ r₀.wkClosed : T0 →
                RepR W en0'.s (type0Ctx (W := W) en0.d.val) val1 T0 →
                ∃ T, W.E[Γ] ⊢ r₀.wkClosed : T ∧ RepR W s'' Γ val1 T := by
              intro T0 hT0 hrep0
              rcases hlp with ⟨dom, body, hlam | hpi⟩
              · obtain ⟨hv, dv, env', henv', hval, _, hdv_cl⟩ := hok0.2.2.2.1 dom body hlam
                have henv_r : env' = Kernel.nbe.ROOT := by rcases henv' with rfl | rfl <;> rfl
                subst henv_r
                cases hr₀ with
                | bound _ h0 | sort h0 _ | pi h0 _ _ => rw [hlam] at h0; cases h0
                | @lam _ _ _ _ d₀ b₀ h0 hd₀ hb₀ =>
                  rw [hlam] at h0; cases h0
                  rw [← rename_shiftRen_zero (Expr.lam d₀ b₀)] at hT0
                  simp only [Expr.rename, shiftRen_lift] at hT0
                  obtain ⟨B, hB, hteq⟩ := DefeqR.lam_inv hT0 (type0Ctx_wf en0.d.val)
                  obtain ⟨⟨uD, hD⟩, _⟩ := DefeqR.forallE_inv (TypeEq.right hteq).choose_spec
                  let σ0 : Subst W.ζ W.ps.length en0.d.val n := fun _ => .sort .zero
                  have hσ : W.E[Γ] ⊢ σ0 ⊣ type0Ctx (W := W) en0.d.val := type0Subst_wf (Γ := Γ) en0.d.val
                  have hd_sub : (d₀.rename (shiftRen en0.d.val 0)).subst σ0 = d₀.rename (shiftRen n 0) := by
                    rw [Expr.rename_subst, ← Expr.subst_id (d₀.rename (shiftRen n 0)), Expr.rename_subst]
                    congr 1; funext i; exact Fin.elim0 i
                  have hb_sub : (b₀.rename (shiftRen en0.d.val 1)).subst σ0.lift = b₀.rename (shiftRen n 1) := by
                    rw [Expr.rename_subst]
                    conv_rhs => rw [← Expr.subst_id (b₀.rename (shiftRen n 1)), Expr.rename_subst]
                    congr 1; funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
                    have h1 : shiftRen en0.d.val 1 (Fin.last 0) = Fin.last en0.d.val := by ext; simp [shiftRen, Fin.last]
                    have h2 : shiftRen n 1 (Fin.last 0) = Fin.last n := by ext; simp [shiftRen, Fin.last]
                    simp only [Subst.precomp, h1, h2, Subst.lift_last, Subst.id]
                  have hD' : W.E[Γ] ⊢ d₀.rename (shiftRen n 0) : .sort uD := by
                    have hsub := hD.substitution hσ
                    change W.E[Γ] ⊢ (d₀.rename (shiftRen en0.d.val 0)).subst σ0 : .sort uD at hsub
                    rwa [hd_sub] at hsub
                  have hB' : W.E[Γ.snoc (d₀.rename (shiftRen n 0))] ⊢ b₀.rename (shiftRen n 1) : B.subst σ0.lift := by
                    have hsub_lift := hB.substitution (SubstWF.lift ⟨uD, hD⟩ hσ)
                    change W.E[Γ.snoc ((d₀.rename (shiftRen en0.d.val 0)).subst σ0)] ⊢
                      (b₀.rename (shiftRen en0.d.val 1)).subst σ0.lift : B.subst σ0.lift at hsub_lift
                    rwa [hd_sub, hb_sub] at hsub_lift
                  obtain ⟨_, hB'_ty⟩ := Defeq.regular hB'
                  have hlam_ty : W.E[Γ] ⊢ (Expr.lam d₀ b₀).wkClosed :
                      .forallE (d₀.rename (shiftRen n 0)) (B.subst σ0.lift) := by
                    rw [← rename_shiftRen_zero]; simpa [Expr.rename, shiftRen_lift] using DefeqR.lamDF hD' hB'_ty hB'_ty hB' hB'
                  refine ⟨_, hlam_ty, ?_⟩
                  have hdv_rep : RepR W s'' Γ dv (d₀.rename (shiftRen n 0)) := by
                    rw [rename_shiftRen_zero]; exact RepR.mono he_to (hdv_cl rfl hd₀)
                  let σe : Subst W.ζ W.ps.length 0 n := fun i => Fin.elim0 i
                  refine RepR.lamType (σ := σe) (Nat.lt_of_lt_of_le hv he_to.valsLen)
                    ((he_to.valsSame val1.val hv).trans hval)
                    ((root_consChain hwf0.storeInv).mono (hres0.1.store.trans he_to)) hdv_rep hb₀
                    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ?_
                  have hbl : b₀.rename (shiftRen n 1) = b₀.subst σe.lift := by
                    conv_lhs => rw [← Expr.subst_id (b₀.rename (shiftRen n 1)), Expr.rename_subst]
                    congr 1; funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
                    have h2 : shiftRen n 1 (Fin.last 0) = Fin.last n := by ext; simp [shiftRen, Fin.last]
                    simp only [Subst.precomp, h2, Subst.lift_last, Subst.id]
                  rwa [← hbl]
              · obtain ⟨hv, l, hval⟩ := hok0.2.2.1 dom body hpi
                obtain ⟨u, rfl, hu⟩ := repR_of_sort hv hval hrep0
                let σ0 : Subst W.ζ W.ps.length en0.d.val n := fun _ => .sort .zero
                have hσ : W.E[Γ] ⊢ σ0 ⊣ type0Ctx (W := W) en0.d.val := type0Subst_wf (W := W) (Γ := Γ) en0.d.val
                have hT' : W.E[Γ] ⊢ r₀.wkClosed : .sort u := by
                  have hr_sub : (r₀.wkClosed (n := en0.d.val)).subst σ0 = r₀.wkClosed (n := n) := by
                    rw [← rename_shiftRen_zero, Expr.rename_subst]
                    conv_rhs => rw [← rename_shiftRen_zero, ← Expr.subst_id (r₀.rename (shiftRen n 0)), Expr.rename_subst]
                    congr 1; funext i; exact Fin.elim0 i
                  have hsub := hT0.substitution hσ
                  change W.E[Γ] ⊢ (r₀.wkClosed (n := en0.d.val)).subst σ0 : .sort u at hsub
                  rwa [hr_sub] at hsub
                exact ⟨.sort u, hT', RepR.sort (Nat.lt_of_lt_of_le hv he_to.valsLen)
                  ((he_to.valsSame val1.val hv).trans hval) (hu.mono_ext he_to.uLevelsExt)⟩
            have hty0 := hok0.1 (n := en0.d.val) (σ := fun i => Fin.elim0 i) rfl (type0Ctx_wf en0.d.val)
              (root_consChain hwf0.storeInv) hr₀ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            rw [hsub0] at hty0
            refine ⟨fun hnz => ?_, fun ⟨T₀, hT₀⟩ => ?_⟩
            · obtain ⟨T0, hT0, hrep0⟩ := hty0.1 (hchk_of_scope hnz)
              exact htrans T0 hT0 hrep0
            · obtain ⟨T0', hT0'⟩ := cutExpr_closed_strengthen hΓ (type0Ctx_wf en0.d.val) hr₀ hT₀
              obtain ⟨T0, hT0, hrep0⟩ := hty0.2 ⟨T0', hT0'⟩
              exact htrans T0 hT0 hrep0
          have hinfer' := table_insert_spec hwf3.storeInv.inferInv (fun kw hkw' env' e' heq_kw {_} hext'' => by
            have hkw_eq : kw = Std.Array.make 2#usize [Kernel.nbe.ROOT, e] := Result.ok_injective (hkw'.symm.trans hkw)
            have hlt := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
            have henv_eq : env' = Kernel.nbe.ROOT := (List.cons.inj hlt).1
            have he_eq : e' = e := (List.cons.inj (List.cons.inj hlt).2).1
            subst henv_eq; subst he_eq
            have he_to := he0'.store.trans hext''
            refine ⟨fun {k n Γ r σ} hΓ _ hden _ _ => ?_,
              fun d' b' h0 => (hok0.2.2.1 d' b' h0).mono he_to,
              fun d' b' h0 => (by
                obtain ⟨hv, dv, env'', henv'', hval, hdv, hdv_cl⟩ := hok0.2.2.2.1 d' b' h0
                have hr_eq : env'' = Kernel.nbe.ROOT := by rcases henv'' with rfl | rfl <;> rfl
                subst hr_eq
                exact ⟨Nat.lt_of_lt_of_le hv he_to.valsLen, dv, (he_to.valsSame val1.val hv).trans hval,
                  hdv.mono he_to, fun hroot hd₀ => RepR.mono he_to (hdv_cl hroot hd₀)⟩),
              (hok0.2.2.2.2.2 (fun i _ hli => (hclosed i hli).elim)).mono he_to⟩
            obtain ⟨r₀, hr₀⟩ := cutExprDenotes_closed_zero hden 0 (fun i _ => hclosed i)
            rw [← subst_zero_eq_of_closed hr₀ hden hclosed, subst_zero_eq_wkClosed]
            exact hclosed_ty he_to hΓ hr₀) ht'
          obtain ⟨hsext4, hsinv4⟩ := hwf3.storeInv.of_same_vecs (s' := { en3.s with infer := t' })
            rfl rfl rfl hwf3.storeInv.instsEpoch hwf3.storeInv.propVal hwf3.storeInv.sortsInv
            hwf3.storeInv.varsInv hwf3.storeInv.importedInv hwf3.storeInv.constsInv
            hwf3.storeInv.evalInv hinfer' hwf3.storeInv.instsInv
            hwf3.storeInv.equalInv hwf3.storeInv.levelEqsInv hwf3.storeInv.extendedInv
          have he4 : EngineExtends en3 { en3 with s := { en3.s with infer := t' } } := {
            store := hsext4, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          have hwf4 : EngineWF W { en3 with s := { en3.s with infer := t' } } :=
            hwf3.of_ext he4.toLoose hsinv4
          refine ⟨(he1.trans he3).trans he4, hwf4, fun v hv => ?_⟩
          cases hv
          have he_to := he0'.store.trans he4.store
          refine ⟨fun {k n Γ r σ} _ hΓ _ hden _ _ => ?_,
            fun _ h0 => (by rw [hn] at h0; cases h0),
            fun d' b' h0 => (hok0.2.2.1 d' b' h0).mono he_to,
            fun d' b' h0 => (by
              obtain ⟨hv, dv, env'', henv'', hval, hdv, hdv_cl⟩ := hok0.2.2.2.1 d' b' h0
              have hr_eq : env'' = Kernel.nbe.ROOT := by rcases henv'' with rfl | rfl <;> rfl
              subst hr_eq
              exact ⟨Nat.lt_of_lt_of_le hv he_to.valsLen, dv, Kernel.nbe.ROOT, Or.inr rfl,
                (he_to.valsSame val1.val hv).trans hval, hdv.mono he_to,
                fun hroot hd₀ => RepR.mono he_to (hdv_cl hroot hd₀)⟩),
            fun h0 => (by rw [hn] at h0; cases h0),
            fun _ => (hok0.2.2.2.2.2 (fun i _ hli => (hclosed i hli).elim)).mono he_to⟩
          obtain ⟨r₀, hr₀⟩ := cutExprDenotes_closed_zero hden 0 (fun i _ => hclosed i)
          rw [← subst_zero_eq_of_closed hr₀ hden hclosed, subst_zero_eq_wkClosed]
          have hct := hclosed_ty he_to hΓ hr₀
          exact ⟨fun hc => hct.1 (hscope_nz hc), hct.2⟩

end Probe
