import Probe.TableHelpers

open Aeneas Aeneas.Std Metalean

namespace Probe

/-! ## Backward Store Restriction, Monotonicity & `StoreInv` Preservation -/

theorem consChainEnv_restrict {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    (hinv : StoreInv W s₁) (hext : StoreExtends s₁ s₂)
    {e : Kernel.nbe.EnvId} {k : Nat}
    (he : e.val < s₁.envs.val.length)
    (hc : ConsChainEnv s₂.envs.val e k) :
    ConsChainEnv s₁.envs.val e k := by
  induction hc with
  | @root e' he₂ hl hs hf =>
    obtain ⟨_, _, hl', hs', hf', _⟩ := hext.envsSame e'.val he
    exact .root he (hl'.symm.trans hl) (hs'.symm.trans hs) (hf'.symm.trans hf)
  | @cons e' k' he₂ hl hs hf hb hpar ih =>
    obtain ⟨hp', _, hl', hs', hf', _⟩ := hext.envsSame e'.val he
    have hne : e'.val ≠ 0 := by
      intro h0
      obtain ⟨_, hl0, _, _, _, _, _⟩ := hinv.rootEnv
      have hl1 : (s₁.envs.val[e'.val]'he).len.val = k' + 1 := by rw [← hl']; exact hl
      simp [h0, hl0] at hl1
    obtain ⟨hpar_lt, hbase_lt, _, _⟩ := hinv.envNodesInv e'.val he hne
    have ih' := ih (by rw [hp']; exact Nat.lt_trans hpar_lt he)
    rw [hp'] at ih'
    exact .cons he (by rw [← hl']; exact hl) (hs'.symm.trans hs) (hf'.symm.trans hf) hbase_lt ih'

theorem envChainGet_restrict {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    (hinv : StoreInv W s₁) (hext : StoreExtends s₁ s₂)
    {e : Kernel.nbe.EnvId} {i : Nat} {v : Kernel.nbe.V}
    (he : e.val < s₁.envs.val.length)
    (hg : EnvChainGet s₂.envs.val e i v) :
    EnvChainGet s₁.envs.val e i v ∧ v.val < s₁.vals.val.length := by
  induction hg with
  | @zero e' he₂ hpos hf =>
    obtain ⟨_, hv', hl', _, hf', _⟩ := hext.envsSame e'.val he
    have hne : e'.val ≠ 0 := by
      intro h0
      obtain ⟨_, hl0, _, _, _, _, _⟩ := hinv.rootEnv
      have hl1 : (s₁.envs.val[e'.val]'he).len.val > 0 := by rw [← hl']; exact hpos
      simp [h0, hl0] at hl1
    obtain ⟨_, _, hv_lt, _⟩ := hinv.envNodesInv e'.val he hne
    rw [hv']
    exact ⟨.zero he (by rw [← hl']; exact hpos) (hf'.symm.trans hf), hv_lt⟩
  | @succ e' i' v' he₂ hpos hf hpar ih =>
    obtain ⟨hp', _, hl', _, hf', _⟩ := hext.envsSame e'.val he
    have hne : e'.val ≠ 0 := by
      intro h0
      obtain ⟨_, hl0, _, _, _, _, _⟩ := hinv.rootEnv
      have hl1 : (s₁.envs.val[e'.val]'he).len.val > 0 := by rw [← hl']; exact hpos
      simp [h0, hl0] at hl1
    obtain ⟨hpar_lt, _, _, _⟩ := hinv.envNodesInv e'.val he hne
    obtain ⟨hg', hv'⟩ := ih (by rw [hp']; exact Nat.lt_trans hpar_lt he)
    rw [hp'] at hg'
    exact ⟨.succ he (by rw [← hl']; exact hpos) (hf'.symm.trans hf) hg', hv'⟩

theorem envChainGet_val_lt {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {e : Kernel.nbe.EnvId} {i : Nat} {v : Kernel.nbe.V}
    (hg : EnvChainGet s.envs.val e i v) : v.val < s.vals.val.length := by
  induction hg with
  | @zero e' he hpos _ =>
    have hne : e'.val ≠ 0 := by
      intro h0; obtain ⟨_, hl0, _, _, _, _, _⟩ := hinv.rootEnv; simp [h0, hl0] at hpos
    exact (hinv.envNodesInv e' he hne).2.2.1
  | succ _ _ _ _ ih => exact ih

theorem consChainEnv_in_bounds {s : Kernel.nbe.Store}
    {e : Kernel.nbe.EnvId} {k : Nat}
    (hc : ConsChainEnv s.envs.val e k) : e.val < s.envs.val.length := by
  cases hc with
  | root he _ _ _ => exact he
  | cons he _ _ _ _ _ => exact he

theorem consChainEnv_fields {s : Kernel.nbe.Store}
    {e : Kernel.nbe.EnvId} {k : Nat}
    (hc : ConsChainEnv s.envs.val e k) :
    ∃ (he : e.val < s.envs.val.length),
      (s.envs.val[e.val]'he).len.val = k ∧
      (s.envs.val[e.val]'he).subst = Kernel.nbe.NONE ∧
      (s.envs.val[e.val]'he).frame_start = Kernel.nbe.NONE := by
  cases hc with
  | root he hl hs hf => exact ⟨he, by simp [hl], hs, hf⟩
  | cons he hl hs hf _ _ => exact ⟨he, hl, hs, hf⟩

theorem RepR.in_bounds {W : EvalWorld} {s : Kernel.nbe.Store} {n : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {e : Expr W.ζ W.ps.length n}
    (h : RepR W s Γ v e) : v.val < s.vals.val.length := by
  cases h with
  | sort hv _ _ | var hv _ _ _ | pi hv _ _ _ _ _ _ | lam hv _ _ _ _ _ _
  | lamType hv _ _ _ _ _ _ _ => exact hv

theorem RepR.ne_unused {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {e : Expr W.ζ W.ps.length n}
    (h : RepR W s Γ v e) : v ≠ Kernel.nbe.UNUSED := by
  intro heq; subst heq
  obtain ⟨_, hu0⟩ := hinv.unusedZero
  cases h with
  | sort _ hval _ | var _ _ hval _ | pi _ hval _ _ _ _ _ | lam _ hval _ _ _ _ _
  | lamType _ hval _ _ _ _ _ _ =>
    simp [Kernel.nbe.UNUSED, hu0] at hval

theorem RepR.isCutWhnfVal {W : EvalWorld} {s : Kernel.nbe.Store} {n : Nat}
    {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {e : Expr W.ζ W.ps.length n}
    (h : RepR W s Γ v e) : IsCutWhnfVal s v := by
  cases h with
  | sort hv hval _ => exact ⟨hv, by rw [hval]; trivial⟩
  | var hv _ hval _ => exact ⟨hv, by rw [hval]⟩
  | pi hv hval _ _ _ _ _ => exact ⟨hv, by rw [hval]; trivial⟩
  | lam hv hval _ _ _ _ _ => exact ⟨hv, by rw [hval]; trivial⟩
  | lamType hv hval _ _ _ _ _ _ => exact ⟨hv, by rw [hval]; trivial⟩

theorem RepR.restrict {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    (hinv : StoreInv W s₁) (hext : StoreExtends s₁ s₂)
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {e : Expr W.ζ W.ps.length n}
    (hv₁ : v.val < s₁.vals.val.length)
    (h : RepR W s₂ Γ v e) :
    RepR W s₁ Γ v e := by
  induction h with
  | @sort Γ' v' l u hv₂ hval hu =>
    have hval₁ : (s₁.vals.val[v'.val]'hv₁).val = .«Sort» l := (hext.valsSame v'.val hv₁).symm.trans hval
    have hl := hinv.sortLevelsInBounds v'.val hv₁ l hval₁
    exact .sort hv₁ hval₁ (univDenotes_restrict hext.uLevelsExt hinv.uLevelsInMem hinv.uLevelsAcyclic hl hu)
  | @var Γ' v' lvl ty hv₂ hlvl hval _ ih =>
    have hval₁ : (s₁.vals.val[v'.val]'hv₁).val = .Neutral (.Var lvl ty) 0#u32 :=
      (hext.valsSame v'.val hv₁).symm.trans hval
    have htylt := hinv.acyclic v'.val hv₁
    rw [hval₁] at htylt
    exact .var hv₁ hlvl hval₁ (ih (Nat.lt_trans htylt hv₁))
  | @pi k' Γ' v' dom body env d b σ hv₂ hval hc hd hb hlb _ ih =>
    have hval₁ : (s₁.vals.val[v'.val]'hv₁).val = .Pi dom env body := (hext.valsSame v'.val hv₁).symm.trans hval
    have henvlt := hinv.valEnvsInBounds v'.val hv₁
    rw [hval₁] at henvlt
    have hc₁ := consChainEnv_restrict hinv hext henvlt hc
    refine .pi hv₁ hval₁ hc₁ hd hb (fun i hli => ?_) (fun i hli u hg₁ => ?_)
    · obtain ⟨u, hg₂, hun⟩ := hlb i hli
      exact ⟨u, (envChainGet_restrict hinv hext henvlt hg₂).1, hun⟩
    · have hg₂ := hg₁.mono hext
      have hu₁ := (envChainGet_restrict hinv hext henvlt hg₂).2
      exact ih i hli u hg₂ hu₁
  | @lam k' Γ' v' dom body env d b σ hv₂ hval hc hd hb hlb _ ih =>
    have hval₁ : (s₁.vals.val[v'.val]'hv₁).val = .Lam dom env body := (hext.valsSame v'.val hv₁).symm.trans hval
    have henvlt := hinv.valEnvsInBounds v'.val hv₁
    rw [hval₁] at henvlt
    have hc₁ := consChainEnv_restrict hinv hext henvlt hc
    refine .lam hv₁ hval₁ hc₁ hd hb (fun i hli => ?_) (fun i hli u hg₁ => ?_)
    · obtain ⟨u, hg₂, hun⟩ := hlb i hli
      exact ⟨u, (envChainGet_restrict hinv hext henvlt hg₂).1, hun⟩
    · have hg₂ := hg₁.mono hext
      have hu₁ := (envChainGet_restrict hinv hext henvlt hg₂).2
      exact ih i hli u hg₂ hu₁
  | @lamType k' Γ' v' dv env body D b B σ hv₂ hval hc _ hbd hlb _ hty ihd ih =>
    have hval₁ : (s₁.vals.val[v'.val]'hv₁).val = .LamType dv env body := (hext.valsSame v'.val hv₁).symm.trans hval
    have hdvlt := hinv.acyclic v'.val hv₁
    rw [hval₁] at hdvlt
    have henvlt := hinv.valEnvsInBounds v'.val hv₁
    rw [hval₁] at henvlt
    have hc₁ := consChainEnv_restrict hinv hext henvlt hc
    refine .lamType hv₁ hval₁ hc₁ (ihd (Nat.lt_trans hdvlt.1 hv₁)) hbd (fun i hli => ?_) (fun i hli u hg₁ => ?_) hty
    · obtain ⟨u, hg₂, hun⟩ := hlb i hli
      exact ⟨u, (envChainGet_restrict hinv hext henvlt hg₂).1, hun⟩
    · have hg₂ := hg₁.mono hext
      have hu₁ := (envChainGet_restrict hinv hext henvlt hg₂).2
      exact ih i hli u hg₂ hu₁

theorem IsSortVal.mono {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂) {v : Kernel.nbe.V}
    (h : IsSortVal s₁ v) : IsSortVal s₂ v := by
  obtain ⟨hv, l, hl⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hv hext.valsLen, l, (hext.valsSame v.val hv).trans hl⟩

theorem IsVarVal.mono {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂) {v : Kernel.nbe.V}
    (h : IsVarVal s₁ v) : IsVarVal s₂ v := by
  obtain ⟨hv, lvl, ty, hl⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hv hext.valsLen, lvl, ty, (hext.valsSame v.val hv).trans hl⟩

theorem IsCutWhnfVal.mono {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂) {v : Kernel.nbe.V}
    (h : IsCutWhnfVal s₁ v) : IsCutWhnfVal s₂ v := by
  obtain ⟨hv, hm⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hv hext.valsLen, by rw [hext.valsSame v.val hv]; exact hm⟩

theorem EnvBoundRep.mono {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂)
    {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {env : Kernel.nbe.EnvId} {e : U32}
    {σ : Subst W.ζ W.ps.length k n} (h : EnvBoundRep W s₁ Γ env k e σ) :
    EnvBoundRep W s₂ Γ env k e σ := by
  intro i hli
  obtain ⟨⟨u', hg', hun⟩, hrep⟩ := h i hli
  refine ⟨⟨u', hg'.mono hext, hun⟩, fun u hg => ?_⟩
  have hu : u = u' := EnvChainGet.functional hg (hg'.mono hext)
  subst hu
  exact (hrep u hg').mono hext

theorem EnvBoundTyped.mono {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store}
    (hinv : StoreInv W s₁) (hext : StoreExtends s₁ s₂)
    {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {env : Kernel.nbe.EnvId} {e : U32}
    {σ : Subst W.ζ W.ps.length k n} (henv : env.val < s₁.envs.val.length)
    (h : EnvBoundTyped W s₁ Γ env k e σ) :
    EnvBoundTyped W s₂ Γ env k e σ := by
  intro i hli u hg
  have hg₁ := (envChainGet_restrict hinv hext henv hg).1
  obtain ⟨hu, lvl, ty, hlvl, hval, hσ, hty⟩ := h i hli u hg₁
  exact ⟨Nat.lt_of_lt_of_le hu hext.valsLen, lvl, ty, hlvl,
    (hext.valsSame u.val hu).trans hval, hσ, hty.mono hext⟩

theorem CutPiValue.mono {W : EvalWorld} {metas : Nat → Option Kernel.scope_backend.Meta}
    {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂) {v : Kernel.nbe.V}
    (h : CutPiValue W metas s₁ v) : CutPiValue W metas s₂ v := by
  obtain ⟨hv, hm⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hv hext.valsLen, ?_⟩
  rw [hext.valsSame v.val hv]
  revert hm; cases (s₁.vals.val[v.val]'hv).val with
  | Pi d env b => rintro ⟨k, bd, hk, hc, hd, hb, hcd, hcb⟩; exact ⟨k, bd, hk, hc.mono hext, hd, hb, hcd, hcb⟩
  | LamType dv env b => rintro ⟨k, bd, hk, hc, hdv, hb, hcb⟩; exact ⟨k, bd, hk, hc.mono hext, hdv.mono hext, hb, hcb⟩
  | _ => intro h; exact h

theorem CutConvEligible.mono {W : EvalWorld} {metas : Nat → Option Kernel.scope_backend.Meta}
    {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂) {rank : Nat} {x y : Kernel.nbe.V}
    (h : CutConvEligible W metas s₁ rank x y) : CutConvEligible W metas s₂ rank x y := by
  cases rank with
  | zero =>
    rcases h with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx.mono hext, hy.mono hext⟩
  | succ r =>
    rcases h with rfl | ⟨hx, hy⟩ | ⟨hx, hy, hdom, hbod⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hx.mono hext, hy.mono hext⟩)
    · exact Or.inr (Or.inr ⟨hx.mono hext, hy.mono hext,
        fun s' d₁ d₂ hext' => hdom s' d₁ d₂ (hext.trans hext'),
        fun s' u b₁ b₂ hext' => hbod s' u b₁ b₂ (hext.trans hext')⟩)

theorem CutConvEligible.isCutWhnfVal {W : EvalWorld} {metas : Nat → Option Kernel.scope_backend.Meta}
    {s : Kernel.nbe.Store} {rank : Nat} {x y : Kernel.nbe.V}
    (h : CutConvEligible W metas s rank x y) (hne : x ≠ y) :
    IsCutWhnfVal s x ∧ IsCutWhnfVal s y := by
  have pi_whnf : ∀ v, CutPiValue W metas s v → IsCutWhnfVal s v := by
    intro v ⟨hv, hm⟩; refine ⟨hv, ?_⟩
    revert hm; cases (s.vals.val[v.val]'hv).val <;> simp
  have sort_whnf : ∀ v, IsSortVal s v → IsCutWhnfVal s v := by
    intro v ⟨hv, l, hl⟩; exact ⟨hv, by rw [hl]; trivial⟩
  cases rank with
  | zero =>
    rcases h with rfl | ⟨hx, hy⟩
    · exact (hne rfl).elim
    · exact ⟨sort_whnf _ hx, sort_whnf _ hy⟩
  | succ r =>
    rcases h with rfl | ⟨hx, hy⟩ | ⟨hx, hy, _, _⟩
    · exact (hne rfl).elim
    · exact ⟨sort_whnf _ hx, sort_whnf _ hy⟩
    · exact ⟨pi_whnf _ hx, pi_whnf _ hy⟩

/-! ### Unified `StoreInv` and `EngineWF` Preservation -/

private theorem lift_whnfDomain_mono {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hext : StoreExtends s s') {v : Nat} (hv : v < s.vals.val.length) (hv' : v < s'.vals.val.length)
    (hslot : s'.vals.val[v]'hv' = s.vals.val[v]'hv)
    (hwd : (s.vals.val[v]'hv).whnf_or_domain ≠ Kernel.nbe.NONE →
      match (s.vals.val[v]'hv).val with
      | .Lam d env _ | .Pi d env _ =>
        ∀ {s'' : Kernel.nbe.Store}, StoreExtends s s'' →
          ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
            {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
            ConsChainEnv s''.envs.val env k →
            CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d r →
            EnvBoundRep W s'' Γ env k d σ →
            RepR W s'' Γ (s.vals.val[v]'hv).whnf_or_domain (r.subst σ)
      | .Neutral (.Var _ _) sp => sp = 0#u32 → (s.vals.val[v]'hv).whnf_or_domain.val = v
      | _ => True) :
    (s'.vals.val[v]'hv').whnf_or_domain ≠ Kernel.nbe.NONE →
    match (s'.vals.val[v]'hv').val with
    | .Lam d env _ | .Pi d env _ =>
      ∀ {s'' : Kernel.nbe.Store}, StoreExtends s' s'' →
        ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv s''.envs.val env k →
          CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d r →
          EnvBoundRep W s'' Γ env k d σ →
          RepR W s'' Γ (s'.vals.val[v]'hv').whnf_or_domain (r.subst σ)
    | .Neutral (.Var _ _) sp => sp = 0#u32 → (s'.vals.val[v]'hv').whnf_or_domain.val = v
    | _ => True := by
  intro hne
  rw [hslot] at hne ⊢
  have h := hwd hne
  cases hval : (s.vals.val[v]'hv).val with
  | Neutral hd sp =>
    cases hd with
    | Var _ _ => simp only [hval] at h ⊢; exact h
    | _ => simp only [hval] at h ⊢
  | Lam _ _ _ | Pi _ _ _ => simp only [hval] at h ⊢; exact fun {_} hext'' => h (hext.trans hext'')
  | _ => simp only [hval] at h ⊢

theorem StoreExtends.of_same_vecs {s s' : Kernel.nbe.Store}
    (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs) (hu : s'.u = s.u) :
    StoreExtends s s' where
  valsLen := by rw [hvals]
  valsSame := fun i hi => by simp [hvals]
  envsLen := by rw [henvs]
  envsSame := fun i hi => by simp [henvs]
  uLevelsExt := fun _ _ h => by rw [hu]; exact h

theorem StoreInv.of_same_vecs {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hinv : StoreInv W s)
    (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs) (hu : s'.u = s.u)
    (hie : s'.insts.epoch ≠ 0#u32)
    (hpv : s'.prop_val ≠ Kernel.nbe.UNUSED → ∃ (hv : s'.prop_val.val < s'.vals.val.length),
      (s'.vals.val[s'.prop_val.val]'hv).val = .«Sort» 0#u32)
    (hsorts : TableInv s'.sorts (fun kw v => ∀ l : U32, kw = Array.make 2#usize [0#u32, l] →
      ∃ (hv : v.val < s'.vals.val.length), (s'.vals.val[v.val]'hv).val = .«Sort» l))
    (hvars : TableInv s'.vars (fun kw v => ∀ lvl ty : U32, kw = Array.make 2#usize [lvl, ty] →
      ∃ (hv : v.val < s'.vals.val.length), (s'.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32))
    (himp : TableInv s'.imported (fun kw r => ∀ l : U32, kw = Array.make 2#usize [0#u32, l] →
      ∀ u, UnivDenotes W.srcLevels W.ps W.hnodup l u → UnivDenotes (arenaCell s'.u.levels) W.ps W.hnodup r u))
    (hconsts : TableInv s'.consts (fun kw v => ∀ e : U32, kw = Array.make 2#usize [Kernel.nbe.NONE, e] →
      ∀ l u, W.nodes e.val = some (.«Sort» l) → UnivDenotes W.srcLevels W.ps W.hnodup l u →
      ∃ (hv : v.val < s'.vals.val.length) (l' : U32), (s'.vals.val[v.val]'hv).val = .«Sort» l' ∧
        UnivDenotes (arenaCell s'.u.levels) W.ps W.hnodup l' u))
    (heval : TableInv s'.eval (fun kw v => ∀ (env : Kernel.nbe.EnvId) (e : U32), kw = Array.make 2#usize [env, e] →
      ∀ {s'' : Kernel.nbe.Store}, StoreExtends s s'' →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          ConsChainEnv s''.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W s'' Γ env k e σ → RepR W s'' Γ v (r.subst σ)) ∧
        IsCutWhnfVal s'' v))
    (hinfer : TableInv s'.infer (fun kw p => ∀ (env : Kernel.nbe.EnvId) (e : U32), kw = Array.make 2#usize [env, e] →
      ∀ {s'' : Kernel.nbe.Store}, StoreExtends s s'' →
        (∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
          {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
          W.E[Γ] ⊢ ok → ConsChainEnv s''.envs.val env k → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup e r →
          EnvBoundRep W s'' Γ env k e σ → EnvBoundTyped W s'' Γ env k e σ →
          (p.2 ≠ 0#u32 → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W s'' Γ p.1 T) ∧
          ((∃ T₀, W.E[Γ] ⊢ r.subst σ : T₀) → ∃ T, W.E[Γ] ⊢ r.subst σ : T ∧ RepR W s'' Γ p.1 T)) ∧
        (∀ d b, W.nodes e.val = some (.Pi d b) → IsSortVal s'' p.1) ∧
        (∀ d b, W.nodes e.val = some (.Lam d b) →
          ∃ (hp : p.1.val < s''.vals.val.length) (dv : Kernel.nbe.V),
            (s''.vals.val[p.1.val]'hp).val = .LamType dv env b ∧ IsCutWhnfVal s'' dv ∧
            (∀ {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {d₀ : Expr W.ζ W.ps.length 0},
              env = Kernel.nbe.ROOT → CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d d₀ →
              RepR W s'' Γ dv d₀.wkClosed)) ∧
        IsCutWhnfVal s'' p.1))
    (hinsts : LossyInv s'.insts (fun key val => ∀ (p a : Kernel.nbe.V), Kernel.table.pack p a = Result.ok key →
      ∀ {s'' : Kernel.nbe.Store}, StoreExtends s s'' → ∀ {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
        {dom body : U32} {env : Kernel.nbe.EnvId} {b : Expr W.ζ W.ps.length (k + 1)}
        {σ : Subst W.ζ W.ps.length k n} {arg : Expr W.ζ W.ps.length n} (hv : p.val < s''.vals.val.length),
        (s''.vals.val[p.val]'hv).val = .Pi dom env body → ConsChainEnv s''.envs.val env k →
        CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
        (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) → ∃ u, EnvChainGet s''.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) →
        (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) → ∀ u, EnvChainGet s''.envs.val env (k - 1 - i.val) u → RepR W s'' Γ u (σ i)) →
        (LooseIn W.nodes body 0 → a ≠ Kernel.nbe.UNUSED ∧ RepR W s'' Γ a arg) →
        RepR W s'' Γ val ((b.subst σ.lift).inst arg)))
    (hequal : ∀ (i : Nat) (hi : i < s'.equal.val.length),
      TableInv (s'.equal.val[i]'hi) (fun kw _ => ∀ x y : Kernel.nbe.V, kw = Array.make 2#usize [x, y] → StrongConvPost W s x y))
    (hleq : ∀ p ∈ s'.level_eqs.contents.entries, p.2 = true → ∀ {s'' : Kernel.nbe.Store}, StoreExtends s s'' →
      ∀ u v, UnivDenotes (arenaCell s''.u.levels) W.ps W.hnodup p.1.1 u →
        UnivDenotes (arenaCell s''.u.levels) W.ps W.hnodup p.1.2 v → u = v)
    (hext_inv : EnvIndexInv s'.extended) :
    StoreExtends s s' ∧ StoreInv W s' := by
  have hext : StoreExtends s s' := StoreExtends.of_same_vecs hvals henvs hu
  exact ⟨hext, {
    acyclic := by intro v hv; simpa [hvals, henvs] using hinv.acyclic v (by rw [← hvals]; exact hv),
    uLevelsInMem := by rw [hu]; exact hinv.uLevelsInMem,
    uLevelsAcyclic := by rw [hu]; exact hinv.uLevelsAcyclic,
    sortLevelsInBounds := by rw [hvals, hu]; exact hinv.sortLevelsInBounds,
    zeroLevel := by rw [hu]; exact hinv.zeroLevel,
    instsEpoch := hie,
    extendedInv := hext_inv,
    unusedZero := by rw [hvals]; exact hinv.unusedZero,
    rootEnv := by rw [henvs]; exact hinv.rootEnv,
    envBaseZero := by rw [henvs]; exact hinv.envBaseZero,
    valEnvsInBounds := by rw [hvals, henvs]; exact hinv.valEnvsInBounds,
    envNodesInv := by rw [hvals, henvs]; exact hinv.envNodesInv,
    propVal := hpv, sortsInv := hsorts, varsInv := hvars, importedInv := himp, constsInv := hconsts,
    evalInv := fun slot hslot hne env e hkw {_} hext'' => heval slot hslot hne env e hkw (hext.trans hext''),
    inferInv := fun slot hslot hne env e hkw {_} hext'' => hinfer slot hslot hne env e hkw (hext.trans hext''),
    instsInv := fun slot hslot hep p a hpk {_} hext'' => hinsts slot hslot hep p a hpk (hext.trans hext''),
    equalInv := fun i hi slot hslot hne x y hkw => StrongConvPost.mono hext (hequal i hi slot hslot hne x y hkw),
    levelEqsInv := fun p hp ht {_} hext'' => hleq p hp ht (hext.trans hext''),
    whnfDomainInv := fun v hv =>
      lift_whnfDomain_mono hext (by rw [← hvals]; exact hv) hv (by simp [hvals]) (hinv.whnfDomainInv v _),
    redInv := by rw [hvals]; exact hinv.redInv }⟩

theorem StoreInv.upd_u {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {u' : Kernel.term.Universes}
    (hmem : u'.levels.base.len = 0#usize ∧ u'.levels.base.values.val = [] ∧ u'.levels.base.flat = none)
    (hacyc : ∀ (i : Nat) (hi : i < u'.levels.tail.val.length),
      match u'.levels.tail.val[i]'hi with
      | .Succ a => a.val < i
      | .Max a b | .IMax a b => a.val < i ∧ b.val < i
      | _ => True)
    (haext : ArenaExt s.u.levels u'.levels) :
    let s' := { s with u := u' }
    StoreExtends s s' ∧ StoreInv W s' := by
  intro s'
  have hext : StoreExtends s s' := {
    valsLen := Nat.le_refl _, valsSame := fun _ _ => rfl,
    envsLen := Nat.le_refl _, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    uLevelsExt := haext }
  have hlen : s.u.levels.tail.val.length ≤ u'.levels.tail.val.length := by
    by_contra hlt; have hlt' := Nat.lt_of_not_le hlt
    have hcell : arenaCell s.u.levels u'.levels.tail.val.length = some (s.u.levels.tail.val[u'.levels.tail.val.length]'hlt') := by
      rw [uLevels_inMem_arenaCell hinv.uLevelsInMem, List.getElem?_eq_getElem hlt']
    have hcell' := haext _ _ hcell
    rw [uLevels_inMem_arenaCell hmem, List.getElem?_eq_none (Nat.le_refl _)] at hcell'; cases hcell'
  refine ⟨hext, {
    acyclic := hinv.acyclic,
    uLevelsInMem := hmem,
    uLevelsAcyclic := hacyc,
    sortLevelsInBounds := fun v hv l hl => Nat.lt_of_lt_of_le (hinv.sortLevelsInBounds v hv l hl) hlen,
    zeroLevel := haext 0 .Zero hinv.zeroLevel,
    instsEpoch := hinv.instsEpoch,
    extendedInv := hinv.extendedInv,
    unusedZero := hinv.unusedZero,
    rootEnv := hinv.rootEnv,
    envBaseZero := hinv.envBaseZero,
    valEnvsInBounds := hinv.valEnvsInBounds,
    envNodesInv := hinv.envNodesInv,
    propVal := hinv.propVal,
    sortsInv := hinv.sortsInv,
    varsInv := hinv.varsInv,
    importedInv := fun slot hslot hne l hkw u hu => (hinv.importedInv slot hslot hne l hkw u hu).mono_ext haext,
    constsInv := fun slot hslot hne e hkw l u hn hu => by
      obtain ⟨hv, l', hl', hu'⟩ := hinv.constsInv slot hslot hne e hkw l u hn hu
      exact ⟨hv, l', hl', hu'.mono_ext haext⟩,
    evalInv := fun slot hslot hne env e hkw {_} hext'' => hinv.evalInv slot hslot hne env e hkw (hext.trans hext''),
    inferInv := fun slot hslot hne env e hkw {_} hext'' => hinv.inferInv slot hslot hne env e hkw (hext.trans hext''),
    instsInv := fun slot hslot hne p a hpk {_} hext'' => hinv.instsInv slot hslot hne p a hpk (hext.trans hext''),
    equalInv := fun i hi slot hslot hne x y hkw => StrongConvPost.mono hext (hinv.equalInv i hi slot hslot hne x y hkw),
    levelEqsInv := fun p hp ht {_} hext'' => hinv.levelEqsInv p hp ht (hext.trans hext''),
    whnfDomainInv := fun v hv => lift_whnfDomain_mono hext hv hv rfl (hinv.whnfDomainInv v hv),
    redInv := hinv.redInv }⟩

theorem StoreInv.push_val {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {val : Kernel.nbe.Val} {vals' : alloc.vec.Vec Kernel.nbe.Slot}
    (hpush : vals'.val = s.vals.val ++ [⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩])
    (hval_acyc : match val with
      | .Neutral (.Var _ ty) _ => ty.val < s.vals.val.length
      | .Pi _ env _ | .Lam _ env _ =>
        ∀ i u, EnvChainGet s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < s.vals.val.length
      | .LamType dv env _ =>
        dv.val < s.vals.val.length ∧
        ∀ i u, EnvChainGet s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < s.vals.val.length
      | _ => True)
    (hval_env : match val with
      | .Pi _ env _ | .Lam _ env _ | .LamType _ env _ => env.val < s.envs.val.length
      | _ => True)
    (hsort_b : ∀ l, val = .«Sort» l → l.val < s.u.levels.tail.val.length) :
    let s' := { s with vals := vals' }
    StoreExtends s s' ∧ StoreInv W s' := by
  intro s'
  have hlen : s'.vals.val.length = s.vals.val.length + 1 := by simp [s', hpush]
  have hext : StoreExtends s s' := {
    valsLen := by omega,
    valsSame := fun i hi => by simp [s', hpush, List.getElem_append_left hi],
    envsLen := Nat.le_refl _,
    envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    uLevelsExt := fun _ _ h => h }
  have liftVal : ∀ (i : Nat) (hi : i < s.vals.val.length),
      ∃ hi' : i < s'.vals.val.length, (s'.vals.val[i]'hi').val = (s.vals.val[i]'hi).val :=
    fun i hi => ⟨Nat.lt_of_lt_of_le hi hext.valsLen, hext.valsSame i hi⟩
  refine ⟨hext, {
    acyclic := fun i hi => by
      by_cases hlt : i < s.vals.val.length
      · have hslot : s'.vals.val[i]'hi = s.vals.val[i]'hlt := by simp [s', hpush, List.getElem_append_left hlt]
        rw [hslot]; exact hinv.acyclic i hlt
      · have hi_eq : i = s.vals.val.length := by omega
        have hslot : s'.vals.val[i]'hi = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by
          simp [s', hpush, hi_eq]
        rw [hslot, hi_eq]; cases val with
        | Neutral hd sp => cases hd <;> exact hval_acyc
        | _ => exact hval_acyc,
    uLevelsInMem := hinv.uLevelsInMem,
    uLevelsAcyclic := hinv.uLevelsAcyclic,
    sortLevelsInBounds := fun v hv l hl => by
      by_cases hlt : v < s.vals.val.length
      · exact hinv.sortLevelsInBounds v hlt l ((hext.valsSame v hlt).symm.trans hl)
      · have hv_eq : v = s.vals.val.length := by omega
        have hslot : s'.vals.val[v]'hv = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by
          simp [s', hpush, hv_eq]
        rw [hslot] at hl; exact hsort_b l hl,
    zeroLevel := hinv.zeroLevel,
    instsEpoch := hinv.instsEpoch,
    extendedInv := hinv.extendedInv,
    unusedZero := by
      obtain ⟨h0, hu⟩ := hinv.unusedZero
      obtain ⟨h0', heq⟩ := liftVal 0 h0
      exact ⟨h0', heq.trans hu⟩,
    rootEnv := hinv.rootEnv,
    envBaseZero := hinv.envBaseZero,
    valEnvsInBounds := fun i hi => by
      by_cases hlt : i < s.vals.val.length
      · have hslot : s'.vals.val[i]'hi = s.vals.val[i]'hlt := by simp [s', hpush, List.getElem_append_left hlt]
        rw [hslot]; exact hinv.valEnvsInBounds i hlt
      · have hi_eq : i = s.vals.val.length := by omega
        have hslot : s'.vals.val[i]'hi = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by
          simp [s', hpush, hi_eq]
        rw [hslot]; cases val <;> exact hval_env,
    envNodesInv := fun e he hne => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv.envNodesInv e he hne
      exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hext.valsLen, h4⟩,
    propVal := fun hne => by
      obtain ⟨hv, hval⟩ := hinv.propVal hne
      obtain ⟨hv', heq⟩ := liftVal _ hv
      exact ⟨hv', heq.trans hval⟩,
    sortsInv := fun slot hslot hne l hkw => by
      obtain ⟨hv, hval⟩ := hinv.sortsInv slot hslot hne l hkw
      obtain ⟨hv', heq⟩ := liftVal _ hv
      exact ⟨hv', heq.trans hval⟩,
    varsInv := fun slot hslot hne lvl ty hkw => by
      obtain ⟨hv, hval⟩ := hinv.varsInv slot hslot hne lvl ty hkw
      obtain ⟨hv', heq⟩ := liftVal _ hv
      exact ⟨hv', heq.trans hval⟩,
    importedInv := hinv.importedInv,
    constsInv := fun slot hslot hne e hkw l u hn hu => by
      obtain ⟨hv, l', hl', hu'⟩ := hinv.constsInv slot hslot hne e hkw l u hn hu
      obtain ⟨hv', heq⟩ := liftVal _ hv
      exact ⟨hv', l', heq.trans hl', hu'⟩,
    evalInv := fun slot hslot hne env e hkw {_} hext'' => hinv.evalInv slot hslot hne env e hkw (hext.trans hext''),
    inferInv := fun slot hslot hne env e hkw {_} hext'' => hinv.inferInv slot hslot hne env e hkw (hext.trans hext''),
    instsInv := fun slot hslot hne p a hpk {_} hext'' => hinv.instsInv slot hslot hne p a hpk (hext.trans hext''),
    equalInv := fun i hi slot hslot hne x y hkw => StrongConvPost.mono hext (hinv.equalInv i hi slot hslot hne x y hkw),
    levelEqsInv := fun p hp ht {_} hext'' => hinv.levelEqsInv p hp ht (hext.trans hext''),
    whnfDomainInv := fun v hv => by
      by_cases hlt : v < s.vals.val.length
      · exact lift_whnfDomain_mono hext hlt hv (by simp [s', hpush, List.getElem_append_left hlt]) (hinv.whnfDomainInv v hlt)
      · dsimp only; intro hne
        have hv_eq : v = s.vals.val.length := by omega
        have hslot : s'.vals.val[v]'hv = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by simp [s', hpush, hv_eq]
        rw [hslot] at hne; exact (hne rfl).elim,
    redInv := fun v hv => by
      by_cases hlt : v < s.vals.val.length
      · have hslot : s'.vals.val[v]'hv = s.vals.val[v]'hlt := by simp [s', hpush, List.getElem_append_left hlt]
        rw [hslot]; exact hinv.redInv v hlt
      · have hv_eq : v = s.vals.val.length := by omega
        have hslot : s'.vals.val[v]'hv = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by simp [s', hpush, hv_eq]
        rw [hslot]; cases val with
        | Neutral h sp => cases h <;> simp
        | _ => simp }⟩

theorem StoreInv.set_slot_meta {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {idx : Nat} (hidx : idx < s.vals.val.length)
    {newSlot : Kernel.nbe.Slot} {vals' : alloc.vec.Vec Kernel.nbe.Slot}
    (hset : vals'.val = s.vals.val.set idx newSlot)
    (hval_eq : newSlot.val = (s.vals.val[idx]'hidx).val)
    (hwd_idx : newSlot.whnf_or_domain ≠ Kernel.nbe.NONE →
      match newSlot.val with
      | .Lam d env _ | .Pi d env _ =>
        ∀ {s'' : Kernel.nbe.Store}, StoreExtends { s with vals := vals' } s'' →
          ∀ {k n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
            {r : Expr W.ζ W.ps.length k} {σ : Subst W.ζ W.ps.length k n},
            ConsChainEnv s''.envs.val env k →
            CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup d r →
            EnvBoundRep W s'' Γ env k d σ →
            RepR W s'' Γ newSlot.whnf_or_domain (r.subst σ)
      | .Neutral (.Var _ _) sp => sp = 0#u32 → newSlot.whnf_or_domain.val = idx
      | _ => True)
    (hred_idx : match newSlot.val with
      | .Neutral (.Var _ _) sp => sp = 0#u32 → newSlot.red = Kernel.nbe.NONE ∨ newSlot.red = 4294967294#u32
      | _ => True) :
    let s' := { s with vals := vals' }
    StoreExtends s s' ∧ StoreInv W s' := by
  intro s'
  have hlen : s'.vals.val.length = s.vals.val.length := by simp [s', hset]
  have hgetVal : ∀ (i : Nat) (hi : i < s.vals.val.length),
      (s'.vals.val[i]'(by omega)).val = (s.vals.val[i]'hi).val := by
    intro i hi
    by_cases h : i = idx
    · subst h; simp [s', hset, List.getElem_set_self, hval_eq]
    · simp [s', hset, List.getElem_set_ne (Ne.symm h)]
  have hext : StoreExtends s s' := {
    valsLen := by omega, valsSame := hgetVal,
    envsLen := Nat.le_refl _, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    uLevelsExt := fun _ _ h => h }
  refine ⟨hext, {
    acyclic := fun i hi => by
      have hi₀ : i < s.vals.val.length := by omega
      rw [hgetVal i hi₀]; exact hinv.acyclic i hi₀,
    uLevelsInMem := hinv.uLevelsInMem,
    uLevelsAcyclic := hinv.uLevelsAcyclic,
    sortLevelsInBounds := fun v hv l hl => by
      have hv₀ : v < s.vals.val.length := by omega
      exact hinv.sortLevelsInBounds v hv₀ l ((hgetVal v hv₀).symm.trans hl),
    zeroLevel := hinv.zeroLevel,
    instsEpoch := hinv.instsEpoch,
    extendedInv := hinv.extendedInv,
    unusedZero := by
      obtain ⟨h0, hu⟩ := hinv.unusedZero
      exact ⟨by omega, (hgetVal 0 h0).trans hu⟩,
    rootEnv := hinv.rootEnv,
    envBaseZero := hinv.envBaseZero,
    valEnvsInBounds := fun i hi => by
      have hi₀ : i < s.vals.val.length := by omega
      rw [hgetVal i hi₀]; exact hinv.valEnvsInBounds i hi₀,
    envNodesInv := fun e he hne => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv.envNodesInv e he hne
      exact ⟨h1, h2, by show (s.envs.val[e]'he).value.val < s'.vals.val.length; omega, h4⟩,
    propVal := fun hne => by
      obtain ⟨hv, hval⟩ := hinv.propVal hne
      exact ⟨by show s.prop_val.val < s'.vals.val.length; omega, (hgetVal _ hv).trans hval⟩,
    sortsInv := fun slot hslot hne l hkw => by
      obtain ⟨hv, hval⟩ := hinv.sortsInv slot hslot hne l hkw
      exact ⟨by show slot.value.val < s'.vals.val.length; omega, (hgetVal _ hv).trans hval⟩,
    varsInv := fun slot hslot hne lvl ty hkw => by
      obtain ⟨hv, hval⟩ := hinv.varsInv slot hslot hne lvl ty hkw
      exact ⟨by show slot.value.val < s'.vals.val.length; omega, (hgetVal _ hv).trans hval⟩,
    importedInv := hinv.importedInv,
    constsInv := fun slot hslot hne e hkw l u hn hu => by
      obtain ⟨hv, l', hl', hu'⟩ := hinv.constsInv slot hslot hne e hkw l u hn hu
      exact ⟨by show slot.value.val < s'.vals.val.length; omega, l', (hgetVal _ hv).trans hl', hu'⟩,
    evalInv := fun slot hslot hne env e hkw {_} hext'' => hinv.evalInv slot hslot hne env e hkw (hext.trans hext''),
    inferInv := fun slot hslot hne env e hkw {_} hext'' => hinv.inferInv slot hslot hne env e hkw (hext.trans hext''),
    instsInv := fun slot hslot hne p a hpk {_} hext'' => hinv.instsInv slot hslot hne p a hpk (hext.trans hext''),
    equalInv := fun i hi slot hslot hne x y hkw => StrongConvPost.mono hext (hinv.equalInv i hi slot hslot hne x y hkw),
    levelEqsInv := fun p hp ht {_} hext'' => hinv.levelEqsInv p hp ht (hext.trans hext''),
    whnfDomainInv := fun v hv => by
      by_cases h : v = idx
      · subst h; dsimp only; intro hne
        have hslot : s'.vals.val[v]'hv = newSlot := by simp [s', hset, List.getElem_set_self]
        rw [hslot] at hne ⊢; exact hwd_idx hne
      · have hv₀ : v < s.vals.val.length := by omega
        exact lift_whnfDomain_mono hext hv₀ hv (by simp [s', hset, List.getElem_set_ne (Ne.symm h)]) (hinv.whnfDomainInv v hv₀),
    redInv := fun v hv => by
      by_cases h : v = idx
      · subst h
        have hslot : s'.vals.val[v]'hv = newSlot := by simp [s', hset, List.getElem_set_self]
        rw [hslot]; exact hred_idx
      · have hv₀ : v < s.vals.val.length := by omega
        have hslot : s'.vals.val[v]'hv = s.vals.val[v]'hv₀ := by simp [s', hset, List.getElem_set_ne (Ne.symm h)]
        rw [hslot]; exact hinv.redInv v hv₀ }⟩

theorem StoreInv.push_env {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {node : Kernel.nbe.EnvNode} {envs' : alloc.vec.Vec Kernel.nbe.EnvNode}
    {ext' : Kernel.nbe.env_index.EnvIndex} {k : Nat}
    (hpush : envs'.val = s.envs.val ++ [node])
    (hc : ConsChainEnv s.envs.val node.parent k)
    (hlen : node.len.val = k + 1) (hsub : node.subst = Kernel.nbe.NONE)
    (hfs : node.frame_start = Kernel.nbe.NONE)
    (hval_lt : node.value.val < s.vals.val.length)
    (hbase : ∃ (hb : node.base.val < s.envs.val.length),
      (s.envs.val[node.base.val]'hb).len = 0#u32 ∧
      (s.envs.val[node.base.val]'hb).frame_start = Kernel.nbe.NONE)
    (hext_inv : EnvIndexInv ext') :
    let s' := { s with envs := envs', extended := ext' }
    StoreExtends s s' ∧ StoreInv W s' := by
  intro s'
  have hpar_lt := consChainEnv_in_bounds hc
  have hlen' : s'.envs.val.length = s.envs.val.length + 1 := by simp [s', hpush]
  have hext : StoreExtends s s' := {
    valsLen := Nat.le_refl _, valsSame := fun _ _ => rfl,
    envsLen := by omega,
    envsSame := fun i hi => by simp [s', hpush, List.getElem_append_left hi],
    uLevelsExt := fun _ _ h => h }
  refine ⟨hext, {
    acyclic := fun i hi => by
      have h := hinv.acyclic i hi
      have henv := hinv.valEnvsInBounds i hi
      cases hval : (s.vals.val[i]'hi).val with
      | Neutral hd sp => cases hd <;> (simp only [hval] at h ⊢; try exact h)
      | Pi _ _ _ | Lam _ _ _ =>
        simp only [hval] at h henv ⊢
        exact fun idx u hg hne => h idx u (envChainGet_restrict hinv hext henv hg).1 hne
      | LamType _ _ _ =>
        simp only [hval] at h henv ⊢
        exact ⟨h.1, fun idx u hg hne => h.2 idx u (envChainGet_restrict hinv hext henv hg).1 hne⟩
      | _ => simp only [hval] at h ⊢,
    uLevelsInMem := hinv.uLevelsInMem,
    uLevelsAcyclic := hinv.uLevelsAcyclic,
    sortLevelsInBounds := hinv.sortLevelsInBounds,
    zeroLevel := hinv.zeroLevel,
    instsEpoch := hinv.instsEpoch,
    extendedInv := hext_inv,
    unusedZero := hinv.unusedZero,
    rootEnv := by
      obtain ⟨h0, hr⟩ := hinv.rootEnv
      exact ⟨by omega, by simpa [s', hpush, List.getElem_append_left h0] using hr⟩,
    envBaseZero := fun e k' hc' => by
      have he' := consChainEnv_in_bounds hc'
      by_cases hlt : e.val < s.envs.val.length
      · have hc₀ := consChainEnv_restrict hinv hext hlt hc'
        obtain ⟨he₀, hb₀, hbl, hbf⟩ := hinv.envBaseZero e k' hc₀
        have hbe : (s'.envs.val[e.val]'he').base = (s.envs.val[e.val]'he₀).base := by
          simp [s', hpush, List.getElem_append_left hlt]
        have hb' : (s'.envs.val[e.val]'he').base.val < s'.envs.val.length := by rw [hbe]; omega
        have hbEq : s'.envs.val[(s'.envs.val[e.val]'he').base.val]'hb' =
            s.envs.val[(s.envs.val[e.val]'he₀).base.val]'hb₀ := by
          simp only [hbe]; simp [s', hpush, List.getElem_append_left hb₀]
        exact ⟨he', hb', by rw [hbEq]; exact hbl, by rw [hbEq]; exact hbf⟩
      · have he_eq : e.val = s.envs.val.length := by omega
        obtain ⟨hb, hbl, hbf⟩ := hbase
        have hbe : (s'.envs.val[e.val]'he').base = node.base := by
          simp [s', hpush, he_eq, List.getElem_append_right (Nat.le_refl _)]
        have hb' : (s'.envs.val[e.val]'he').base.val < s'.envs.val.length := by rw [hbe]; omega
        have hbEq : s'.envs.val[(s'.envs.val[e.val]'he').base.val]'hb' =
            s.envs.val[node.base.val]'hb := by
          simp only [hbe]; simp [s', hpush, List.getElem_append_left hb]
        exact ⟨he', hb', by rw [hbEq]; exact hbl, by rw [hbEq]; exact hbf⟩,
    valEnvsInBounds := fun i hi => by
      have h := hinv.valEnvsInBounds i hi
      cases hval : (s.vals.val[i]'hi).val <;> simp only [hval] at h ⊢ <;> omega,
    envNodesInv := fun e he hne => by
      by_cases hlt : e < s.envs.val.length
      · have heq : s'.envs.val[e]'he = s.envs.val[e]'hlt := by simp [s', hpush, List.getElem_append_left hlt]
        have ⟨hpl, hbl, hvl, hrest⟩ := hinv.envNodesInv e hlt hne
        rw [heq]
        exact ⟨hpl, by show (s.envs.val[e]'hlt).base.val < s'.envs.val.length; omega, hvl,
          fun k' hk' hc' => hrest k' hk' (consChainEnv_restrict hinv hext (Nat.lt_trans hpl hlt) hc')⟩
      · have he_eq : e = s.envs.val.length := by omega
        have heq : s'.envs.val[e]'he = node := by
          simp [s', hpush, he_eq]
        rw [heq, he_eq]
        refine ⟨hpar_lt, by obtain ⟨hb, _, _⟩ := hbase; show node.base.val < s'.envs.val.length; omega,
          hval_lt, fun k' _ hc' => ?_⟩
        have hc₀ := consChainEnv_restrict hinv hext hpar_lt hc'
        have hk_eq := ConsChainEnv.unique_len hc₀ hc
        subst hk_eq
        exact ⟨hlen, hsub, hfs⟩,
    propVal := hinv.propVal,
    sortsInv := hinv.sortsInv,
    varsInv := hinv.varsInv,
    importedInv := hinv.importedInv,
    constsInv := hinv.constsInv,
    evalInv := fun slot hslot hne env e hkw {_} hext'' => hinv.evalInv slot hslot hne env e hkw (hext.trans hext''),
    inferInv := fun slot hslot hne env e hkw {_} hext'' => hinv.inferInv slot hslot hne env e hkw (hext.trans hext''),
    instsInv := fun slot hslot hne p a hpk {_} hext'' => hinv.instsInv slot hslot hne p a hpk (hext.trans hext''),
    equalInv := fun i hi slot hslot hne x y hkw => StrongConvPost.mono hext (hinv.equalInv i hi slot hslot hne x y hkw),
    levelEqsInv := fun p hp ht {_} hext'' => hinv.levelEqsInv p hp ht (hext.trans hext''),
    whnfDomainInv := fun v hv => lift_whnfDomain_mono hext hv hv rfl (hinv.whnfDomainInv v hv),
    redInv := hinv.redInv }⟩

theorem EngineWF.of_ext {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) (hext : EngineExtendsLoose en en') (hinv' : StoreInv W en'.s) :
    EngineWF W en' where
  storeInv := hinv'
  firstTrial := by rw [hext.firstTrialEq]; exact hwf.firstTrial
  noLocals := by rw [hext.localsEq]; exact hwf.noLocals
  scopeNZ := by rw [hext.scopeEq]; exact hwf.scopeNZ
  paramsEq := by rw [hext.paramsEq]; exact hwf.paramsEq
  nodesMatch := by
    intro e
    have : engineNodes en' e = engineNodes en e := by simp [engineNodes, hext.nodesEq, hext.tEq]
    rw [this]; exact hwf.nodesMatch e
  srcLevelsMatch := by intro l; rw [hext.tEq]; exact hwf.srcLevelsMatch l
  metaWF := by
    have : engineMetas en' = engineMetas en := by funext e; simp [engineMetas, hext.metaEq, hext.tEq]
    rw [this]; exact hwf.metaWF



/-! ## `View`, `Universes`, and `Engine` Helper Specs -/

theorem CutExprDenotes.subst_eq_of_loose_agree_het
    {ζ : Sigs} {nodes : Nat → Option Kernel.expr_ast.Node}
    {srcLevels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k₁ k₂ n : Nat} {e : U32} {r₁ : Expr ζ ps.length k₁} {r₂ : Expr ζ ps.length k₂}
    {σ₁ : Subst ζ ps.length k₁ n} {σ₂ : Subst ζ ps.length k₂ n}
    (h₁ : CutExprDenotes nodes srcLevels ps hnodup e r₁)
    (h₂ : CutExprDenotes nodes srcLevels ps hnodup e r₂)
    (hagree : ∀ (i₁ : Fin k₁) (i₂ : Fin k₂),
      k₁ - 1 - i₁.val = k₂ - 1 - i₂.val →
      LooseIn nodes e (k₁ - 1 - i₁.val) →
      σ₁ i₁ = σ₂ i₂) :
    r₁.subst σ₁ = r₂.subst σ₂ := by
  induction h₁ generalizing k₂ n with
  | sort hn hu =>
    cases h₂ with
    | sort hn2 hu2 =>
      rw [hn] at hn2; cases hn2
      rw [UnivDenotes.functional hu hu2]; rfl
    | bound _ hn2 | pi hn2 _ _ | lam hn2 _ _ => rw [hn] at hn2; cases hn2
  | @bound n1 e' idx hlt1 hn =>
    cases h₂ with
    | @bound _ _ idx2 hlt2 hn2 =>
      rw [hn] at hn2; cases hn2
      simp only [Expr.subst]
      apply hagree ⟨n1 - 1 - idx.val, by omega⟩ ⟨k₂ - 1 - idx.val, by omega⟩
      · simp; omega
      · have : n1 - 1 - (n1 - 1 - idx.val) = idx.val := by omega
        rw [this]; exact .bound hn
    | sort hn2 _ | pi hn2 _ _ | lam hn2 _ _ => rw [hn] at hn2; cases hn2
  | @pi n1 e' d b td tb hn hd hb ihd ihb =>
    cases h₂ with
    | pi hn2 hd2 hb2 =>
      rw [hn] at hn2; cases hn2
      simp only [Expr.subst]
      congr 1
      · exact ihd hd2 (fun i₁ i₂ heq hli => hagree i₁ i₂ heq (.piDom hn hli))
      · refine ihb hb2 (fun i₁ i₂ heq hli => ?_)
        revert heq hli
        refine Fin.lastCases ?_ ?_ i₁
        · intro heq _
          have hi₂_last : i₂ = Fin.last k₂ := by
            ext; have := i₂.isLt; simp only [Fin.val_last] at heq ⊢; omega
          subst hi₂_last; simp [Subst.lift]
        · intro j₁ heq hli
          have hj₁_lt := j₁.isLt; have hi₂_lt := i₂.isLt
          have hi₂_ne : i₂.val < k₂ := by simp only [Fin.val_castSucc] at heq; omega
          have hlift1 : σ₁.lift j₁.castSucc = (σ₁ j₁).wk := by simp [Subst.lift, j₁.isLt]
          have hlift2 : σ₂.lift i₂ = (σ₂ ⟨i₂.val, hi₂_ne⟩).wk := by simp [Subst.lift, hi₂_ne]
          rw [hlift1, hlift2]
          congr 1
          apply hagree j₁ ⟨i₂.val, hi₂_ne⟩ (by simp only [Fin.val_castSucc] at heq ⊢; omega)
          have hidx : n1 + 1 - 1 - j₁.castSucc.val = (n1 - 1 - j₁.val) + 1 := by simp only [Fin.val_castSucc]; omega
          exact .piBody hn (by rwa [hidx] at hli)
    | sort hn2 _ | bound _ hn2 | lam hn2 _ _ => rw [hn] at hn2; cases hn2
  | @lam n1 e' d b td tb hn hd hb ihd ihb =>
    cases h₂ with
    | lam hn2 hd2 hb2 =>
      rw [hn] at hn2; cases hn2
      simp only [Expr.subst]
      congr 1
      · exact ihd hd2 (fun i₁ i₂ heq hli => hagree i₁ i₂ heq (.lamDom hn hli))
      · refine ihb hb2 (fun i₁ i₂ heq hli => ?_)
        revert heq hli
        refine Fin.lastCases ?_ ?_ i₁
        · intro heq _
          have hi₂_last : i₂ = Fin.last k₂ := by
            ext; have := i₂.isLt; simp only [Fin.val_last] at heq ⊢; omega
          subst hi₂_last; simp [Subst.lift]
        · intro j₁ heq hli
          have hj₁_lt := j₁.isLt; have hi₂_lt := i₂.isLt
          have hi₂_ne : i₂.val < k₂ := by simp only [Fin.val_castSucc] at heq; omega
          have hlift1 : σ₁.lift j₁.castSucc = (σ₁ j₁).wk := by simp [Subst.lift, j₁.isLt]
          have hlift2 : σ₂.lift i₂ = (σ₂ ⟨i₂.val, hi₂_ne⟩).wk := by simp [Subst.lift, hi₂_ne]
          rw [hlift1, hlift2]
          congr 1
          apply hagree j₁ ⟨i₂.val, hi₂_ne⟩ (by simp only [Fin.val_castSucc] at heq ⊢; omega)
          have hidx : n1 + 1 - 1 - j₁.castSucc.val = (n1 - 1 - j₁.val) + 1 := by simp only [Fin.val_castSucc]; omega
          exact .lamBody hn (by rwa [hidx] at hli)
    | sort hn2 _ | bound _ hn2 | pi hn2 _ _ => rw [hn] at hn2; cases hn2

theorem engine_view_spec (en : Kernel.nbe.Engine) :
    Kernel.nbe.Engine.view en = Result.ok
      ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ := rfl

theorem view_node_spec {W : EvalWorld} {en : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {e : U32} {n : Kernel.expr_ast.Node}
    (h : Kernel.nbe.View.node ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ e = Result.ok n) :
    W.nodes e.val = some n := by
  unfold Kernel.nbe.View.node at h
  simp only [lift, bind_ok] at h
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Kernel.expr_ast.Node)
      en.nodes (UScalar.cast .Usize e) = Result.ok en.nodes.val[e.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [hget, bind_ok] at h
  have hmatch := hwf.nodesMatch e.val
  unfold engineNodes at hmatch
  cases hnd : en.nodes.val[e.val]? with
  | some n0 =>
    rw [hnd] at h hmatch
    have := Result.ok_injective h; subst this; exact hmatch.symm
  | none =>
    rw [hnd] at h hmatch
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    have hst_eq : st = en.t.scope := (Result.ok_injective (by
      simpa [Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref] using hst)).symm
    subst hst_eq
    have hcell := arena_get_cell h
    rw [U32.cast_Usize_val_eq] at hcell
    rw [← hmatch]; exact hcell

theorem view_meta_spec {en : Kernel.nbe.Engine}
    {e : U32} {m : Kernel.scope_backend.Meta}
    (h : Kernel.nbe.View.impl.meta ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ e = Result.ok m) :
    engineMetas en e.val = some m := by
  unfold Kernel.nbe.View.impl.meta at h
  simp only [lift, bind_ok] at h
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Kernel.scope_backend.Meta)
      en.meta (UScalar.cast .Usize e) = Result.ok en.meta.val[e.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [hget, bind_ok] at h
  unfold engineMetas
  cases hm : en.meta.val[e.val]? with
  | some m0 =>
    rw [hm] at h; have := Result.ok_injective h; subst this; rfl
  | none =>
    rw [hm] at h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    have hst_eq : st = en.t.scope := (Result.ok_injective (by
      simpa [Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref] using hst)).symm
    subst hst_eq
    have hcell := arena_get_cell h
    rw [U32.cast_Usize_val_eq] at hcell
    exact hcell

theorem view_has_free_spec {en : Kernel.nbe.Engine} (hnoloc : en.locals.val = []) (e : U32) :
    Kernel.nbe.View.has_free ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ e = Result.ok false := by
  unfold Kernel.nbe.View.has_free
  have hempty : core.slice.Slice.is_empty en.locals.deref = Result.ok true := by
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, hnoloc]
  rw [hempty, bind_ok]; rfl

theorem view_val_spec {en : Kernel.nbe.Engine} {v : Kernel.nbe.V} {val : Kernel.nbe.Val}
    (h : Kernel.nbe.View.val ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ v = Result.ok val) :
    ∃ (hv : v.val < en.s.vals.val.length), (en.s.vals.val[v.val]'hv).val = val := by
  unfold Kernel.nbe.View.val at h
  simp only [lift, bind_ok] at h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  obtain ⟨hv, hsl⟩ := vec_index_eq_ok hslot
  simp only [U32.cast_Usize_val_eq] at hv hsl
  have heq := Result.ok_injective h
  exact ⟨hv, by rw [hsl, heq]⟩

theorem view_is_pi_spec {en : Kernel.nbe.Engine} {v : Kernel.nbe.V} {b : Bool}
    (h : Kernel.nbe.View.is_pi ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ v = Result.ok b) :
    ∃ (hv : v.val < en.s.vals.val.length),
      (b = true ↔ match (en.s.vals.val[v.val]'hv).val with | .Pi _ _ _ | .LamType _ _ _ => True | _ => False) := by
  unfold Kernel.nbe.View.is_pi at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  obtain ⟨hv, hveq⟩ := view_val_spec hval
  refine ⟨hv, ?_⟩
  rw [hveq]
  cases val <;> simp_all

theorem view_root_of_spec {en : Kernel.nbe.Engine} {env : Kernel.nbe.EnvId} {k : Nat}
    (hc : ConsChainEnv en.s.envs.val env k) :
    Kernel.nbe.View.root_of ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ env =
      Result.ok Kernel.nbe.ROOT := by
  obtain ⟨he, _, hsub, _⟩ := consChainEnv_fields hc
  unfold Kernel.nbe.View.root_of
  simp only [lift, bind_ok]
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.nbe.EnvNode)
      en.s.envs (UScalar.cast .Usize env) = Result.ok (en.s.envs.val[env.val]'he) := by
    simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize]
    have hge : en.s.envs.slice[UScalar.cast .Usize env]? = some (en.s.envs.val[env.val]'he) := by
      change en.s.envs.val[(UScalar.cast .Usize env).val]? = some (en.s.envs.val[env.val]'he)
      rw [U32.cast_Usize_val_eq, List.getElem?_eq_getElem he]
    rw [hge]
  rw [hidx, bind_ok, hsub]; unfold Kernel.nbe.NONE; rfl


private theorem u32_max_val : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem u32_sub_val {a b c : U32} (h : (a - b : Result U32) = Result.ok c) :
    c.val = a.val - b.val := by
  simp only [HSub.hSub, Sub.sub, UScalar.sub] at h
  split at h
  · simp at h
  · have heq := Result.ok_injective h; subst heq
    have hlt : a.val - b.val < 2 ^ 32 := by
      have : a.val < 2 ^ 32 := a.bv.isLt; omega
    change (BitVec.ofNat 32 (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u32_add_val {a b c : U32} (h : (a + b : Result U32) = Result.ok c) :
    c.val = a.val + b.val := by
  change UScalar.add a b = Result.ok c at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · have heq := Result.ok_injective h; rw [← heq]; simp
  · simp at h

theorem view_lookup_loop_spec {en : Kernel.nbe.Engine}
    {env0 : Kernel.nbe.EnvId} {i : U32} {node : Kernel.nbe.EnvNode}
    {res : _root_.Sum (core.result.Result Kernel.nbe.V Kernel.nbe.Failure) Kernel.nbe.V}
    (v : Kernel.nbe.View) (hvs : v.s = en.s) :
    ∀ {e : Kernel.nbe.EnvId} {k : Nat},
      ConsChainEnv en.s.envs.val e k →
      (∃ he : e.val < en.s.envs.val.length, en.s.envs.val[e.val]'he = node) →
      i.val < k →
      Kernel.nbe.View.lookup_loop v en.t en.s en.env en.known env0 i node = Result.ok res →
      match res with
      | .inl (.Ok val) | .inr val => EnvChainGet en.s.envs.val e i.val val
      | .inl (.Err _) => True := by
  have hmain : ∀ i node res,
      Kernel.nbe.View.lookup_loop v en.t en.s en.env en.known env0 i node = Result.ok res →
      ∀ {e : Kernel.nbe.EnvId} {k : Nat},
        ConsChainEnv en.s.envs.val e k →
        (∃ he : e.val < en.s.envs.val.length, en.s.envs.val[e.val]'he = node) →
        i.val < k →
        match res with
        | .inl (.Ok val) | .inr val => EnvChainGet en.s.envs.val e i.val val
        | .inl (.Err _) => True := by
    intro i node res h; refine (@Kernel.nbe.View.lookup_loop.fixpoint_induct v
      (fun fn => ∀ t s e0 k0 env0 i node res,
        s = en.s →
        fn t s e0 k0 env0 i node = Result.ok res →
        ∀ {e : Kernel.nbe.EnvId} {k : Nat},
          ConsChainEnv en.s.envs.val e k →
          (∃ he : e.val < en.s.envs.val.length, en.s.envs.val[e.val]'he = node) →
          i.val < k →
          match res with
          | .inl (.Ok val) | .inr val => EnvChainGet en.s.envs.val e i.val val
          | .inl (.Err _) => True) ?_ ?_) en.t en.s en.env en.known env0 i node res rfl h
    · exact admissible_pi_prop fun t => admissible_pi_prop fun s => admissible_pi_prop fun e0 =>
        admissible_pi_prop fun k0 => admissible_pi_prop fun env0 => admissible_pi_prop fun i =>
        admissible_pi_prop fun node => admissible_pi_prop fun res => admissible_imp_const fun _ =>
        admissible_apply_arg t (admissible_apply_arg s (admissible_apply_arg e0
          (admissible_apply_arg k0 (admissible_apply_arg env0 (admissible_apply_arg i
            (admissible_apply_arg node (admissible_eq_ok res _)))))))
    · intro fn ih t s e0 k0 env0 i node res hs hres e k hcc hnd hilt
      subst hs
      obtain ⟨he, hnode⟩ := hnd
      obtain ⟨_, hlen, _, hfs⟩ := consChainEnv_fields hcc
      have hfs_node : node.frame_start = Kernel.nbe.NONE := by rw [← hnode]; exact hfs
      dsimp only at hres
      simp only [hfs_node, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres
      split at hres
      · rename_i hi0; subst hi0
        have heq := Result.ok_injective hres; subst heq
        rw [← hnode]
        exact .zero he (by omega) hfs
      · rename_i hne0
        obtain ⟨i2, hi2, hres⟩ := bind_eq_ok hres
        simp only [lift, bind_ok] at hres
        obtain ⟨node1, hnode1, hres⟩ := bind_eq_ok hres
        rw [hvs] at hnode1
        obtain ⟨hpar_lt, hnode1_eq⟩ := vec_index_eq_ok hnode1
        simp only [U32.cast_Usize_val_eq] at hpar_lt hnode1_eq
        cases hcc with
        | root _ _ _ _ => omega
        | cons _ hl1 _ _ _ hpar =>
          have hi2_val : i2.val = i.val - 1 := by
            have h1 : (1#u32).val = 1 := rfl
            rw [u32_sub_val hi2, h1]
          have hi_pos : 1 ≤ i.val := by
            by_contra h0; apply hne0; exact UScalar.eq_of_val_eq (by change i.val = 0; omega)
          have hpos : (en.s.envs.val[e.val]'he).len.val > 0 := by omega
          have hpar_eq : node.parent = (en.s.envs.val[e.val]'he).parent := by rw [← hnode]
          simp only [hpar_eq] at hpar_lt hnode1_eq
          have hih := ih t en.s e0 k0 env0 i2 node1 res rfl hres hpar ⟨hpar_lt, hnode1_eq⟩ (by omega)
          have hi_succ : i.val = i2.val + 1 := by omega
          rw [hi_succ]
          cases res with
          | inl r => cases r with
            | Ok val => exact .succ he hpos hfs (by simpa [hnode] using hih)
            | Err _ => trivial
          | inr val => exact .succ he hpos hfs (by simpa [hnode] using hih)
  intro e k hcc hnd hilt hcall
  exact hmain i node res hcall hcc hnd hilt

theorem view_lookup_spec {W : EvalWorld} {en : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {env : Kernel.nbe.EnvId} {k : Nat} {i : U32} {val : Kernel.nbe.V}
    (hc : ConsChainEnv en.s.envs.val env k)
    (h : Kernel.nbe.View.lookup ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ env i =
      Result.ok (.Ok val)) :
    i.val < k ∧ EnvChainGet en.s.envs.val env i.val val := by
  unfold Kernel.nbe.View.lookup at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  obtain ⟨he, hne_eq⟩ := vec_index_eq_ok hnode
  simp only [U32.cast_Usize_val_eq] at he hne_eq
  obtain ⟨_, hlen, _, hfs⟩ := consChainEnv_fields hc
  have hlen_node : node.len.val = k := by rw [← hne_eq]; exact hlen
  have hfs_node : node.frame_start = Kernel.nbe.NONE := by rw [← hne_eq]; exact hfs
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  · rename_i hlt_ge
    have hilt : i.val < k := by
      have : ¬ (i.val ≥ node.len.val) := by simpa [ge_iff_le] using hlt_ge
      omega
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    split at hs
    · rename_i hi0; subst hi0
      simp at hs
      subst hs
      have hv_eq : val = node.value := by
        have := Result.ok_injective h; exact (core.result.Result.Ok.inj this).symm
      subst hv_eq
      exact ⟨hilt, by rw [← hne_eq]; exact .zero he (by omega) hfs⟩
    · have hs_eq := Result.ok_injective hs; subst hs_eq
      obtain ⟨p, hp, h⟩ := bind_eq_ok h
      have hp_eq : p = (i, node) := by
        split at hp
        · simp at hp
          obtain ⟨base, hbase, hp⟩ := bind_eq_ok hp
          obtain ⟨hb_lt, hb_eq⟩ := vec_index_eq_ok hbase
          simp only [U32.cast_Usize_val_eq] at hb_lt hb_eq
          obtain ⟨_, hb₀, hbl0, _⟩ := hwf.storeInv.envBaseZero env k hc
          have hbase_eq : node.base = (en.s.envs.val[env.val]'he).base := by rw [← hne_eq]
          simp only [hbase_eq] at hb_lt hb_eq
          have hbase_len : base.len = 0#u32 := by rw [← hb_eq]; exact hbl0
          obtain ⟨run, hrun, hp⟩ := bind_eq_ok hp
          have hrun_val : run.val = k := by
            have h0 : (0#u32).val = 0 := rfl
            rw [u32_sub_val hrun, hbase_len, h0, hlen_node]; omega
          have hnot_ge : ¬ (run.val ≤ i.val) := by omega
          simp [hnot_ge] at hp
          exact hp.symm
        · exact (Result.ok_injective hp).symm
      subst hp_eq
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hloop := view_lookup_loop_spec (en := en) _ rfl hc ⟨he, hne_eq⟩ hilt hs1
      cases s1 with
      | inl r =>
        have hr : r = .Ok val := Result.ok_injective h; subst hr
        exact ⟨hilt, hloop⟩
      | inr v' =>
        have hv' : v' = val := core.result.Result.Ok.inj (Result.ok_injective h); subst hv'
        exact ⟨hilt, hloop⟩

/-! ### `Universes` and `Engine` Helper Specs -/

theorem universes_succ_spec {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {l r : U32} {u' : Kernel.term.Universes} {ul : Level W.ps.length}
    (hl : UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l ul)
    (h : Kernel.term.Universes.succ s.u l = Result.ok (r, u')) :
    StoreExtends s { s with u := u' } ∧ StoreInv W { s with u := u' } ∧
    r.val < u'.levels.tail.val.length ∧
    UnivDenotes (arenaCell u'.levels) W.ps W.hnodup r (.succ ul) := by
  unfold Kernel.term.Universes.succ Kernel.term.Universes.level at h
  obtain ⟨⟨o, a1, i1⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  obtain ⟨hr_eq, hu_eq⟩ := Prod.mk.inj heq
  subst hr_eq; subst hu_eq
  cases o with
  | none => simp [core.option.Option.expect] at hr1
  | some idx =>
    have hr1_eq : idx = r1 := Result.ok_injective (by simpa [core.option.Option.expect] using hr1)
    subst hr1_eq
    obtain ⟨hmem', hacyc', haext, hlt, hcell⟩ :=
      verified_level_store_intern_spec hinv.uLevelsInMem hinv.uLevelsAcyclic hi
    obtain ⟨hext, hinv'⟩ := hinv.upd_u (u' := { levels := a1, map := i1 }) hmem' hacyc' haext
    obtain ⟨rl, hrl, rfl⟩ := hl
    exact ⟨hext, hinv', hlt, ⟨.succ rl, .succ hcell (hrl.mono_ext haext), rfl⟩⟩

theorem universes_imax_spec {W : EvalWorld} {s : Kernel.nbe.Store} (hinv : StoreInv W s)
    {a b r : U32} {u' : Kernel.term.Universes}
    (ha_lt : a.val < s.u.levels.tail.val.length)
    (hb_lt : b.val < s.u.levels.tail.val.length)
    (h : Kernel.term.Universes.imax s.u a b = Result.ok (r, u')) :
    StoreExtends s { s with u := u' } ∧ StoreInv W { s with u := u' } ∧
    r.val < u'.levels.tail.val.length ∧
    (∀ ua ub, UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup a ua →
      UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup b ub →
      UnivDenotes (arenaCell u'.levels) W.ps W.hnodup r (Level.imax ua ub)) := by
  unfold Kernel.term.Universes.imax at h
  obtain ⟨⟨o, a1, i1⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  obtain ⟨hr_eq, hu_eq⟩ := Prod.mk.inj heq
  subst hr_eq; subst hu_eq
  cases o with
  | none => simp [core.option.Option.expect] at hr1
  | some idx =>
    have hr1_eq : idx = r1 := Result.ok_injective (by simpa [core.option.Option.expect] using hr1)
    subst hr1_eq
    obtain ⟨hmem', hacyc', haext, hlt, hden⟩ :=
      verified_level_store_make_imax_spec (ps := W.ps) (hnodup := W.hnodup)
        hinv.uLevelsInMem hinv.uLevelsAcyclic hinv.zeroLevel ha_lt hb_lt hi
    obtain ⟨hext, hinv'⟩ := hinv.upd_u (u' := { levels := a1, map := i1 }) hmem' hacyc' haext
    exact ⟨hext, hinv', hlt, hden⟩

theorem nbe_id_eq_ok {n : Usize} {i : U32} (h : Kernel.nbe.id n = Result.ok i) :
    i.val = n.val ∧ i < Kernel.nbe.NONE := by
  unfold Kernel.nbe.id at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp [Result.fail] at h
  | Ok j =>
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨_, hlt, h⟩ := bind_eq_ok h
    have hij := Result.ok_injective h; subst hij
    have hst_eq : st = 4294967294#u32 := by
      unfold Kernel.nbe.STUCK at hst
      have hsub : (core.num.U32.MAX - 1#u32 : Result U32) = Result.ok 4294967294#u32 := by
        have hmax : core.num.U32.MAX = 4294967295#u32 := by
          apply UScalar.eq_of_val_eq; simp [core.num.U32.MAX, U32.rMax]
        rw [hmax]
        simp only [HSub.hSub, Sub.sub, UScalar.sub]
        rfl
      rw [hsub] at hst
      exact (Result.ok_injective hst).symm
    subst hst_eq
    have hlt' : j < 4294967294#u32 := by
      unfold massert at hlt; split at hlt
      · assumption
      · simp at hlt
    have hj_val : j.val = n.val := by
      simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar] at hr
      split at hr
      · rename_i hle
        have := core.result.Result.Ok.inj (Result.ok_injective hr); subst this
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
        have hle' : n.val < 2 ^ 32 := by
          simp only [UScalar.max, UScalarTy.numBits] at hle
          omega
        exact hle'
      · cases Result.ok_injective hr
    exact ⟨hj_val, by
      change j.val < (Kernel.nbe.NONE).val
      have : j.val < 4294967294 := hlt'
      have hnone : (Kernel.nbe.NONE).val = 4294967295 := by unfold Kernel.nbe.NONE; rfl
      omega⟩

theorem engine_push_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {val : Kernel.nbe.Val} {v : Kernel.nbe.V}
    (hval_acyc : match val with
      | .Neutral (.Var _ ty) _ => ty.val < en.s.vals.val.length
      | .Pi _ env _ | .Lam _ env _ =>
        ∀ i u, EnvChainGet en.s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < en.s.vals.val.length
      | .LamType dv env _ =>
        dv.val < en.s.vals.val.length ∧
        ∀ i u, EnvChainGet en.s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < en.s.vals.val.length
      | _ => True)
    (hval_env : match val with
      | .Pi _ env _ | .Lam _ env _ | .LamType _ env _ => env.val < en.s.envs.val.length
      | _ => True)
    (hsort_b : ∀ l, val = .«Sort» l → l.val < en.s.u.levels.tail.val.length)
    (h : Kernel.nbe.Engine.push en val = Result.ok (v, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    ∃ (hv : v.val < en'.s.vals.val.length), (en'.s.vals.val[v.val]'hv).val = val := by
  unfold Kernel.nbe.Engine.push at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  obtain ⟨vals', hvals', h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  obtain ⟨hv_rfl, hen_rfl⟩ := Prod.mk.inj heq
  subst hv_rfl; subst hen_rfl
  have hslot_eq : slot = ⟨val, Kernel.nbe.NONE, Kernel.nbe.NONE⟩ := by
    unfold Kernel.nbe.Slot.new at hslot; exact (Result.ok_injective hslot).symm
  subst hslot_eq
  have ⟨hi1_val, _⟩ := nbe_id_eq_ok hi1
  have hpush := vec_push_eq_ok hvals'
  obtain ⟨hsext, hsinv⟩ := hwf.storeInv.push_val hpush
    (by cases val with | Neutral hd _ => cases hd <;> exact hval_acyc | _ => exact hval_acyc)
    (by cases val <;> exact hval_env) hsort_b
  have heext : EngineExtends en { en with s := { en.s with vals := vals' } } := {
    store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
    localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
  have hv_eq : i1.val = en.s.vals.val.length := by simpa [alloc.vec.Vec.len] using hi1_val
  have hv_lt : i1.val < vals'.val.length := by rw [hpush, hv_eq]; simp
  refine ⟨heext, hwf.of_ext heext.toLoose hsinv, hv_lt, ?_⟩
  simp [hpush, hv_eq]

theorem engine_sort_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {l : U32} {v : Kernel.nbe.V}
    (hl : l.val < en.s.u.levels.tail.val.length)
    (h : Kernel.nbe.Engine.sort en l = Result.ok (v, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    ∃ (hv : v.val < en'.s.vals.val.length), (en'.s.vals.val[v.val]'hv).val = .«Sort» l := by
  unfold Kernel.nbe.Engine.sort at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hkw := table_words_fromU64 l
  cases o with
  | some v0 =>
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hfound := table_get_spec hwf.storeInv.sortsInv ho _ hkw
    exact ⟨.refl en, hwf, hfound l rfl⟩
  | none =>
    obtain ⟨⟨v1, en1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hext1, hwf1, hv1, hv1_val⟩ := engine_push_spec hwf trivial trivial (fun l' hl' => by cases hl'; exact hl) hpush
    have hsorts' := table_insert_spec hwf1.storeInv.sortsInv (fun kw hkw' l' heq_kw => by
      have hkw_eq : kw = Std.Array.make 2#usize [0#u32, l] := Result.ok_injective (hkw'.symm.trans hkw)
      have hll : l' = l := by
        have := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
        exact (List.cons.inj (List.cons.inj this).2).1
      subst hll; exact ⟨hv1, hv1_val⟩) ht'
    obtain ⟨hsext2, hsinv2⟩ := hwf1.storeInv.of_same_vecs (s' := { en1.s with sorts := t' })
      rfl rfl rfl hwf1.storeInv.instsEpoch hwf1.storeInv.propVal hsorts'
      hwf1.storeInv.varsInv hwf1.storeInv.importedInv hwf1.storeInv.constsInv
      hwf1.storeInv.evalInv hwf1.storeInv.inferInv hwf1.storeInv.instsInv
      hwf1.storeInv.equalInv hwf1.storeInv.levelEqsInv hwf1.storeInv.extendedInv
    have hext2 : EngineExtends en1 { en1 with s := { en1.s with sorts := t' } } := {
      store := hsext2, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    exact ⟨hext1.trans hext2, hwf1.of_ext hext2.toLoose hsinv2, hv1, hv1_val⟩

theorem engine_fresh_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {lvl : U32} {ty v : Kernel.nbe.V}
    (hty : ty.val < en.s.vals.val.length)
    (h : Kernel.nbe.Engine.fresh en lvl ty = Result.ok (v, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    ∃ (hv : v.val < en'.s.vals.val.length), (en'.s.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32 := by
  unfold Kernel.nbe.Engine.fresh at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, t⟩, hp, h⟩ := bind_eq_ok h
  have hkw := table_words_pack lvl ty hkey
  obtain ⟨hvars_t, hprobe⟩ := table_probe_spec hwf.storeInv.varsInv hp
  obtain ⟨hsext0, hsinv0⟩ := hwf.storeInv.of_same_vecs (s' := { en.s with vars := t })
    rfl rfl rfl hwf.storeInv.instsEpoch hwf.storeInv.propVal hwf.storeInv.sortsInv
    hvars_t hwf.storeInv.importedInv hwf.storeInv.constsInv
    hwf.storeInv.evalInv hwf.storeInv.inferInv hwf.storeInv.instsInv
    hwf.storeInv.equalInv hwf.storeInv.levelEqsInv hwf.storeInv.extendedInv
  have hext0 : EngineExtends en { en with s := { en.s with vars := t } } := {
    store := hsext0, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
    localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
  have hwf0 := hwf.of_ext hext0.toLoose hsinv0
  cases p with
  | Found v0 =>
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext0, hwf0, hprobe v0 rfl _ hkw lvl ty rfl⟩
  | Vacant slot =>
    obtain ⟨⟨v1, en1⟩, hpush, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hext1, hwf1, hv1, hv1_val⟩ := engine_push_spec hwf0 hty trivial (fun _ h => by cases h) hpush
    have hvars1 := table_insert_at_spec hwf1.storeInv.varsInv (fun kw hkw' lvl' ty' heq_kw => by
      have hkw_eq : kw = Std.Array.make 2#usize [lvl, ty] := Result.ok_injective (hkw'.symm.trans hkw)
      have hlt := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
      have h1 : lvl' = lvl := (List.cons.inj hlt).1
      have h2 : ty' = ty := (List.cons.inj (List.cons.inj hlt).2).1
      subst h1; subst h2; exact ⟨hv1, hv1_val⟩) ht1
    obtain ⟨hsext2, hsinv2⟩ := hwf1.storeInv.of_same_vecs (s' := { en1.s with vars := t1 })
      rfl rfl rfl hwf1.storeInv.instsEpoch hwf1.storeInv.propVal hwf1.storeInv.sortsInv
      hvars1 hwf1.storeInv.importedInv hwf1.storeInv.constsInv
      hwf1.storeInv.evalInv hwf1.storeInv.inferInv hwf1.storeInv.instsInv
      hwf1.storeInv.equalInv hwf1.storeInv.levelEqsInv hwf1.storeInv.extendedInv
    have hext2 : EngineExtends en1 { en1 with s := { en1.s with vars := t1 } } := {
      store := hsext2, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    exact ⟨(hext0.trans hext1).trans hext2, hwf1.of_ext hext2.toLoose hsinv2, hv1, hv1_val⟩

theorem engine_extend_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {parent : Kernel.nbe.EnvId} {k : Nat} {val : Kernel.nbe.V} {env' : Kernel.nbe.EnvId}
    (hk : k < 63) (hc : ConsChainEnv en.s.envs.val parent k)
    (hval_lt : val.val < en.s.vals.val.length)
    (h : Kernel.nbe.Engine.extend en parent val = Result.ok (env', en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    ConsChainEnv en'.s.envs.val env' (k + 1) ∧
    EnvChainGet en'.s.envs.val env' 0 val ∧
    (∀ i u, EnvChainGet en.s.envs.val parent i u → EnvChainGet en'.s.envs.val env' (i + 1) u) ∧
    (∀ i u, EnvChainGet en'.s.envs.val env' (i + 1) u → EnvChainGet en.s.envs.val parent i u) := by
  unfold Kernel.nbe.Engine.extend at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, ei⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hei_inv, hfound_nz⟩ := envIndex_probe_inv hwf.storeInv.extendedInv hp
  cases p with
  | Found e0 =>
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hmatch := envIndex_probe_found hp
    change (do let i ← lift (UScalar.cast .Usize e0); let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.nbe.EnvNode) en.s.envs i; let b ← Kernel.nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq n.parent parent; if b then Kernel.nbe.V.Insts.CoreCmpPartialEqV.eq n.value val else Result.ok false) = Result.ok true at hmatch
    simp only [lift, bind_ok] at hmatch
    obtain ⟨n0, hn0, hmatch⟩ := bind_eq_ok hmatch
    obtain ⟨he0, hn0_eq⟩ := vec_index_eq_ok hn0
    simp only [U32.cast_Usize_val_eq] at he0 hn0_eq
    obtain ⟨b, hb, hmatch⟩ := bind_eq_ok hmatch
    have hpar_eq : n0.parent = parent := by
      have hb_eq : b = decide (n0.parent = parent) := (Result.ok_injective (by
        simpa [Kernel.nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq, core.cmp.impls.PartialEqU32.eq] using hb)).symm
      subst hb_eq
      by_cases hp0 : n0.parent = parent
      · exact hp0
      · simp [hp0] at hmatch
    have hval_eq : n0.value = val := by
      have hb_eq : b = true := by
        have : b = decide (n0.parent = parent) := (Result.ok_injective (by
          simpa [Kernel.nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq, core.cmp.impls.PartialEqU32.eq] using hb)).symm
        rw [this, hpar_eq]; simp
      subst hb_eq; simp only [↓reduceIte] at hmatch
      have := Result.ok_injective (by
        simpa [Kernel.nbe.V.Insts.CoreCmpPartialEqV.eq, core.cmp.impls.PartialEqU32.eq] using hmatch)
      exact this
    have he0_ne : e0.val ≠ 0 := hfound_nz e0 rfl
    obtain ⟨_, hbase_lt, _, hrest⟩ := hwf.storeInv.envNodesInv e0.val he0 he0_ne
    obtain ⟨hlen0, hsub0, hfs0⟩ := hrest k hk (by rw [hn0_eq, hpar_eq]; exact hc)
    obtain ⟨hsext, hsinv⟩ := hwf.storeInv.of_same_vecs (s' := { en.s with extended := ei })
      rfl rfl rfl hwf.storeInv.instsEpoch hwf.storeInv.propVal hwf.storeInv.sortsInv
      hwf.storeInv.varsInv hwf.storeInv.importedInv hwf.storeInv.constsInv
      hwf.storeInv.evalInv hwf.storeInv.inferInv hwf.storeInv.instsInv
      hwf.storeInv.equalInv hwf.storeInv.levelEqsInv hei_inv
    have hext : EngineExtends en { en with s := { en.s with extended := ei } } := {
      store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    have hc' : ConsChainEnv en.s.envs.val e0 (k + 1) :=
      .cons he0 hlen0 hsub0 hfs0 hbase_lt (by rw [hn0_eq, hpar_eq]; exact hc)
    refine ⟨hext, hwf.of_ext hext.toLoose hsinv, hc', ?_, fun i u hgu => ?_, fun i u hgu => ?_⟩
    · have h0 := EnvChainGet.zero he0 (by rw [hlen0]; omega) hfs0
      rwa [hn0_eq, hval_eq] at h0
    · exact .succ he0 (by rw [hlen0]; omega) hfs0 (by rw [hn0_eq, hpar_eq]; exact hgu)
    · cases hgu with | succ _ _ _ hpar => rwa [hn0_eq, hpar_eq] at hpar
  | Vacant slot =>
    simp only [lift, bind_ok] at h
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    obtain ⟨hpar_lt, hp1_eq⟩ := vec_index_eq_ok hp1
    simp only [U32.cast_Usize_val_eq] at hpar_lt hp1_eq
    obtain ⟨_, hpar_len, hpar_sub, hpar_fs⟩ := consChainEnv_fields hc
    have hp1_fs : p1.frame_start = Kernel.nbe.NONE := by rw [← hp1_eq]; exact hpar_fs
    have hp1_len : p1.len.val = k := by rw [← hp1_eq]; exact hpar_len
    have hp1_sub : p1.subst = Kernel.nbe.NONE := by rw [← hp1_eq]; exact hpar_sub
    obtain ⟨base_id, hbase_id, h⟩ := bind_eq_ok h
    obtain ⟨base_node, hbase_node, h⟩ := bind_eq_ok h
    obtain ⟨hb_lt, hbn_eq⟩ := vec_index_eq_ok hbase_node
    simp only [U32.cast_Usize_val_eq] at hb_lt hbn_eq
    have hbase_zero : base_node.len = 0#u32 ∧ base_node.frame_start = Kernel.nbe.NONE := by
      simp only [hp1_fs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbase_id
      split at hbase_id
      · rename_i hl0
        have hbi : base_id = parent := (Result.ok_injective hbase_id).symm; subst hbi
        exact ⟨by rw [← hbn_eq, hp1_eq]; exact hl0, by rw [← hbn_eq]; exact hpar_fs⟩
      · have hbi : base_id = p1.base := (Result.ok_injective hbase_id).symm; subst hbi
        obtain ⟨_, hb₀, hbl0, hbf0⟩ := hwf.storeInv.envBaseZero parent k hc
        have hbase_eq : p1.base = (en.s.envs.val[parent.val]'hpar_lt).base := by rw [← hp1_eq]
        simp only [hbase_eq] at hb_lt hbn_eq
        exact ⟨by rw [← hbn_eq]; exact hbl0, by rw [← hbn_eq]; exact hbf0⟩
    obtain ⟨run, hrun, h⟩ := bind_eq_ok h
    have hrun_val : run.val = k := by
      have h0 : (0#u32).val = 0 := rfl
      rw [u32_sub_val hrun, hbase_zero.1, h0, hp1_len]; omega
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have ⟨hi3_val, _⟩ := nbe_id_eq_ok hi3
    have hnot_ge : ¬ (63 ≤ run.val) := by omega
    simp only [show ¬ (run ≥ 63#u32) from hnot_ge, ↓reduceIte] at h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, _, h⟩ := bind_eq_ok h
    obtain ⟨envs', henvs', h⟩ := bind_eq_ok h
    obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hi4_val : i4.val = k + 1 := by
      have h1 : (1#u32).val = 1 := rfl
      rw [u32_add_val hi4, hp1_len, h1]
    have henv'_eq : i3.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using hi3_val
    have hi3_nz : i3.val ≠ 0 := by have := hwf.storeInv.rootEnv.1; omega
    have hei1_inv : EnvIndexInv ei1 := envIndex_insert_at_inv hei_inv hi3_nz hei1
    have hpush := vec_push_eq_ok henvs'
    obtain ⟨hsext, hsinv⟩ := hwf.storeInv.push_env hpush hc hi4_val hp1_sub rfl hval_lt
      ⟨hb_lt, by rw [hbn_eq]; exact hbase_zero.1, by rw [hbn_eq]; exact hbase_zero.2⟩ hei1_inv
    have hext : EngineExtends en { en with s := { en.s with envs := envs', extended := ei1 } } := {
      store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    have henv'_lt : i3.val < envs'.val.length := by rw [hpush, henv'_eq]; simp
    have hget_new : envs'.val[i3.val]'henv'_lt =
        ({ p1 with parent := parent, value := val, len := i4, frame_start := Kernel.nbe.NONE,
                   base := base_id, presence := i5 ||| 1#u64, pruned := Kernel.nbe.ROOT, pruned_before := Kernel.nbe.ROOT } : Kernel.nbe.EnvNode) := by
      simp [hpush, henv'_eq]
    have hc' : ConsChainEnv envs'.val i3 (k + 1) :=
      .cons henv'_lt (by rw [hget_new]; exact hi4_val) (by rw [hget_new]; exact hp1_sub)
        (by rw [hget_new]) (by rw [hget_new, hpush]; simp; omega) (by rw [hget_new]; exact hc.mono hsext)
    refine ⟨hext, hwf.of_ext hext.toLoose hsinv, hc', ?_, fun i u hgu => ?_, fun i u hgu => ?_⟩
    · have h0 := EnvChainGet.zero henv'_lt (by rw [hget_new]; dsimp only; omega) (by rw [hget_new])
      rwa [hget_new] at h0
    · exact .succ henv'_lt (by rw [hget_new]; dsimp only; omega) (by rw [hget_new]) (by rw [hget_new]; exact hgu.mono hsext)
    · cases hgu with
      | succ _ _ _ hpar =>
        rw [hget_new] at hpar; dsimp only at hpar
        exact (envChainGet_restrict hwf.storeInv hsext (consChainEnv_in_bounds hc) hpar).1

theorem engine_heartbeat_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {r : core.result.Result Unit Kernel.nbe.Failure}
    (h : Kernel.nbe.Engine.heartbeat en = Result.ok (r, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧ en'.s = en.s := by
  unfold Kernel.nbe.Engine.heartbeat at h
  obtain ⟨⟨_, b⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have heq := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hext : EngineExtends en { en with budget := b } := {
    store := .refl en.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
    localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
  exact ⟨hext, hwf.of_ext hext.toLoose hwf.storeInv, rfl⟩

theorem engine_charge_probe_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {r : core.result.Result Unit Kernel.nbe.Failure}
    (h : Kernel.nbe.Engine.charge_probe en = Result.ok (r, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧ en'.s = en.s := by
  unfold Kernel.nbe.Engine.charge_probe at h
  obtain ⟨⟨r0, en1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hs1⟩ := engine_heartbeat_spec hwf hb
  cases r0 with
  | Err e =>
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext1, hwf1, hs1⟩
  | Ok u =>
    have h' : (match en1.probe with
      | none => Result.ok (core.result.Result.Ok (), en1)
      | some left =>
        if left = 0#u32 then do
          let d ← core.convert.IntoFrom.into Kernel.error.Diagnostic.Insts.CoreConvertFromShared0Str (toStr "argument probe exhausted")
          let f ← core.convert.IntoFrom.into Kernel.nbe.Failure.Insts.CoreConvertFromErrorDiagnostic (Kernel.error_ast.Error.Unsupported d)
          Result.ok (core.result.Result.Err f, { en1 with aborted := true })
        else do
          let i ← left - 1#u32
          Result.ok (core.result.Result.Ok (), { en1 with probe := some i })) = Result.ok (r, en') := h
    clear h; revert h'; intro h
    cases hp : en1.probe with
    | none =>
      rw [hp] at h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hext1, hwf1, hs1⟩
    | some left =>
      rw [hp] at h
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hext2 : EngineExtends en1 { en1 with probe := some left, aborted := true } := {
          store := .refl en1.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        exact ⟨hext1.trans hext2, hwf1.of_ext hext2.toLoose hwf1.storeInv, hs1⟩
      · obtain ⟨i, _, h⟩ := bind_eq_ok h
        have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hext2 : EngineExtends en1 { en1 with probe := some i } := {
          store := .refl en1.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        exact ⟨hext1.trans hext2, hwf1.of_ext hext2.toLoose hwf1.storeInv, hs1⟩

theorem engine_guarded_spec {W : EvalWorld} {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 Kernel.nbe.Engine ((core.result.Result T Kernel.nbe.Failure) × Kernel.nbe.Engine)}
    {en en' : Kernel.nbe.Engine} {f : T2} {res : core.result.Result T Kernel.nbe.Failure}
    (hwf : EngineWF W en)
    (hf : ∀ en0 res0 en1, EngineWF W en0 → en0.s = en.s → EngineExtends en en0 →
      inst.call_once f en0 = Result.ok (res0, en1) →
      EngineExtends en0 en1 ∧ EngineWF W en1)
    (h : Kernel.nbe.Engine.guarded inst en f = Result.ok (res, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    (∀ v, res = .Ok v → ∃ en0 en1,
      EngineExtends en en0 ∧ EngineWF W en0 ∧ en0.s = en.s ∧
      inst.call_once f en0 = Result.ok (.Ok v, en1) ∧
      en'.s = en1.s ∧ en'.d = en1.d ∧ EngineExtends en1 en') := by
  unfold Kernel.nbe.Engine.guarded at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hext : EngineExtends en { en with depth := i1 } := {
      store := .refl en.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    exact ⟨hext, hwf.of_ext hext.toLoose hwf.storeInv, fun _ hc => by cases hc⟩
  · obtain ⟨⟨r, en1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hext0 : EngineExtends en { en with depth := i } := {
      store := .refl en.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    have hwf0 := hwf.of_ext hext0.toLoose hwf.storeInv
    obtain ⟨hext1, hwf1⟩ := hf _ r en1 hwf0 rfl hext0 hcall
    have hext2 : EngineExtends en1 { en1 with depth := i1 } := {
      store := .refl en1.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
      localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
    refine ⟨(hext0.trans hext1).trans hext2, hwf1.of_ext hext2.toLoose hwf1.storeInv, fun v hv => ?_⟩
    subst hv
    exact ⟨{ en with depth := i }, en1, hext0, hwf0, rfl, hcall, rfl, rfl, hext2⟩

theorem engine_under_spec {W : EvalWorld} {T T2 : Type}
    {inst : core.ops.function.FnOnce T2 (Kernel.nbe.Engine × Kernel.nbe.V) ((core.result.Result T Kernel.nbe.Failure) × Kernel.nbe.Engine)}
    {en en' : Kernel.nbe.Engine} {dom : Kernel.nbe.V} {f : T2} {res : core.result.Result T Kernel.nbe.Failure}
    (hwf : EngineWF W en) (hdom : dom.val < en.s.vals.val.length)
    (hf : ∀ en1 x res0 en2, EngineWF W en1 → EngineExtendsLoose en en1 →
      en1.d.val = en.d.val + 1 →
      (∃ hx : x.val < en1.s.vals.val.length, (en1.s.vals.val[x.val]'hx).val = .Neutral (.Var en.d dom) 0#u32) →
      inst.call_once f (en1, x) = Result.ok (res0, en2) →
      EngineExtends en1 en2 ∧ EngineWF W en2)
    (h : Kernel.nbe.Engine.under inst en dom f = Result.ok (res, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    (∀ v, res = .Ok v → ∃ en1 x en2,
      EngineExtendsLoose en en1 ∧ EngineWF W en1 ∧ en1.d.val = en.d.val + 1 ∧
      (∃ hx : x.val < en1.s.vals.val.length, (en1.s.vals.val[x.val]'hx).val = .Neutral (.Var en.d dom) 0#u32) ∧
      inst.call_once f (en1, x) = Result.ok (.Ok v, en2) ∧
      EngineExtendsLoose en2 en' ∧ en'.s = en2.s) := by
  unfold Kernel.nbe.Engine.under at h
  obtain ⟨⟨x, en1⟩, hfresh, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, en2⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨hext1, hwf1, hx, hx_val⟩ := engine_fresh_spec hwf hdom hfresh
  have hi_val : i.val = en.d.val + 1 := by
    have h1 : (1#u32).val = 1 := rfl
    rw [u32_add_val hi, hext1.dEq, h1]
  have hext1' : EngineExtendsLoose en { en1 with d := i } := {
    store := hext1.store, tEq := hext1.tEq, nodesEq := hext1.nodesEq, metaEq := hext1.metaEq,
    envEq := hext1.envEq, localsEq := hext1.localsEq, paramsEq := hext1.paramsEq,
    scopeEq := hext1.scopeEq, unsafeEq := hext1.unsafeEq, firstTrialEq := hext1.firstTrialEq }
  have hwf1' := hwf1.of_ext (en' := { en1 with d := i })
    { store := .refl en1.s, tEq := rfl, nodesEq := rfl, metaEq := rfl,
      envEq := rfl, localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl } hwf1.storeInv
  obtain ⟨hext2, hwf2⟩ := hf { en1 with d := i } x r en2 hwf1' hext1' hi_val ⟨hx, hx_val⟩ hcall
  have hi1_eq : i1 = en.d := by
    apply UScalar.eq_of_val_eq
    have h1 : (1#u32).val = 1 := rfl
    rw [u32_sub_val hi1, hext2.dEq, hi_val, h1]; omega
  have hext_fin : EngineExtends en { en2 with d := i1 } := {
    store := hext1.store.trans hext2.store,
    tEq := hext2.tEq.trans hext1.tEq, nodesEq := hext2.nodesEq.trans hext1.nodesEq,
    metaEq := hext2.metaEq.trans hext1.metaEq, envEq := hext2.envEq.trans hext1.envEq,
    localsEq := hext2.localsEq.trans hext1.localsEq, paramsEq := hext2.paramsEq.trans hext1.paramsEq,
    scopeEq := hext2.scopeEq.trans hext1.scopeEq, unsafeEq := hext2.unsafeEq.trans hext1.unsafeEq,
    firstTrialEq := hext2.firstTrialEq.trans hext1.firstTrialEq, dEq := hi1_eq }
  have hwf_fin := hwf2.of_ext (en' := { en2 with d := i1 })
    { store := .refl en2.s, tEq := rfl, nodesEq := rfl, metaEq := rfl,
      envEq := rfl, localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl } hwf2.storeInv
  cases r with
  | Ok v =>
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨hext_fin, hwf_fin, fun v' hv' => ?_⟩
    cases hv'
    exact ⟨{ en1 with d := i }, x, en2, hext1', hwf1', hi_val, ⟨hx, hx_val⟩, hcall,
      { store := .refl en2.s, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
        localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl }, rfl⟩
  | Err failure =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hext_fin, hwf_fin, fun _ hc => by cases hc⟩

theorem engine_binds_unused_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    (hwf : EngineWF W en) {p : Kernel.nbe.V} {b : Bool}
    (h : Kernel.nbe.Engine.binds_unused en p = Result.ok (b, en')) :
    en' = en ∧
    (b = true → ∃ (hp : p.val < en.s.vals.val.length),
      match (en.s.vals.val[p.val]'hp).val with
      | .Pi _ _ body | .LamType _ _ body => ¬ LooseIn W.nodes body 0
      | _ => False) := by
  unfold Kernel.nbe.Engine.binds_unused at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨hp, hp_val⟩ := view_val_spec hv1
  cases hval : v1 with
  | Pi d env body =>
    rw [hval] at h hp_val
    obtain ⟨mask, hmask, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨rfl, fun ht => ⟨hp, ?_⟩⟩
    rw [hp_val]
    unfold Kernel.nbe.View.mask at hmask
    obtain ⟨m, hm, hmk⟩ := bind_eq_ok hmask
    exact (hwf.metaWF body m (view_meta_spec hm)).2.2 mask hmk (of_decide_eq_true ht)
  | LamType d env body =>
    rw [hval] at h hp_val
    obtain ⟨mask, hmask, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨rfl, fun ht => ⟨hp, ?_⟩⟩
    rw [hp_val]
    unfold Kernel.nbe.View.mask at hmask
    obtain ⟨m, hm, hmk⟩ := bind_eq_ok hmask
    exact (hwf.metaWF body m (view_meta_spec hm)).2.2 mask hmk (of_decide_eq_true ht)
  | _ =>
    rw [hval] at h
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨rfl, fun ht => by cases ht⟩

private theorem pair_u32_eq_spec :
    ∀ x y : U32 × U32,
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqU32 x y =
        Result.ok (decide (x = y)) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]

theorem engine_level_eq_spec {W : EvalWorld} (hLeq : LevelEqSound W)
    {en en' : Kernel.nbe.Engine} (hwf : EngineWF W en) {a b : U32} {r : Bool}
    (ha_lt : a.val < en.s.u.levels.tail.val.length)
    (hb_lt : b.val < en.s.u.levels.tail.val.length)
    (h : Kernel.nbe.Engine.level_eq en a b = Result.ok (r, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧ en'.s.vals = en.s.vals ∧ en'.s.envs = en.s.envs ∧ en'.s.u = en.s.u ∧
    (r = true → ∀ u v, UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup a u →
      UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup b v → u = v) := by
  unfold Kernel.nbe.Engine.level_eq at h
  split at h
  · rename_i hab; subst hab
    have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨.refl en, hwf, rfl, rfl, rfl, fun _ u v hu hv => UnivDenotes.functional hu hv⟩
  · simp only [lift, bind_ok] at h
    set lo := core.cmp.impls.OrdU32.min a b
    set hi := core.cmp.impls.OrdU32.max a b
    have hsrch : ∀ (entries : List ((U32 × U32) × Bool)),
        KernelModel.FiniteMap.search (Kernel.core.borrow.Borrow.Blanket (U32 × U32))
          (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) (lo, hi) entries =
          Result.ok (entries.find? (fun p => decide (p.1 = (lo, hi)))) := by
      intro entries; induction entries with
      | nil => rfl
      | cons hd tl ih =>
        simp only [KernelModel.FiniteMap.search, Kernel.core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, bind_ok]
        rw [pair_u32_eq_spec, bind_ok]
        by_cases he : hd.1 = (lo, hi)
        · simp [List.find?, he]
        · simp [List.find?, he, ih]
    have hget : std.collections.hash.map.HashMap.get
        (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
        (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
        Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (Kernel.core.borrow.Borrow.Blanket (U32 × U32))
        (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
        (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
        en.s.level_eqs (lo, hi) =
        Result.ok ((en.s.level_eqs.contents.entries.find? (fun p => decide (p.1 = (lo, hi)))).map Prod.snd) := by
      simp [std.collections.hash.map.HashMap.get, hsrch]
    rw [hget, bind_ok] at h
    have hlohi : (lo = a ∧ hi = b) ∨ (lo = b ∧ hi = a) := by
      change (core.cmp.impls.OrdU32.min a b = a ∧ core.cmp.impls.OrdU32.max a b = b) ∨
        (core.cmp.impls.OrdU32.min a b = b ∧ core.cmp.impls.OrdU32.max a b = a)
      unfold core.cmp.impls.OrdU32.min core.cmp.impls.OrdU32.max
      by_cases hlt : b < a
      · right; simp [hlt]
      · left; simp [hlt]
    cases hfind : en.s.level_eqs.contents.entries.find? (fun p => decide (p.1 = (lo, hi))) with
    | some p =>
      rw [hfind] at h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hmem := List.mem_of_find?_eq_some hfind
      have hp1 : p.1 = (lo, hi) := of_decide_eq_true (List.find?_some (p := fun q : (U32 × U32) × Bool => decide (q.1 = (lo, hi))) hfind)
      refine ⟨.refl en, hwf, rfl, rfl, rfl, fun ht u v hu hv => ?_⟩
      have hinv_p := hwf.storeInv.levelEqsInv p hmem ht (.refl en.s)
      rw [hp1] at hinv_p
      rcases hlohi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinv_p u v (h1 ▸ hu) (h2 ▸ hv)
      · exact (hinv_p v u (h1 ▸ hv) (h2 ▸ hu)).symm
    | none =>
      rw [hfind] at h
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
      have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hleq_mem : ∀ p ∈ hm.contents.entries, p ∈ en.s.level_eqs.contents.entries ∨ p = ((lo, hi), r0) := by
        unfold std.collections.hash.map.HashMap.insert at hins
        obtain ⟨found, hfound, hins⟩ := bind_eq_ok hins
        have hfound_none : found = none := by
          have hsrch2 : KernelModel.FiniteMap.search ⟨fun x => Result.ok x⟩
              (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) (lo, hi) en.s.level_eqs.contents.entries =
              Result.ok none := by
            have := hsrch en.s.level_eqs.contents.entries
            rw [hfind] at this; exact this
          exact Result.ok_injective (hfound.symm.trans hsrch2)
        subst hfound_none
        dsimp only at hins
        obtain ⟨m', hm', hins⟩ := bind_eq_ok hins
        have hm_eq : m' = hm := (Prod.mk.inj (Result.ok_injective hins)).2
        subst hm_eq
        have hc_eq : m'.contents = en.s.level_eqs.contents.put (lo, hi) r0 := by
          unfold KernelModel.withContents at hm'
          by_cases hsz : (en.s.level_eqs.contents.put (lo, hi) r0).entries.length ≤ Usize.max
          · rw [dite_eq_left_of_eq_true (eq_true hsz)] at hm'
            have := Result.ok_injective hm'; rw [← this]
          · rw [dite_eq_right_of_eq_false (eq_false hsz)] at hm'
            simp at hm'
        rw [hc_eq]
        intro p hp
        simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.mem_cons, List.mem_filter] at hp
        rcases hp with rfl | ⟨hmem, _⟩
        · exact Or.inr rfl
        · exact Or.inl hmem
      have hleq' : ∀ p ∈ hm.contents.entries, p.2 = true → ∀ {s'' : Kernel.nbe.Store},
          StoreExtends en.s s'' →
          ∀ u v, UnivDenotes (arenaCell s''.u.levels) W.ps W.hnodup p.1.1 u →
            UnivDenotes (arenaCell s''.u.levels) W.ps W.hnodup p.1.2 v → u = v := by
        intro p hp ht s'' hext_s u v hu hv
        rcases hleq_mem p hp with hold | rfl
        · exact hwf.storeInv.levelEqsInv p hold ht hext_s u v hu hv
        · dsimp only at ht hu hv; subst ht
          rcases hlohi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1] at hu; rw [h2] at hv
            exact hLeq en.s.u.levels a b u v hr0
              (univDenotes_restrict hext_s.uLevelsExt hwf.storeInv.uLevelsInMem hwf.storeInv.uLevelsAcyclic ha_lt hu)
              (univDenotes_restrict hext_s.uLevelsExt hwf.storeInv.uLevelsInMem hwf.storeInv.uLevelsAcyclic hb_lt hv)
          · rw [h1] at hu; rw [h2] at hv
            exact (hLeq en.s.u.levels a b v u hr0
              (univDenotes_restrict hext_s.uLevelsExt hwf.storeInv.uLevelsInMem hwf.storeInv.uLevelsAcyclic ha_lt hv)
              (univDenotes_restrict hext_s.uLevelsExt hwf.storeInv.uLevelsInMem hwf.storeInv.uLevelsAcyclic hb_lt hu)).symm
      obtain ⟨hsext, hsinv⟩ := hwf.storeInv.of_same_vecs (s' := { en.s with level_eqs := hm })
        rfl rfl rfl hwf.storeInv.instsEpoch hwf.storeInv.propVal hwf.storeInv.sortsInv
        hwf.storeInv.varsInv hwf.storeInv.importedInv hwf.storeInv.constsInv
        hwf.storeInv.evalInv hwf.storeInv.inferInv hwf.storeInv.instsInv
        hwf.storeInv.equalInv hleq' hwf.storeInv.extendedInv
      have hext : EngineExtends en { en with s := { en.s with level_eqs := hm } } := {
        store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
        localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
      exact ⟨hext, hwf.of_ext hext.toLoose hsinv, rfl, rfl, rfl, fun ht u v hu hv =>
        hLeq en.s.u.levels a b u v (by subst ht; exact hr0) hu hv⟩

theorem engine_import_level_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    {l r : U32} {u : Level W.ps.length}
    (hwf : EngineWF W en)
    (hl : UnivDenotes W.srcLevels W.ps W.hnodup l u)
    (h : Kernel.nbe.Engine.import_level en l = Result.ok (r, en')) :
    EngineExtends en en' ∧ EngineWF W en' ∧
    r.val < en'.s.u.levels.tail.val.length ∧
    UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup r u := by
  have hmain : ∀ en l r en',
      Kernel.nbe.Engine.import_level en l = Result.ok (r, en') →
      EngineWF W en →
      ∀ u, UnivDenotes W.srcLevels W.ps W.hnodup l u →
        EngineExtends en en' ∧ EngineWF W en' ∧
        r.val < en'.s.u.levels.tail.val.length ∧
        UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup r u := by
    refine @Kernel.nbe.Engine.import_level.fixpoint_induct
      (fun fn => ∀ en l r en', fn en l = Result.ok (r, en') → EngineWF W en →
        ∀ u, UnivDenotes W.srcLevels W.ps W.hnodup l u →
          EngineExtends en en' ∧ EngineWF W en' ∧
          r.val < en'.s.u.levels.tail.val.length ∧
          UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup r u) ?_ ?_
    · exact admissible_pi_prop fun en => admissible_pi_prop fun l =>
        admissible_pi_prop fun r => admissible_pi_prop fun en' =>
        admissible_apply_arg en (admissible_apply_arg l
          (admissible_eq_ok (r, en') _))
    · intro fn ih en l r en' hcall hwf u hl
      dsimp only at hcall
      simp only [lift, bind_ok] at hcall
      obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
      have hkw := table_words_fromU64 l
      cases o with
      | some r0 =>
        have heq := Result.ok_injective hcall; obtain ⟨hr_eq, hen_eq⟩ := Prod.mk.inj heq
        subst hr_eq; subst hen_eq
        have hden := table_get_spec hwf.storeInv.importedInv ho _ hkw l rfl u hl
        have hlt : r0.val < en.s.u.levels.tail.val.length := by
          obtain ⟨_, hr, _⟩ := hden
          cases hr with
          | zero hc | param hc _ | succ hc _ | max hc _ _ | imax hc _ _ =>
            rw [uLevels_inMem_arenaCell hwf.storeInv.uLevelsInMem] at hc
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc; cases hc
        exact ⟨.refl en, hwf, hlt, hden⟩
      | none =>
        obtain ⟨u0, hu0, hcall⟩ := bind_eq_ok hcall
        have hsrc : W.srcLevels l.val = some u0 := by
          have hc := arena_get_cell hu0
          rw [U32.cast_Usize_val_eq, hwf.srcLevelsMatch] at hc; exact hc
        obtain ⟨⟨en1, node⟩, hnode, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨r1, u1⟩, hlev, hcall⟩ := bind_eq_ok hcall
        obtain ⟨blen, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ru, hru, rfl⟩ := hl
        have hstep : EngineExtends en en1 ∧ EngineWF W en1 ∧
            ∃ rl, (match node with
              | .Zero => rl = .zero
              | .Param p => ∃ i : Fin W.ps.length, W.ps[i.val] = p ∧ rl = .param i
              | .Succ a => ∃ ra, RawUnivDenotes (arenaCell en1.s.u.levels) W.ps W.hnodup a ra ∧ rl = .succ ra
              | .Max a b => ∃ ra rb, RawUnivDenotes (arenaCell en1.s.u.levels) W.ps W.hnodup a ra ∧
                  RawUnivDenotes (arenaCell en1.s.u.levels) W.ps W.hnodup b rb ∧ rl = .max ra rb
              | .IMax a b => ∃ ra rb, RawUnivDenotes (arenaCell en1.s.u.levels) W.ps W.hnodup a ra ∧
                  RawUnivDenotes (arenaCell en1.s.u.levels) W.ps W.hnodup b rb ∧ rl = .imax ra rb) ∧
            (⟦rl⟧ : Level W.ps.length) = ⟦ru⟧ := by
          cases hru with
          | zero hc =>
            rw [hsrc] at hc; cases hc
            have := Result.ok_injective hnode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            exact ⟨.refl en, hwf, .zero, rfl, rfl⟩
          | param hc hi =>
            rw [hsrc] at hc; cases hc
            have := Result.ok_injective hnode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            exact ⟨.refl en, hwf, .param _, ⟨_, hi, rfl⟩, rfl⟩
          | @succ _ a ra hc hra =>
            rw [hsrc] at hc; cases hc
            obtain ⟨⟨i1, en2⟩, h1, hnode⟩ := bind_eq_ok hnode
            have := Result.ok_injective hnode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            obtain ⟨he1, hwf1, _, ⟨ra', hra', hq⟩⟩ := ih en a i1 en2 h1 hwf ⟦ra⟧ ⟨ra, hra, rfl⟩
            refine ⟨he1, hwf1, .succ ra', ⟨ra', hra', rfl⟩, ?_⟩
            exact congrArg Level.succ hq.symm
          | @max _ a b ra rb hc hra hrb =>
            rw [hsrc] at hc; cases hc
            obtain ⟨⟨i1, en2⟩, h1, hnode⟩ := bind_eq_ok hnode
            obtain ⟨⟨i2, en3⟩, h2, hnode⟩ := bind_eq_ok hnode
            have := Result.ok_injective hnode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            obtain ⟨he1, hwf1, _, ⟨ra', hra', hqa⟩⟩ := ih en a i1 en2 h1 hwf ⟦ra⟧ ⟨ra, hra, rfl⟩
            obtain ⟨he2, hwf2, _, ⟨rb', hrb', hqb⟩⟩ := ih en2 b i2 en3 h2 hwf1 ⟦rb⟧ ⟨rb, hrb, rfl⟩
            refine ⟨he1.trans he2, hwf2, .max ra' rb', ⟨ra', rb', hra'.mono_ext he2.store.uLevelsExt, hrb', rfl⟩, ?_⟩
            exact congrArg₂ Level.max hqa.symm hqb.symm
          | @imax _ a b ra rb hc hra hrb =>
            rw [hsrc] at hc; cases hc
            obtain ⟨⟨i1, en2⟩, h1, hnode⟩ := bind_eq_ok hnode
            obtain ⟨⟨i2, en3⟩, h2, hnode⟩ := bind_eq_ok hnode
            have := Result.ok_injective hnode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
            obtain ⟨he1, hwf1, _, ⟨ra', hra', hqa⟩⟩ := ih en a i1 en2 h1 hwf ⟦ra⟧ ⟨ra, hra, rfl⟩
            obtain ⟨he2, hwf2, _, ⟨rb', hrb', hqb⟩⟩ := ih en2 b i2 en3 h2 hwf1 ⟦rb⟧ ⟨rb, hrb, rfl⟩
            refine ⟨he1.trans he2, hwf2, .imax ra' rb', ⟨ra', rb', hra'.mono_ext he2.store.uLevelsExt, hrb', rfl⟩, ?_⟩
            exact congrArg₂ Level.imax hqa.symm hqb.symm
        obtain ⟨he1, hwf1, rl, hrl_m, hq⟩ := hstep
        unfold Kernel.term.Universes.level at hlev
        obtain ⟨⟨o2, a2, i2⟩, hi2, hlev⟩ := bind_eq_ok hlev
        obtain ⟨r2, hr2, hlev⟩ := bind_eq_ok hlev
        have hlev_eq := Result.ok_injective hlev; obtain ⟨hr_eq2, hu_eq2⟩ := Prod.mk.inj hlev_eq
        subst hr_eq2; subst hu_eq2
        cases o2 with
        | none => simp [core.option.Option.expect] at hr2
        | some idx =>
          have hr2_eq : idx = r2 := Result.ok_injective (by simpa [core.option.Option.expect] using hr2)
          subst hr2_eq
          obtain ⟨hmem', hacyc', haext, hlt', hcell'⟩ :=
            verified_level_store_intern_spec hwf1.storeInv.uLevelsInMem hwf1.storeInv.uLevelsAcyclic hi2
          obtain ⟨hsext2, hsinv2⟩ := hwf1.storeInv.upd_u (u' := { levels := a2, map := i2 }) hmem' hacyc' haext
          have hden' : UnivDenotes (arenaCell a2) W.ps W.hnodup idx ⟦ru⟧ := by
            refine ⟨rl, ?_, hq.symm⟩
            cases node with
            | Zero => subst hrl_m; exact .zero hcell'
            | Param p => obtain ⟨i, hi, rfl⟩ := hrl_m; exact .param hcell' hi
            | Succ a => obtain ⟨ra, hra, rfl⟩ := hrl_m; exact .succ hcell' (hra.mono_ext haext)
            | Max a b => obtain ⟨ra, rb, hra, hrb, rfl⟩ := hrl_m; exact .max hcell' (hra.mono_ext haext) (hrb.mono_ext haext)
            | IMax a b => obtain ⟨ra, rb, hra, hrb, rfl⟩ := hrl_m; exact .imax hcell' (hra.mono_ext haext) (hrb.mono_ext haext)
          have hext2 : EngineExtends en1 { en1 with s := { en1.s with u := ⟨a2, i2⟩ } } := {
            store := hsext2, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          have hwf2 := hwf1.of_ext hext2.toLoose hsinv2
          split at hcall
          · obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
            have heq := Result.ok_injective hcall; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have himp' := table_insert_spec hwf2.storeInv.importedInv (fun kw hkw' l' heq_kw u' hu' => by
              have hkw_eq : kw = Std.Array.make 2#usize [0#u32, l] := Result.ok_injective (hkw'.symm.trans hkw)
              have hll : l' = l := by
                have := congrArg (fun a : Std.Array U32 2#usize => a.val) (heq_kw.symm.trans hkw_eq)
                exact (List.cons.inj (List.cons.inj this).2).1
              subst hll
              have hu_eq : u' = ⟦ru⟧ := UnivDenotes.functional hu' ⟨ru, hru, rfl⟩
              subst hu_eq; exact hden') ht'
            obtain ⟨hsext3, hsinv3⟩ := hwf2.storeInv.of_same_vecs (s' := { en1.s with u := ⟨a2, i2⟩, imported := t' })
              rfl rfl rfl hwf2.storeInv.instsEpoch hwf2.storeInv.propVal hwf2.storeInv.sortsInv
              hwf2.storeInv.varsInv himp' hwf2.storeInv.constsInv
              hwf2.storeInv.evalInv hwf2.storeInv.inferInv hwf2.storeInv.instsInv
              hwf2.storeInv.equalInv hwf2.storeInv.levelEqsInv hwf2.storeInv.extendedInv
            have hext3 : EngineExtends { en1 with s := { en1.s with u := ⟨a2, i2⟩ } }
                { en1 with s := { en1.s with u := ⟨a2, i2⟩, imported := t' } } := {
              store := hsext3, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
              localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
            exact ⟨(he1.trans hext2).trans hext3, hwf2.of_ext hext3.toLoose hsinv3, hlt', hden'⟩
          · have heq := Result.ok_injective hcall; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨he1.trans hext2, hwf2, hlt', hden'⟩
  exact hmain en l r en' h hwf u hl

theorem engine_subst_level_spec {en : Kernel.nbe.Engine} {env : Kernel.nbe.EnvId} {k : Nat}
    {l : U32} (hc : ConsChainEnv en.s.envs.val env k) :
    Kernel.nbe.Engine.subst_level en env l = Result.ok (l, en) := by
  obtain ⟨he, _, hsub, _⟩ := consChainEnv_fields hc
  unfold Kernel.nbe.Engine.subst_level
  simp only [lift, bind_ok]
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Kernel.nbe.EnvNode)
      en.s.envs (UScalar.cast .Usize env) = Result.ok (en.s.envs.val[env.val]'he) := by
    simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize]
    have hge : en.s.envs.slice[UScalar.cast .Usize env]? = some (en.s.envs.val[env.val]'he) := by
      change en.s.envs.val[(UScalar.cast .Usize env).val]? = some (en.s.envs.val[env.val]'he)
      rw [U32.cast_Usize_val_eq, List.getElem?_eq_getElem he]
    rw [hge]
  rw [hidx, bind_ok, hsub]; simp

theorem engine_fast_key_env_closed_spec {en en' : Kernel.nbe.Engine}
    {env : Kernel.nbe.EnvId} {k : Nat} {e : U32} {res : core.result.Result Kernel.nbe.EnvId Kernel.nbe.Failure}
    (hc : ConsChainEnv en.s.envs.val env k)
    (hclosed : ∀ m, engineMetas en e.val = some m → m.key_support = .Closed)
    (h : Kernel.nbe.Engine.fast_key_env en env e = Result.ok (res, en')) :
    en' = en ∧ res = .Ok Kernel.nbe.ROOT ∧ ∃ m, engineMetas en e.val = some m := by
  unfold Kernel.nbe.Engine.fast_key_env at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmeta := view_meta_spec hm
  have hks := hclosed m hmeta
  obtain ⟨⟨sup, mask⟩, hsup, h⟩ := bind_eq_ok h
  have hsup_eq : sup = .Closed := by
    have : Kernel.scope_backend.Meta.impl.key_support m = Result.ok (m.key_support, m.support_or_bound) := rfl
    rw [this] at hsup
    exact ((Prod.mk.inj (Result.ok_injective hsup)).1.symm).trans hks
  subst hsup_eq
  rw [view_root_of_spec hc, bind_ok] at h
  have heq := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨rfl, rfl, m, hmeta⟩

private theorem same_closed_pi_strongConv {W : EvalWorld} {s : Kernel.nbe.Store}
    {x y : Kernel.nbe.V} {a b : U32} {e1 f1 : Kernel.nbe.EnvId}
    (hx : x.val < s.vals.val.length) (hy : y.val < s.vals.val.length)
    (hxv : (s.vals.val[x.val]'hx).val = .Pi a e1 b)
    (hyv : (s.vals.val[y.val]'hy).val = .Pi a f1 b)
    (hcd : ∀ i, ¬ LooseIn W.nodes a i) (hcb : ∀ i, ¬ LooseIn W.nodes b (i + 1)) :
    StrongConvPost W s x y := by
  intro s' hext n Γ e₁ e₂ T₁ T₂ hΓ hr1 hr2 hty1 hty2
  have hxv' : (s'.vals.val[x.val]'(Nat.lt_of_lt_of_le hx hext.valsLen)).val = .Pi a e1 b :=
    (hext.valsSame x.val hx).trans hxv
  have hyv' : (s'.vals.val[y.val]'(Nat.lt_of_lt_of_le hy hext.valsLen)).val = .Pi a f1 b :=
    (hext.valsSame y.val hy).trans hyv
  cases hr1 with
  | @pi k₁ _ _ _ _ _ d₁ b₁ σ₁ _ hval1 _ hd1 hb1 _ _ =>
    rw [hxv'] at hval1; cases hval1
    cases hr2 with
    | @pi k₂ _ _ _ _ _ d₂ b₂ σ₂ _ hval2 _ hd2 hb2 _ _ =>
      rw [hyv'] at hval2; cases hval2
      have hdeq : d₁.subst σ₁ = d₂.subst σ₂ :=
        CutExprDenotes.subst_eq_of_loose_agree_het hd1 hd2 (fun _ _ _ hli => (hcd _ hli).elim)
      have hbeq : b₁.subst σ₁.lift = b₂.subst σ₂.lift :=
        CutExprDenotes.subst_eq_of_loose_agree_het hb1 hb2 (fun i₁ i₂ heq hli => by
          by_cases h0 : k₁ + 1 - 1 - i₁.val = 0
          · have hi₁ : i₁ = Fin.last k₁ := by ext; simp; omega
            have hi₂ : i₂ = Fin.last k₂ := by ext; simp; omega
            subst hi₁; subst hi₂; simp [Subst.lift]
          · have hpos : k₁ + 1 - 1 - i₁.val = (k₁ - 1 - i₁.val) + 1 := by omega
            exact (hcb (k₁ - 1 - i₁.val) (hpos ▸ hli)).elim)
      have heq : (Expr.forallE d₁ b₁).subst σ₁ = (Expr.forallE d₂ b₂).subst σ₂ := by
        simp [Expr.subst, hdeq, hbeq]
      rw [← heq]; exact hty1
    | sort _ hval2 _ | var _ _ hval2 _ | lam _ hval2 _ _ _ _ _ | lamType _ hval2 _ _ _ _ _ _ =>
      rw [hyv'] at hval2; cases hval2
  | sort _ hval1 _ | var _ _ hval1 _ | lam _ hval1 _ _ _ _ _ | lamType _ hval1 _ _ _ _ _ _ =>
    rw [hxv'] at hval1; cases hval1

theorem engine_same_closure_spec {W : EvalWorld} {en en' : Kernel.nbe.Engine}
    {x y : Kernel.nbe.V} {res : core.result.Result Bool Kernel.nbe.Failure}
    (h : Kernel.nbe.Engine.same_closure en x y = Result.ok (res, en')) :
    en' = en ∧
    (res = .Ok true →
      CutPiValue W (engineMetas en) en.s x → CutPiValue W (engineMetas en) en.s y →
      StrongConvPost W en.s x y) := by
  unfold Kernel.nbe.Engine.same_closure at h
  rw [engine_view_spec, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨hx, hx_val⟩ := view_val_spec hv1
  obtain ⟨hy, hy_val⟩ := view_val_spec hv2
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    have heq : p = (res, en') := Result.ok_injective h
    have hfalse : p.1 = .Ok false ∧ p.2 = en := by
      cases v1 <;> cases v2 <;> simp at hs
      all_goals (subst hs; exact ⟨rfl, rfl⟩)
    rw [heq] at hfalse
    exact ⟨hfalse.2, fun ht => by dsimp only at hfalse; rw [hfalse.1] at ht; cases ht⟩
  | inl t =>
    obtain ⟨a, e1, b, c, f1, d⟩ := t
    have hshape : (v1 = .Lam a e1 b ∧ v2 = .Lam c f1 d) ∨ (v1 = .Pi a e1 b ∧ v2 = .Pi c f1 d) := by
      cases v1 <;> cases v2 <;> simp at hs
      all_goals (rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)
    change (if (a != c) = true then Result.ok (core.result.Result.Ok false, en) else _) = Result.ok (res, en') at h
    split at h
    · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, fun ht => by cases ht⟩
    · rename_i hac; have hac_eq : a = c := UScalar.eq_of_val_eq (by simpa using hac)
      subst hac_eq
      split at h
      · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, fun ht => by cases ht⟩
      · rename_i hbd; have hbd_eq : b = d := UScalar.eq_of_val_eq (by simpa using hbd)
        subst hbd_eq
        have hclose : CutPiValue W (engineMetas en) en.s x → CutPiValue W (engineMetas en) en.s y →
            StrongConvPost W en.s x y := by
          intro hpx hpy
          rcases hshape with ⟨h1, _⟩ | ⟨h1, h2⟩
          · obtain ⟨_, hm⟩ := hpx; rw [hx_val, h1] at hm; exact hm.elim
          · obtain ⟨_, hm⟩ := hpx
            rw [hx_val, h1] at hm
            obtain ⟨_, _, _, _, _, _, hcd, hcb⟩ := hm
            exact same_closed_pi_strongConv hx hy (hx_val.trans h1) (hy_val.trans h2) hcd hcb
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        split at h
        · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
          exact ⟨rfl, fun _ => hclose⟩
        · simp only [lift, bind_ok] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, fun ht => by cases ht⟩
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            split at h
            · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, fun ht => by cases ht⟩
            · split at h
              · have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact ⟨rfl, fun ht => by cases ht⟩
              · obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                have := Result.ok_injective h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
                exact ⟨rfl, fun _ => hclose⟩

theorem engine_whnf_walk_loop1_spec {W : EvalWorld}
    {iter : smallvec.IntoIter (Array Kernel.nbe.V 8#usize) Kernel.nbe.V}
    {en en' : Kernel.nbe.Engine} {cur cur' : Kernel.nbe.V}
    (hwf : EngineWF W en)
    (hvar : IsVarVal en.s cur)
    (htrail : ∀ x ∈ iter.remaining, x = cur)
    (h : Kernel.nbe.Engine.whnf_walk_loop1 iter en cur = Result.ok (en', cur')) :
    EngineExtends en en' ∧ EngineWF W en' ∧ cur' = cur := by
  have hmain : ∀ iter en en' cur',
      Kernel.nbe.Engine.whnf_walk_loop1 iter en cur = Result.ok (en', cur') →
      EngineWF W en → IsVarVal en.s cur → (∀ x ∈ iter.remaining, x = cur) →
      EngineExtends en en' ∧ EngineWF W en' ∧ cur' = cur := by
    refine @Kernel.nbe.Engine.whnf_walk_loop1.fixpoint_induct cur
      (fun fn => ∀ iter en en' cur', fn iter en = Result.ok (en', cur') →
        EngineWF W en → IsVarVal en.s cur → (∀ x ∈ iter.remaining, x = cur) →
        EngineExtends en en' ∧ EngineWF W en' ∧ cur' = cur) ?_ ?_
    · exact admissible_pi_prop fun iter => admissible_pi_prop fun en =>
        admissible_pi_prop fun en' => admissible_pi_prop fun cur' =>
        admissible_apply_arg iter (admissible_apply_arg en
          (admissible_eq_ok (en', cur') _))
    · intro fn ih iter en en' cur' hcall hwf hvar htr
      dsimp only at hcall
      obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
      cases hrem : iter.remaining with
      | nil =>
        have hnone : o = none := by
          simp [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hrem] at hnext
          exact hnext.1.symm
        subst hnone
        have heq := Result.ok_injective hcall; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨.refl en, hwf, rfl⟩
      | cons hd tl =>
        have hsome : o = some hd ∧ iter1 = ⟨tl⟩ := by
          simp [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hrem] at hnext
          exact ⟨hnext.1.symm, hnext.2.symm⟩
        rcases hsome with ⟨rfl, rfl⟩
        have hhd : hd = cur := htr hd (by rw [hrem]; exact List.mem_cons_self ..)
        rw [hhd] at hcall
        simp only [lift, bind_ok] at hcall
        obtain ⟨⟨sl, back⟩, him, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hidx, hsl, hback⟩ := vec_index_mut_eq_ok him
        simp only [U32.cast_Usize_val_eq] at hidx hsl hback
        obtain ⟨hcur_lt, lvl, ty, hcur_val⟩ := hvar
        have hnew_val : ({ sl with whnf_or_domain := cur }).val = (en.s.vals.val[cur.val]'hidx).val := by
          simp [hsl]
        obtain ⟨hsext, hsinv⟩ := hwf.storeInv.set_slot_meta hidx (hback { sl with whnf_or_domain := cur }) hnew_val
          (fun _ => by rw [hnew_val, hcur_val]; intro _; rfl)
          (by
            have hred := hwf.storeInv.redInv cur.val hidx
            dsimp only at hred
            rw [hnew_val, hcur_val]
            rw [hcur_val] at hred
            intro hsp
            simpa [hsl] using hred hsp)
        have hext1 : EngineExtends en { en with s := { en.s with vals := back { sl with whnf_or_domain := cur } } } := {
          store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
          localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
        have hwf1 := hwf.of_ext hext1.toLoose hsinv
        obtain ⟨hext2, hwf2, hcur'⟩ := ih ⟨tl⟩ _ en' cur' hcall hwf1 (IsVarVal.mono hsext ⟨hcur_lt, lvl, ty, hcur_val⟩)
          (fun x hx => htr x (by rw [hrem]; exact List.mem_cons_of_mem _ hx))
        exact ⟨hext1.trans hext2, hwf2, hcur'⟩
  exact hmain iter en en' cur' h hwf hvar htrail

theorem engine_conv_loop1_spec {W : EvalWorld}
    {iter : smallvec.IntoIter (Array U64 4#usize) U64}
    {en en' : Kernel.nbe.Engine} {eager : Usize} {verdict : Bool}
    (hwf : EngineWF W en)
    (hkeys : verdict = true → ∀ key ∈ iter.remaining,
      ∀ x y : Kernel.nbe.V, Kernel.table.words key = Result.ok (Array.make 2#usize [x, y]) → StrongConvPost W en.s x y)
    (h : Kernel.nbe.Engine.conv_loop1 iter en eager verdict = Result.ok en') :
    EngineExtends en en' ∧ EngineWF W en' ∧ en'.s.vals = en.s.vals ∧ en'.s.envs = en.s.envs ∧ en'.s.u = en.s.u := by
  have hmain : ∀ iter en en',
      Kernel.nbe.Engine.conv_loop1 iter en eager verdict = Result.ok en' →
      EngineWF W en →
      (verdict = true → ∀ key ∈ iter.remaining,
        ∀ x y : Kernel.nbe.V, Kernel.table.words key = Result.ok (Array.make 2#usize [x, y]) → StrongConvPost W en.s x y) →
      EngineExtends en en' ∧ EngineWF W en' ∧ en'.s.vals = en.s.vals ∧ en'.s.envs = en.s.envs ∧ en'.s.u = en.s.u := by
    refine @Kernel.nbe.Engine.conv_loop1.fixpoint_induct eager verdict
      (fun fn => ∀ iter en en',
        fn iter en = Result.ok en' →
        EngineWF W en →
        (verdict = true → ∀ key ∈ iter.remaining,
          ∀ x y : Kernel.nbe.V, Kernel.table.words key = Result.ok (Array.make 2#usize [x, y]) → StrongConvPost W en.s x y) →
        EngineExtends en en' ∧ EngineWF W en' ∧ en'.s.vals = en.s.vals ∧ en'.s.envs = en.s.envs ∧ en'.s.u = en.s.u) ?_ ?_
    · exact admissible_pi_prop fun iter => admissible_pi_prop fun en =>
        admissible_pi_prop fun en' =>
        admissible_apply_arg iter (admissible_apply_arg en
          (admissible_eq_ok en' _))
    · intro fn ih iter en en' hcall hwf hks
      dsimp only at hcall
      obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
      cases hrem : iter.remaining with
      | nil =>
        have hnone : o = none := by
          simp [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hrem] at hnext
          exact hnext.1.symm
        subst hnone
        have := Result.ok_injective hcall; subst this
        exact ⟨.refl en, hwf, rfl, rfl, rfl⟩
      | cons hd tl =>
        have hsome : o = some hd ∧ iter1 = ⟨tl⟩ := by
          simp [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hrem] at hnext
          exact ⟨hnext.1.symm, hnext.2.symm⟩
        rcases hsome with ⟨rfl, rfl⟩
        cases verdict with
        | true =>
          simp only [↓reduceIte] at hcall
          obtain ⟨⟨t, back⟩, him, hcall⟩ := bind_eq_ok hcall
          obtain ⟨t1, ht1, hcall⟩ := bind_eq_ok hcall
          have ⟨hlt, ht_eq, hback⟩ : ∃ hlt : eager.val < en.s.equal.val.length,
              en.s.equal.val[eager.val]'hlt = t ∧
              ∀ v', (back v').val = en.s.equal.val.set eager.val v' := by
            unfold Array.index_mut_usize at him
            obtain ⟨x, hx, him⟩ := bind_eq_ok him
            have heq := Result.ok_injective him; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            unfold Array.index_usize at hx
            cases hge : en.s.equal.val[eager.val]? with
            | none => simp [hge] at hx
            | some x0 =>
              simp [hge] at hx; subst hx
              obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hge
              exact ⟨hlt, hget, fun v' => Array.set_val_eq _ _ _⟩
          have ht1_inv : TableInv t1 (fun kw _ => ∀ x y : Kernel.nbe.V, kw = Array.make 2#usize [x, y] → StrongConvPost W en.s x y) :=
            table_insert_spec (ht_eq ▸ hwf.storeInv.equalInv eager.val hlt)
              (fun kw hkw x y hkw_eq =>
                hks rfl hd (by rw [hrem]; exact List.mem_cons_self ..) x y (hkw_eq ▸ hkw)) ht1
          have hequal' : ∀ (i : Nat) (hi : i < (back t1).val.length),
              TableInv ((back t1).val[i]'hi) (fun kw _ => ∀ x y : Kernel.nbe.V, kw = Array.make 2#usize [x, y] →
                StrongConvPost W en.s x y) := by
            intro i hi
            by_cases hEq : i = eager.val
            · subst hEq
              have hget : (back t1).val[eager.val]'hi = t1 := by simp [hback, List.getElem_set_self]
              rw [hget]; exact ht1_inv
            · have hi₀ : i < en.s.equal.val.length := by rw [hback, List.length_set] at hi; exact hi
              have hget : (back t1).val[i]'hi = en.s.equal.val[i]'hi₀ := by simp [hback, List.getElem_set_ne (Ne.symm hEq)]
              rw [hget]; exact hwf.storeInv.equalInv i hi₀
          obtain ⟨hsext, hsinv⟩ := hwf.storeInv.of_same_vecs (s' := { en.s with equal := back t1 })
            rfl rfl rfl hwf.storeInv.instsEpoch hwf.storeInv.propVal hwf.storeInv.sortsInv
            hwf.storeInv.varsInv hwf.storeInv.importedInv hwf.storeInv.constsInv
            hwf.storeInv.evalInv hwf.storeInv.inferInv hwf.storeInv.instsInv
            hequal' hwf.storeInv.levelEqsInv hwf.storeInv.extendedInv
          have hext1 : EngineExtends en { en with s := { en.s with equal := back t1 } } := {
            store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          have hwf1 := hwf.of_ext hext1.toLoose hsinv
          obtain ⟨hext2, hwf2, hv2, he2, hu2⟩ := ih ⟨tl⟩ _ en' hcall hwf1
            (fun ht key hmem x y hkw => StrongConvPost.mono hsext (hks ht key (by rw [hrem]; exact List.mem_cons_of_mem _ hmem) x y hkw))
          exact ⟨hext1.trans hext2, hwf2, hv2, he2, hu2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨⟨t, back⟩, him, hcall⟩ := bind_eq_ok hcall
          obtain ⟨t1, _, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hsext, hsinv⟩ := hwf.storeInv.of_same_vecs (s' := { en.s with unequal := back t1 })
            rfl rfl rfl hwf.storeInv.instsEpoch hwf.storeInv.propVal hwf.storeInv.sortsInv
            hwf.storeInv.varsInv hwf.storeInv.importedInv hwf.storeInv.constsInv
            hwf.storeInv.evalInv hwf.storeInv.inferInv hwf.storeInv.instsInv
            hwf.storeInv.equalInv hwf.storeInv.levelEqsInv hwf.storeInv.extendedInv
          have hext1 : EngineExtends en { en with s := { en.s with unequal := back t1 } } := {
            store := hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
            localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl }
          have hwf1 := hwf.of_ext hext1.toLoose hsinv
          obtain ⟨hext2, hwf2, hv2, he2, hu2⟩ := ih ⟨tl⟩ _ en' hcall hwf1 (fun hf => by cases hf)
          exact ⟨hext1.trans hext2, hwf2, hv2, he2, hu2⟩
  exact hmain iter en en' h hwf hkeys

end Probe
