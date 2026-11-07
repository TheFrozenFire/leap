import Proof.Nbe.Realize
import Proof.Nbe.Cache

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe v

/-! ## Inversion of the bound-variable rules -/

/-- The type of a rigid variable is the type it records, in either grade. -/
theorem vtype_rigid_inv {W Δ g k ty τ} (h : VTypeD W Δ g (.neutral (.rigid k ty) []) τ) :
    τ = ty := by
  cases h with
  | vNeutral ht hs =>
    cases hs
    exact ht
  | vPiIO hp => exact hp.elim

/-- Inferring a bound variable types the captured value itself: infer-only
by its value type, or by a checked type of some scope. -/
theorem infer_bound_inv {W Δ g σ e i τ} (h : InferD W Δ g σ e τ)
    (hn : W.node e = some (.Bound i)) :
    ∃ a, σ.cell i.val = some a ∧
      (VTypeD W Δ g a τ ∨ ∃ ps sc, VTypeD W (Δ.rescope ps sc) .full a τ) := by
  cases h with
  | bound hn' hc hv =>
    rw [hn] at hn'; cases hn'; exact ⟨_, hc, Or.inl hv⟩
  | ioOfFull hf =>
    cases hf with
    | bound hn' hc hv =>
      rw [hn] at hn'; cases hn'; exact ⟨_, hc, Or.inr ⟨_, _, hv⟩⟩
    | _ => simp_all
  | _ => simp_all

/-- Instantiating an identity lambda's type with a rigid variable yields
exactly that variable's recorded type. -/
theorem inst_identity_rigid {W Δ d σ b k ty τ} (hb : W.node b = some (.Bound 0#u32))
    (h : InstD W Δ (.lamType d σ b) (.neutral (.rigid k ty) []) τ) : τ = ty := by
  cases h with
  | instLamType hi =>
    obtain ⟨a, hc, hv⟩ := infer_bound_inv hi hb
    simp only [CEnv.cell_push_zero, show (0#u32 : Std.U32).val = 0 from rfl,
      Option.some.injEq] at hc
    subst hc
    rcases hv with hv | ⟨_, _, hv⟩ <;> exact vtype_rigid_inv hv

/-! ## Milestone: one delayed lambda type, two captures -/

/-- A world whose term `0` is `Bound 0`, the body of an identity lambda. -/
def idWorld : World where
  node e := if e = 0#u32 then some (.Bound 0#u32) else none
  level _ := none
  decl _ := none
  cls _ := .Opaque
  nat := none
  natSucc := none
  string := none
  whnf a b := a = b
  conv _ _ := False
  projType _ _ _ _ _ _ := False
  strChecked _ := False

def idFrame : Ctx := ⟨2, [], 0, fun _ => none, 0⟩

/-- Two rigid captures: of types `Sort 0` and `Sort 1`. -/
def capture₀ : CVal := .neutral (.rigid 0 (.sort fun _ => 0)) []
def capture₁ : CVal := .neutral (.rigid 1 (.sort fun _ => 1)) []

/-- The identity lambda's type, with an arbitrary stored domain. -/
def idType (d : CVal) : CVal := .lamType d (.mk id []) 0#u32

variable {V : Type v} [SetTheory V]

/-- A valuation sending both captures to the empty set. -/
noncomputable def emptyValuation : Valuation V := ⟨fun _ => 0, fun _ _ => empty, fun _ => empty⟩

theorem idWorld_body : idWorld.node 0#u32 = some (.Bound 0#u32) := by simp [idWorld]

theorem idType_inst (d a : CVal) (k : Nat) (ty : CVal) (ha : a = .neutral (.rigid k ty) []) :
    InstD idWorld idFrame (idType d) a ty := by
  subst ha
  refine .instLamType (.bound idWorld_body rfl ?_)
  exact .vNeutral (T := ty) rfl .spineNil

/-- The capture of type `Sort u` carries a certificate with its own type. -/
noncomputable def captureCert (M : Model V) (hg : M.graded empty) (k u : Nat) :
    CaptureCert idWorld idFrame M emptyValuation (.neutral (.rigid k (.sort fun _ => u)) []) where
  type := .sort fun _ => u
  shape := .atom (univ u)
  meaning := empty
  typing := .vNeutral rfl .spineNil
  realizes := .rSort
  denotes := .rigid
  graded := hg
  claim := IORelN.of_mem ⟨IsTy_univ u, empty_mem_univ u⟩

theorem univ_zero_ne_one : (univ 0 : V) ≠ univ 1 := by
  intro h
  have hm := univ_mem_univ (V := V) 0
  rw [← h] at hm
  have hn := univ_not_mem_univZero (V := V) 0
  rw [← univ_zero] at hn
  exact hn hm

/-- **Milestone 1.** Two captures denote the same set but have distinct
intrinsic types. Instantiating one delayed identity-lambda type with each
yields exactly that capture's own type, which realizes a different set; each
capture's certificate records its own type. A denotation-only environment
could not tell the two instantiations apart. -/
theorem delayed_identity_two_captures (M : Model V) (hg : M.graded empty) (d : CVal) :
    let θ := (emptyValuation : Valuation V)
    ValDenotes idWorld M idFrame θ capture₀ empty ∧ ValDenotes idWorld M idFrame θ capture₁ empty ∧
      InstD idWorld idFrame (idType d) capture₀ (.sort fun _ => 0) ∧
      InstD idWorld idFrame (idType d) capture₁ (.sort fun _ => 1) ∧
      (∀ τ, InstD idWorld idFrame (idType d) capture₀ τ → τ = .sort fun _ => 0) ∧
      (∀ τ, InstD idWorld idFrame (idType d) capture₁ τ → τ = .sort fun _ => 1) ∧
      TypeRealizes idWorld idFrame M θ (.sort fun _ => 0) (.atom (univ 0)) ∧
      TypeRealizes idWorld idFrame M θ (.sort fun _ => 1) (.atom (univ 1)) ∧
      (univ 0 : V) ≠ univ 1 ∧
      EnvSat idWorld M idFrame θ .full ((CEnv.mk id []).push capture₀) (· = 0) ∧
      EnvSat idWorld M idFrame θ .full ((CEnv.mk id []).push capture₁) (· = 0) := by
  intro θ
  have sat : ∀ k u, EnvSat idWorld M idFrame θ .full
      ((CEnv.mk id []).push (.neutral (.rigid k (.sort fun _ => u)) [])) (· = 0) := by
    rintro k u i a rfl hc
    simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
    subst hc
    exact ⟨captureCert M hg k u, fun _ => ⟨IsTy_univ u, empty_mem_univ u⟩⟩
  exact ⟨.rigid, .rigid, idType_inst d _ 0 _ rfl, idType_inst d _ 1 _ rfl,
    fun τ h => inst_identity_rigid idWorld_body h, fun τ h => inst_identity_rigid idWorld_body h,
    .rSort, .rSort, univ_zero_ne_one, sat 0 0, sat 1 1⟩

/-! ## Milestone: replaying one cache entry in a later declaration world -/

/-- **Milestone 1.** One exact inference cache entry of a store certified in
declaration world `W` is certified in a later world `W'` by its own key,
result code and derivation: infer-only in every compatible frame, and fully
checked in compatible frames of its scope, or of every scope for an
`ANY_SCOPE` entry. -/
theorem cache_entry_replays {W W' : World} {scopes origins R} (hx : WorldExtends W W') (hc : W.Closed)
    (h : CacheOK W scopes origins R) {k : Std.U64} {t : nbe.V} {stamp : Std.U32}
    (he : TableHas R.s.infer k (t, stamp)) :
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (τ : CVal), k.val = env.val * 2 ^ 32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R t τ ∧
      (∀ Δ : Ctx, (origins.infer k).Allows Δ → σ.Below Δ.depth → InferD W' Δ .io σ e τ) ∧
      (stamp.val = anyScope → ∀ Δ : Ctx, (origins.infer k).Allows Δ → σ.Below Δ.depth → InferD W' Δ .full σ e τ) ∧
      (stamp.val ≠ 0 → stamp.val ≠ anyScope → ∃ ps, scopes stamp.val = some ps ∧
        ∀ Δ : Ctx, Δ.params = ps → Δ.scope = stamp.val → (origins.infer k).Allows Δ → σ.Below Δ.depth →
          InferD W' Δ .full σ e τ) := by
  obtain ⟨env, e, σ, τ, hk, hr, ht, hev⟩ := (h.replay hx hc).infer k t stamp he
  exact ⟨env, e, σ, τ, hk, hr, ht, hev.io, hev.2.1, hev.2.2⟩

end Kernel.Proof.Nbe
