import Proof.Nbe.LocalContext

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.LocalCacheObstruction

set_option maxHeartbeats 2000000

/-- A stored free variable, a bound variable, and its application to itself. -/
def world : World where
  node e := if e = 0#u32 then some (.Free 0#u32)
    else if e = 1#u32 then some (.Bound 0#u32)
    else if e = 2#u32 then some (.App 1#u32 1#u32) else none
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

def root : CEnv := .mk id []
def localType : CVal := .pi 0#u32 root 0#u32
def function : CVal := .neutral (.loc 7 1 localType none) []
def captures : CEnv := root.push function
def localCode : LocalCode := ⟨3, .sort (fun _ => 0), none⟩
def frame : Ctx := ⟨0, [], 1, fun i => if i = 0 then some localCode
  else if i = 1 then some ⟨7, localType, none⟩ else none, 1⟩
def emptyFrame : Ctx := ⟨0, [], 1, fun _ => none, 2⟩

theorem free_node : world.node 0#u32 = some (.Free 0#u32) := by simp [world]
theorem bound_node : world.node 1#u32 = some (.Bound 0#u32) := by simp [world]
theorem app_node : world.node 2#u32 = some (.App 1#u32 1#u32) := by simp [world]

/-- The cached expression's nodes contain no free-variable node. -/
theorem application_nodes :
    world.node 2#u32 = some (.App 1#u32 1#u32) ∧
    world.node 1#u32 = some (.Bound 0#u32) := ⟨app_node, bound_node⟩

/-- The rigid-depth side condition of inference-cache evidence holds in every frame. -/
theorem captures_below (k : Nat) : captures.Below k := by
  simp [captures, root, function, localType, CEnv.push, CEnv.subst, CEnv.cells,
    CEnv.Below, CEnv.BelowCells, CVal.Below, CHead.Below, CElim.BelowAll]

/-- Infer-only application can force a captured type containing a free node,
even though the application itself contains only bound nodes. -/
theorem infer_with_local : InferD world frame .io captures 2#u32 (localCode.code 0) := by
  refine .appIO (T := localType) (P := localType) (A := .unused) app_node ?_ rfl
    trivial (Or.inr ⟨Avoids.free free_node, rfl⟩) ?_
  · exact .bound bound_node rfl (.vNeutral rfl .spineNil)
  · exact .instPi (.free free_node rfl)

theorem eval_free_empty {σ v} : ¬ EvalD world emptyFrame σ 0#u32 v := by
  intro h
  cases h <;> simp_all [world, emptyFrame]

theorem function_type {Δ g τ} (h : VTypeD world Δ g function τ) : τ = localType := by
  cases h with
  | vNeutral ht hs => cases hs; exact ht
  | vPiIO hp => exact hp.elim

theorem bound_type {Δ g τ} (h : InferD world Δ g captures 1#u32 τ) : τ = localType := by
  cases h with
  | bound hn hc hv =>
    rw [bound_node] at hn
    cases hn
    simp only [captures, show (0#u32 : Std.U32).val = 0 from rfl,
      CEnv.cell_push_zero, Option.some.injEq] at hc
    subst hc
    exact function_type hv
  | ioOfFull hf =>
    cases hf with
    | bound hn hc hv =>
      rw [bound_node] at hn
      cases hn
      simp only [captures, show (0#u32 : Std.U32).val = 0 from rfl,
      CEnv.cell_push_zero, Option.some.injEq] at hc
      subst hc
      exact function_type hv
    | _ => simp_all [world]
  | _ => simp_all [world]

/-- Replaying the application without its captured type's local context fails,
in either grade and for every claimed result. -/
theorem infer_empty {Δ g τ} (hΔ : Δ.locals = emptyFrame.locals) :
    ¬ InferD world Δ g captures 2#u32 τ := by
  intro h
  have nofree : ∀ σ v, ¬ EvalD world Δ σ 0#u32 v := by
    intro σ v he
    cases he <;> simp_all [world, emptyFrame]
  cases h with
  | appIO hn hf hw hp hb hi | appFull hn hf hw hp hd ha hc hb hi =>
    rw [app_node] at hn
    cases hn
    have ht := bound_type hf
    change _ = _ at hw
    rw [ht] at hw
    subst hw
    cases hi with
    | instPi he => exact nofree _ _ he
  | ioOfFull hf =>
    cases hf with
    | appFull hn hf hw hp hd ha hc hb hi =>
      rw [app_node] at hn
      cases hn
      have ht := bound_type hf
      change _ = _ at hw
      rw [ht] at hw
      subst hw
      cases hi with
      | instPi he =>
        cases he <;> simp_all [world, emptyFrame]
    | _ => simp_all [world]
  | _ => simp_all [world]

/-- Successful inference alone cannot justify insertion with independent
all-frames evidence: its depth bound does not constrain local lookups in
captured types. -/
theorem successful_infer_without_cache_evidence (scopes : Scopes) :
    InferD world frame .io captures 2#u32 (localCode.code 0) ∧
    ¬ InferEvidence world scopes .independent 0 captures 2#u32 (localCode.code 0) := by
  refine ⟨infer_with_local, fun h => ?_⟩
  exact infer_empty rfl (h.1 rfl emptyFrame trivial (captures_below _))

/-- The entry has replayable evidence in extensions of its creation context. -/
theorem dependent_cache_evidence (scopes : Scopes) :
    InferEvidence world scopes (.dependent frame.localContext) 0 captures 2#u32
      (localCode.code 0) := by
  have hne : (0 : Nat) ≠ anyScope := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
  refine ⟨fun _ Δ ho _ => ?_, fun h => (hne h).elim, fun h _ => (h rfl).elim⟩
  refine .appIO (T := localType) (P := localType) (A := .unused) app_node ?_ rfl
    trivial (Or.inr ⟨Avoids.free free_node, rfl⟩) ?_
  · exact .bound bound_node rfl (.vNeutral rfl .spineNil)
  · exact .instPi (.free free_node (ho.2 0 localCode rfl))

/-- A different context cannot use the dependent entry, even at the same
rigid depth, checking scope and universe parameters. -/
theorem cross_context_rejected :
    ¬ (LocalOrigin.dependent frame.localContext).Allows emptyFrame := by
  intro h
  have hi : (2 : Nat) = 1 := h.1
  omega

/-- Matching the context id alone does not authorize a frame missing locals
that existed when the entry was created. -/
theorem missing_locals_rejected :
    ¬ (LocalOrigin.dependent frame.localContext).Allows
      { emptyFrame with context := frame.context } := by
  intro h
  have hl := h.2 0 localCode rfl
  cases hl

end Kernel.Proof.Nbe.LocalCacheObstruction
