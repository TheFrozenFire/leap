import Proof.Nbe.LocalContext
import Proof.Nbe.SemanticStorage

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
  known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

def root : CEnv := .mk id []
def localType : CVal := .pi 0#u32 root 0#u32
def function : CVal := .neutral (.loc 7 1 localType none) []
def captures : CEnv := root.push function
def localCode : LocalCode := ⟨3, .sort (fun _ => 0), none⟩
def frame : Ctx := ⟨0, [], 1, fun i => if i = 0 then some localCode
  else if i = 1 then some ⟨7, localType, none⟩ else none, 1, []⟩
def emptyFrame : Ctx := ⟨0, [], 1, fun _ => none, 2, []⟩

theorem free_node : world.node 0#u32 = some (.Free 0#u32) := by simp [world]
theorem bound_node : world.node 1#u32 = some (.Bound 0#u32) := by simp [world]
theorem app_node : world.node 2#u32 = some (.App 1#u32 1#u32) := by simp [world]

/-- The cached expression's nodes contain no free-variable node. -/
theorem application_nodes :
    world.node 2#u32 = some (.App 1#u32 1#u32) ∧
    world.node 1#u32 = some (.Bound 0#u32) := ⟨app_node, bound_node⟩

/-- Infer-only application can force a captured type containing a free node,
even though the application itself contains only bound nodes. -/
theorem infer_with_local : InferD world frame .io captures 2#u32 (localCode.code 0) := by
  refine .appIOAvoids (T := localType) (P := localType) app_node ?_ .whnfRefl
    trivial (Avoids.free free_node) ?_
  · exact .inferBound bound_node rfl (.vNeutral .headLoc .spineNil)
  · exact .instPi (.free free_node rfl)

theorem eval_free_empty {σ v} : ¬ EvalD world emptyFrame σ 0#u32 v := by
  intro h
  cases h <;> simp_all [world, emptyFrame]

theorem function_type {Δ g τ} (h : VTypeD world Δ g function τ) : τ = localType := by
  unfold VTypeD at h
  generalize hf : Form.vtype g function τ = f at h
  induction h generalizing τ with
  | vNeutral ht hs => cases hf; cases hs; cases ht; rfl
  | vPiIO hp => cases hf; exact hp.elim
  | vtypeVariant hv _ ih =>
    cases hf
    exact ih (by rw [hv.var_inv fun _ hh => hh.loc_inv]; rfl)
  | _ => cases hf

theorem bound_type {Δ g τ} (h : InferD world Δ g captures 1#u32 τ) : τ = localType := by
  cases h with
  | inferBound hn hc hv =>
    rw [bound_node] at hn
    cases hn
    simp only [captures, show (0#u32 : Std.U32).val = 0 from rfl,
      CEnv.cell_push_zero, Option.some.injEq] at hc
    subst hc
    exact function_type hv
  | ioOfFull hf =>
    cases hf with
    | inferBound hn hc hv =>
      rw [bound_node] at hn
      cases hn
      simp only [captures, show (0#u32 : Std.U32).val = 0 from rfl,
      CEnv.cell_push_zero, Option.some.injEq] at hc
      subst hc
      exact function_type hv
    | _ => simp_all [world]
  | _ => simp_all [world]

/-- The weak head normal form of the local's Π type is itself. -/
theorem whnf_localType {Δ P} (h : WhnfD world Δ localType P) : P = localType := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs => cases hs

/-- Replaying the application without its captured type's local context fails,
in either grade and for every claimed result. -/
theorem infer_empty {Δ g τ} (hΔ : Δ.locals = emptyFrame.locals) :
    ¬ InferD world Δ g captures 2#u32 τ := by
  intro h
  have nofree : ∀ Δ' σ v, Δ'.locals = Δ.locals → ¬ EvalD world Δ' σ 0#u32 v := by
    intro Δ' σ v hl he
    cases he with
    | free _ hl' => rw [hl, hΔ] at hl'; cases hl'
    | _ => simp_all [world]
  have inst : ∀ Δ' A τ, Δ'.locals = Δ.locals → ¬ InstD world Δ' localType A τ := by
    intro Δ' A τ hl hi
    cases hi with
    | instPi he => exact nofree _ _ _ hl he
  cases h with
  | appIOUses hn hf hw _ _ _ hi | appIOAvoids hn hf hw _ _ hi
  | appFullUses hn hf hw _ _ _ _ _ _ _ hi | appFullAvoids hn hf hw _ _ _ _ _ _ hi =>
    rw [app_node] at hn
    cases hn
    rw [bound_type hf] at hw
    rw [whnf_localType hw] at hi
    exact inst _ _ _ rfl hi
  | ioOfFull hf =>
    cases hf with
    | appFullUses hn hf hw _ _ _ _ _ _ _ hi | appFullAvoids hn hf hw _ _ _ _ _ _ hi =>
      rw [app_node] at hn
      cases hn
      rw [bound_type hf] at hw
      rw [whnf_localType hw] at hi
      exact inst _ _ _ (by rfl) hi
    | _ => simp_all [world]
  | _ => simp_all [world]

/-- A ghost state whose local table holds the frame's locals in its context and
none in the empty frame's. -/
def ghost : Ghost where
  scopes _ := none
  locals c := if c = frame.context then frame.locals else fun _ => none
  handles := ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩

theorem frame_current : frame.Current ghost.locals := by simp [Ctx.Current, ghost]

theorem emptyFrame_current : emptyFrame.Current ghost.locals := by
  simp [Ctx.Current, ghost, emptyFrame, frame]

/-- Successful inference alone cannot justify insertion with independent
all-frames evidence: its depth bound does not constrain local lookups in
captured types. -/
theorem successful_infer_without_cache_evidence :
    InferD world frame .io captures 2#u32 (localCode.code 0) ∧
    ¬ InferEvidence world ghost .independent 0 captures 2#u32 (localCode.code 0) := by
  refine ⟨infer_with_local, fun h => ?_⟩
  exact infer_empty rfl (h.1 rfl emptyFrame emptyFrame_current trivial)

/-- The entry has replayable evidence in the current frames of its local context. -/
theorem dependent_cache_evidence :
    InferEvidence world ghost (.dependent frame.context) 0 captures 2#u32 (localCode.code 0) := by
  have hne : (0 : Nat) ≠ anyScope := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
  refine ⟨fun _ Δ hc ho => ?_, fun h => (hne h).elim, fun h _ => (h rfl).elim⟩
  have ho : Δ.context = frame.context := ho
  have hl : Δ.locals 0 = some localCode := by
    rw [hc, ho]; simp [ghost, frame]
  refine .appIOAvoids (T := localType) (P := localType) app_node ?_ .whnfRefl
    trivial (Avoids.free free_node) ?_
  · exact .inferBound bound_node rfl (.vNeutral .headLoc .spineNil)
  · exact .instPi (.free free_node hl)

/-- A different context cannot use the dependent entry, even at the same
rigid depth, checking scope and universe parameters. -/
theorem cross_context_rejected :
    ¬ (LocalOrigin.dependent frame.context).Allows emptyFrame := by
  intro h
  have hi : (2 : Nat) = 1 := h
  omega

/-- A frame of the entry's context missing locals the context created is not
current, so no evidence applies to it. -/
theorem missing_locals_rejected :
    ¬ ({ emptyFrame with context := frame.context } : Ctx).Current ghost.locals := by
  intro h
  have hl := congrFun h 0
  simp [ghost, frame, emptyFrame] at hl

end Kernel.Proof.Nbe.LocalCacheObstruction
