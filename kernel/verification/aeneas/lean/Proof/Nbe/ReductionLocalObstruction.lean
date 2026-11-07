import Proof.Nbe.Reduction
import Proof.Nbe.LocalCacheObstruction

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.ReductionLocalObstruction

open LocalCacheObstruction

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A let-local whose stored value term refers to another term-level local. -/
def subject : CVal := .neutral (.loc 9 2 (.sort (fun _ => 0)) (some 0#u32)) []

/-- The source's rigid-variable scope bound does not constrain its let value's locals. -/
theorem subject_below (k : Nat) : subject.Below k := by trivial

/-- The local reduction succeeds in the frame supplying its free local. -/
theorem step_in_context : Derives world frame (.step subject (localCode.code 0)) :=
  .stepLocal (.free free_node rfl) .elimsNil

/-- No result of this local reduction can be derived in a frame missing that local. -/
theorem no_step_without_local (r : CVal) : ¬ Derives world emptyFrame (.step subject r) := by
  intro h
  cases h with
  | stepLocal he _ => exact eval_free_empty he

/-- Giving the subject an independent origin cannot justify the step's memo evidence. -/
theorem no_independent_step_evidence :
    ¬ Evidence world ghost.locals .independent (.step subject (localCode.code 0)) := by
  intro h
  exact no_step_without_local _ (h emptyFrame emptyFrame_current trivial)

/-- The same replay failure holds at the call's checking scope and universe parameters. -/
theorem no_independent_step_origin :
    ¬ AtOrigin ghost .independent frame
      (fun d => Derives world d (.step subject (localCode.code 0))) := by
  intro h
  exact no_step_without_local _ (h emptyFrame emptyFrame_current trivial rfl rfl)

/-- Origins assigning every handle independence satisfy the local-head clause. -/
def independentHandles : Handles :=
  ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩

theorem independent_local_head {R : Rd} {v : nbe.V} {lid : Std.U32} {info : nbe.LocalInfo}
    (hl : R.s.locals.val[lid.val]? = some info) (ht : (R.slotVal info.ty).isSome) :
    HeadOrigins independentHandles R v (.Local lid) :=
  ⟨info, hl, ht, LocalOrigin.Refines.refl _⟩

/-- The complete slot-origin clause also admits such an independent local head. -/
theorem independent_local_slot {W : World} {R : Rd} {v : nbe.V} {lid : Std.U32}
    {info : nbe.LocalInfo} (hl : R.s.locals.val[lid.val]? = some info)
    (ht : (R.slotVal info.ty).isSome) (hroot : (R.s.spines.val[0]?).isSome) :
    SlotOrigins W independentHandles R v (.Neutral (.Local lid) 0#u32) :=
  ⟨hroot, LocalOrigin.Refines.refl _, independent_local_head hl ht⟩

/-- The let value's term origin cannot refine an independent source-handle origin. -/
theorem let_term_origin_not_independent :
    ¬ (termOrigin world frame 0#u32).Refines .independent := by
  have hf : HasFree world 0#u32 := .free free_node
  have ho : termOrigin world frame 0#u32 = .dependent frame.context := by
    simp [termOrigin, hf]
  rw [ho]
  intro h
  have hc := h emptyFrame trivial
  change (2 : Nat) = 1 at hc
  omega

/-- An empty environment arena has no reading of the distinguished root environment. -/
theorem no_root_reading {R : Rd} (he : R.s.envs.val = []) :
    ¬ EnvRep R nbe.ROOT (.mk id []) := by
  intro h
  cases h <;> simp_all [Rd.envAt]

/-- Handle coherence permits an empty environment arena, despite requiring a root origin. -/
theorem empty_handle_arenas {W : World} {R : Rd}
    (hv : R.s.vals.val = []) (he : R.s.envs.val = []) (hs : R.s.spines.val = []) :
    HandlesOK W independentHandles R := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro v slot h
    simp [hv] at h
  · intro e node h
    simp [he] at h
  · intro sp node _ h
    simp [hs] at h

/-- Store initialization installs the required identity root in an empty environment arena. -/
theorem init_root_reading {s s' : nbe.Store} {names : verified_arena.Arena env.NameKey}
    (he : s.envs.val = []) (h : nbe.Store.init s = ok s') :
    EnvRep ⟨names, s'⟩ nbe.ROOT (.mk id []) := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, -, h⟩ := bind_eq_ok h
  obtain ⟨nodes, -, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨empty, -, h⟩ := bind_eq_ok h
  obtain ⟨lists, -, h⟩ := bind_eq_ok h
  obtain ⟨empty', -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, ids⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hv := vec_push henvs
  rw [he, List.nil_append] at hv
  refine Reads.root (node := ⟨nbe.ROOT, 0#u32, 0#u32, nbe.NONE, nbe.NONE⟩)
    ?_ rfl rfl (Or.inl ⟨rfl, rfl⟩)
  simp [Rd.envAt, nbe.ROOT, hv]

end Kernel.Proof.Nbe.ReductionLocalObstruction
