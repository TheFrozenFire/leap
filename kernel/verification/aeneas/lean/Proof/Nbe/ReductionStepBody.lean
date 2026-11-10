import Proof.Nbe.PrefixContracts
import Proof.Nbe.GuardBE
import Proof.Nbe.ReductionMemo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Probe accounting and recursion counters do not change the logical engine state. -/
theorem Inv.control {W G Δ names} {self : nbe.Engine} (h : Inv W G Δ names self)
    (probe : Option Std.U32) (aborted : Bool) (depth : Std.U32) :
    Inv W G Δ names { self with probe := probe, aborted := aborted, depth := depth } where
  frame := ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩
  current := h.current
  scope := h.scope
  world := ⟨h.world.nameKeys, h.world.terms, h.world.levels, h.world.decls, h.world.installer,
    h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
  store := h.store
  cache := h.cache
  handles := h.handles
  termScopes := h.termScopes
  prefixes := h.prefixes
  termStore := h.termStore
  termRoots := h.termRoots.congr rfl rfl rfl rfl
  clearable := { h.clearable with }
  memoPrefixes := by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl
  localFresh := h.localFresh

/-- The recursion guard preserves the step callback's specification on success and Rust error. -/
theorem guarded_step_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (inst : core.ops.function.FnOnce nbe.Engine.step.closure nbe.Engine
      (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine))
    (hc : StepClosureContract W names inst.call_once) :
    StepClosureContract W names (fun c self => nbe.Engine.guarded inst self c) := by
  intro head sp v self out h G Δ a hinv hv ha hb hu
  unfold nbe.Engine.guarded at h
  obtain ⟨depth, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨depth', _, h⟩ := bind_eq_ok h
    obtain ⟨message, _, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
      hinv.control self.probe self.aborted depth', EngineExtends.refl _, fun _ hv => by cases hv⟩
  · obtain ⟨⟨r, en⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨depth', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      hc head sp v { self with depth := depth } _ hcall G Δ a
        (hinv.control self.probe self.aborted depth) hv ha hb hu
    exact ⟨G1, Δ1, hg1, hfg1, hinv1.control en.probe en.aborted depth', hx1, hq1⟩

/-- The distinguished stuck marker has the reserved numeric identity. -/
theorem stuck_val {stuck : Std.U32} (h : nbe.STUCK = ok stuck) : stuck.val = U32.max - 1 := by
  unfold nbe.STUCK at h
  have he := UScalar.sub_equiv core.num.U32.MAX 1#u32
  rw [h] at he
  have hs := he.2.1
  simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits] at hs ⊢
  omega

/-- The generated step body preserves probe accounting and records replayable reducts. -/
theorem step_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (closurePrefix : StepClosurePrefixContract W names
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)) :
    Contract.step W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  obtain ⟨x, hx⟩ : ∃ x, (Rd.ofEngine names self).slotVal v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  have hcast := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.step, Proof.Core.body] at h
  simp only [hv1, hv2, bind_ok] at h
  cases hval : slot.val <;> simp only [hval, bind_ok] at h
  all_goals try
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun opt hop _ hr => by cases hop; cases hr⟩
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i red hnone
    obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
    have hchoice_inv : ∀ out1, choice = .inr out1 → EnginePost W names G Δ self out1
        (fun d g R opt => ∀ r, opt = some r →
          ValOut a.Below (G.handles.val v) (fun d' b => Derives W d' (.step a b)) d g R r) := by
      intro out1 hchoice_eq
      subst choice
      cases hp : self.probe with
      | none =>
        simp only [hp] at hchoice
        cases Result.ok_injective hchoice
      | some left =>
        simp only [hp] at hchoice
        split at hchoice
        · obtain ⟨message, _, hchoice⟩ := bind_eq_ok hchoice
          obtain ⟨_, -, hchoice⟩ := bind_eq_ok hchoice
          cases Result.ok_injective hchoice
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
            hinv.control (some left) true self.depth, EngineExtends.refl _, fun _ hv => by cases hv⟩
        · obtain ⟨left', _, hchoice⟩ := bind_eq_ok hchoice
          cases Result.ok_injective hchoice
    cases choice with
    | inr out1 =>
      dsimp! at h
      cases Result.ok_injective h
      exact hchoice_inv _ rfl
    | inl probe =>
      dsimp! at h
      obtain ⟨⟨r, en1⟩, hguard, h⟩ := bind_eq_ok h
      have hv : (Rd.ofEngine names self).slotVal v = some (.Neutral _ _) := hx.trans (congrArg some hval)
      obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
        guarded_step_spec W names
          { call_once := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs }
          ih.step_closure_call_once _ _ v { self with probe := probe } _ hguard G Δ a
          (hinv.control probe self.aborted self.depth) hv ha hb hu
      have bounded := guarded_read_property
        { call_once := Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs }
        (fun n => a.LocalPrefix W n)
        (fun n R opt => ∀ r, opt = some r → PrefixValReads W n R r) hguard (by
          intro depth result callback n within opt hr r eq
          exact (closurePrefix _ _ v _ result callback G Δ a
            ((hinv.control probe self.aborted self.depth).recursionDepth depth) hv ha hb hu
            hinv.memoPrefixes n hinv.prefixes within).2.2.2 r (hr.trans (congrArg core.result.Result.Ok eq)))
      cases r with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
      | Ok opt =>
        dsimp! at h
        obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
        have hstuckval := stuck_val hstuck
        obtain ⟨red, hred, h⟩ := bind_eq_ok h
        have hredval : red = opt.getD stuck := by
          cases opt <;>
            simp only [core.option.Option.map_or,
              nbe.Engine.step.closure_1.Insts.CoreOpsFunctionFnOnceTupleVU32.call_once, bind_ok] at hred <;>
            exact (Result.ok_injective hred).symm
        subst red
        obtain ⟨slot1, hs1, _⟩ := Option.map_eq_some_iff.mp (hx1.vals v _ hx)
        have hs1' : en1.s.vals.val[v.val]? = some slot1 := hs1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs1'] at h
        cases h
        have hm := StoreExtends.redMemo (Rd.ofEngine names en1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hs1) (opt.getD stuck)
        have hgo := hg1.vals v _ hx
        have hmem : ∀ r, Memo (opt.getD stuck) = some r → r.val ≠ U32.max - 1 →
            ∃ a b, ReadsVal (Rd.ofEngine names en1) v a ∧ ReadsVal (Rd.ofEngine names en1) r b ∧
              ScopedBy a.Below b ∧ UsableBy (G1.handles.val v) (G1.handles.val r) ∧
              Evidence W G1.locals (G1.handles.val v) (.step a b) := by
          intro r hmr hst
          cases opt with
          | none =>
            have hr : r = stuck := by
              have hm' : stuck ≠ nbe.NONE ∧ stuck = r := by simpa [Memo] using hmr
              exact hm'.2.symm
            subst r
            exact False.elim (hst hstuckval)
          | some result =>
            have hr : r = result := by
              have hm' : result ≠ nbe.NONE ∧ result = r := by simpa [Memo] using hmr
              exact hm'.2.symm
            subst r
            obtain ⟨b, hrb, hsc, hus, hat⟩ := hq1 (some result) rfl result rfl
            exact ⟨a, b, ha.mono hx1, hrb, hsc, by rw [hgo]; exact hus,
              by rw [hgo]; exact hat.evidence trivial⟩
        refine ⟨G1, Δ1, hg1, hfg1,
          hinv1.setRed hcast (by rw [hcast]; exact hs1) hmem (by
            intro r memo notStuck
            cases opt with
            | none =>
              have eq : stuck = r := (show stuck ≠ nbe.NONE ∧ stuck = r by simpa [Memo] using memo).2
              exact (notStuck (eq ▸ hstuckval)).elim
            | some next =>
              have eq : next = r := (show next ≠ nbe.NONE ∧ next = r by simpa [Memo] using memo).2
              subst r
              obtain ⟨b, read, _, _, _⟩ := hq1 (some next) rfl next rfl
              refine ⟨a, b, ha.mono hx1, read, fun n within => ?_⟩
              obtain ⟨b', read', pref⟩ := bounded n within (some next) rfl next rfl
              exact Reads.functional read' read ▸ pref), hx1.trans (hm.issued (EvaluatorIssuance.of_eq rfl rfl rfl rfl
            (funext fun w => slotVal_setRed _ _ _ (by rw [hcast]; exact hs1) _ w) rfl rfl)),
          fun val hv r hr => ?_⟩
        cases hv
        obtain ⟨b, hrb, hsc, hus, hat⟩ := hq1 opt rfl r hr
        exact ⟨b, hrb.mono hm, hsc, hus, hat⟩
  · cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun opt hop _ hr => by cases hop; cases hr⟩
  · rename_i red hnone hstuck
    cases Result.ok_injective h
    obtain ⟨a', b, ha', hb', hsc, hus, hat⟩ :=
      hinv.cache.red v slot slot.red hs (by
        have hne : slot.red ≠ nbe.NONE := by
          intro he
          apply hnone
          apply UScalar.eq_of_val_eq
          rw [he]
          unfold nbe.NONE core.num.U32.MAX
          decide
        simp [Memo, hne])
        (by
          intro he
          apply hstuck
          apply UScalar.eq_of_val_eq
          change slot.red.val = 4294967294
          simpa [U32.max_eq] using he)
    rw [Reads.functional ha ha'] at *
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun opt hop r hr => ?_⟩
    cases hop
    cases hr
    exact ⟨b, hb', hsc, hus, fun d hc ho _ _ => hat d hc ho⟩

end Kernel.Proof.Nbe
