import Proof.Nbe.ReductionSpines
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- An optional reduct and the state on either outcome stay within the input's local prefix. -/
def StepFootprintPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok (some v) → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- Local-head reduction uses only the local definition and the neutral's existing spine. -/
def LocalStepFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.step.closure → nbe.Engine →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ lid sp v self out, f (.Local lid, sp, v) self = ok out → ∀ G Δ a,
    Inv W G Δ names self → (Rd.ofEngine names self).slotVal v = some (.Neutral (.Local lid) sp) →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      StepFootprintPost W names n self out

/-- The generated local-step callback composes evaluation and elimination footprints on success and error. -/
theorem local_step_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    LocalStepFootprintContract W names
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) := by
  intro lid sp v self out call G Δ a inv raw read below usable n prefixes bounded
  have read0 := read
  obtain ⟨code, es, rfl, head, spine⟩ :
      ∃ code es, a = .neutral code es ∧ Reads (Rd.ofEngine names self) .head (.Local lid) code ∧
        Reads (Rd.ofEngine names self) .spine sp es := by
    cases read with
    | neutral stored head spine => rw [raw] at stored; cases stored; exact ⟨_, _, rfl, head, spine⟩
    | _ => simp_all
  cases head with
  | @loc _ info T stored typeRead =>
    dsimp only [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once,
      Proof.Core.body] at call
    simp only [lift, bind_ok] at call
    obtain ⟨entry, indexed, call⟩ := bind_eq_ok call
    have eq := vec_index indexed
    rw [U32.cast_Usize_val_eq, stored] at eq
    cases eq
    cases value : info.value with
    | none =>
      simp only [value] at call
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ hr => by cases hr⟩
    | some term =>
      simp only [value] at call
      obtain ⟨⟨r, en⟩, evaluated, call⟩ := bind_eq_ok call
      have termScoped : TermScoped W Δ.termLocals.length term := by
        obtain ⟨info', hit, index⟩ := inv.termScopes.localHeads v lid sp raw usable
        rw [stored] at hit
        cases hit
        exact ((inv.prefixes.locals lid.val info stored).choose_spec.2.2.2 term value).mono (by omega)
      have rootUsable := inv.handles.root_usable G rfl Δ
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
        ih.eval self nbe.ROOT term _ evaluated G Δ (.mk id []) inv inv.store.root trivial rootUsable termScoped
      obtain ⟨foot1, prefixes1, bounded1⟩ :=
        ih.eval_footprint self nbe.ROOT term _ evaluated G Δ (.mk id []) inv inv.store.root
          trivial rootUsable termScoped n prefixes (bounded.1.2.2 term value) trivial
      cases r with
      | Err err =>
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1, fun _ hr => by cases hr⟩
      | Ok f =>
        obtain ⟨B, hB, scopeB, useB, _⟩ := result1 f rfl
        obtain ⟨B', hB', prefixB⟩ := bounded1 f rfl
        cases Reads.functional hB' hB
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
          core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
        obtain ⟨view, viewed, call⟩ := bind_eq_ok call
        cases Result.ok_injective viewed
        obtain ⟨elims, listed, call⟩ := bind_eq_ok call
        simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at call
        obtain ⟨⟨result, en2⟩, applied, call⟩ := bind_eq_ok call
        have parts : SlotOrigins W G.handles (Rd.ofEngine names self) v (.Neutral (.Local lid) sp) := by
          obtain ⟨slot, hit, same⟩ := Option.map_eq_some_iff.mp raw
          exact same ▸ inv.handles.slots v slot hit
        obtain ⟨node, nodeRead⟩ := Option.isSome_iff_exists.mp parts.1
        have spineOrigin : (G1.handles.spine sp).Refines (G.handles.val v) := by
          rw [ghost1.spines sp node nodeRead]
          exact parts.2.1
        have origin : (G.termOrigin W Δ nbe.ROOT term).Refines (G.handles.val v) := by
          unfold Ghost.termOrigin
          rw [inv.handles.root]
          exact termOrigin_refines usable (fun _ => inv.handles.localHeads v lid sp raw)
        have readings := elims_spec (spine.mono growth1.toStoreExtends) listed
        have origins := elims_origins inv1.handles (spine.mono growth1.toStoreExtends) spineOrigin listed
        have allowed1 : (G.handles.val v).Allows Δ1 := by
          cases origin : G.handles.val v with
          | independent => trivial
          | dependent c =>
            have same : Δ.context = c := by
              simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows] using usable
            exact frame1.context.trans same
        obtain ⟨foot2, prefixes2, bounded2⟩ :=
          ih.apply_elims_footprint en f _ _ applied G1 Δ1 B es (G.handles.val v) inv1 hB readings
            (scopeB _ trivial) (by rw [frame1.depth]; exact below.2) allowed1
            (useB.trans origin) origins n prefixes1 prefixB bounded.2
        cases result with
        | Err err =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
          cases Result.ok_injective call
          exact ⟨foot1.trans foot2, prefixes2, fun _ hr => by cases hr⟩
        | Ok r =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
          cases Result.ok_injective call
          exact ⟨foot1.trans foot2, prefixes2, fun v hr => by cases hr; exact bounded2 r rfl⟩

end Kernel.Proof.Nbe
