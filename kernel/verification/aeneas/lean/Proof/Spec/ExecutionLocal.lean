import Proof.Spec.ExecutionContracts
import Proof.Nbe.LocalBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

universe v
variable {V : Type v} {source : Reading V}

/-- Lazy local lookup preserves root-independent memo provenance when its
annotation is evaluated below its own index. The allocated local shares the
actual callback value and output ghost; absent locals and failed annotation
checks retain the cache on their Rust-error return. -/
theorem local_dependency_body {history W names fs}
    (ordinary : CoreSpec W names fs)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs)) :
    DependencyLocalSemantics history W source names (Proof.Core.«local» (Proof.Core.body fs)) := by
  intro self index out called ghost frame invariant cache
  dsimp only [Proof.Core.«local», Proof.Core.body] at called
  obtain ⟨castIndex, castRead, called⟩ := bind_eq_ok called
  simp only [lift] at castRead
  cases Result.ok_injective castRead
  simp only [alloc.vec.Vec.deref, Slice.from_val, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq, bind_ok] at called
  cases declared : self.locals.val[index.val]? with
  | none =>
    rw [declared] at called
    unfold core.option.Option.ok_or_else at called
    obtain ⟨result, failed, called⟩ := bind_eq_ok called
    obtain ⟨err, made, failed⟩ := bind_eq_ok failed
    cases Result.ok_injective failed
    dsimp only at called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    exact ⟨ghost, frame, .refl _ _, .refl _, invariant, .refl _, cache, .refl _ _ _,
      fun _ success => by cases success⟩
  | some declaration =>
    obtain ⟨type, value⟩ := declaration
    rw [declared] at called
    simp only [core.option.Option.ok_or_else, bind_ok] at called
    obtain ⟨found, queried, called⟩ := bind_eq_ok called
    have lookup := map_get_lookup local_key_eq_spec queried
    cases found with
    | some handle =>
      cases Result.ok_injective called
      obtain ⟨entry, present, resultRead⟩ := invariant.frame.created index type value handle lookup
      obtain ⟨_, origin⟩ := invariant.cache.localIds self.s.context index type value handle lookup
      have usable : (ghost.handles.val handle).Refines (.dependent frame.context) := by
        rcases origin with independent | dependent
        · rw [independent]
          exact .independent _
        · rw [dependent, ← invariant.frame.context]
          exact .refl _
      obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
        local_hit invariant index entry present handle resultRead usable
      exact ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
        cache.mono storage.toStoreExtends ghosts rfl,
        .of_zero_footprint invariant.frame valid.frame frames (.refl _ _), post⟩
    | none =>
      have sourceLocal : frame.termLocals[index.val]? = some (type, value) :=
        invariant.frame.termLocals.symm ▸ declared
      obtain ⟨typeScope, valueScope⟩ := invariant.termScopes.declarations index.val type value sourceLocal
      have indexBound : index.val < frame.termLocals.length := (List.getElem?_eq_some_iff.mp sourceLocal).1
      have typeScoped := typeScope.mono (Nat.le_of_lt indexBound)
      have rootUsable : ghost.UsableEnv frame nbe.ROOT := by
        change (ghost.handles.env nbe.ROOT).Allows frame
        rw [invariant.handles.root]
        trivial
      obtain ⟨⟨result, engine⟩, evaluated, called⟩ := bind_eq_ok called
      obtain ⟨typeGhost, typeFrame, typeGhosts, typeFrames, typeInvariant, typeStorage,
        typeCache, typeFlow, typePost⟩ := evaluate self nbe.ROOT type _ evaluated ghost frame (.mk id [])
          invariant cache invariant.store.rootEnv trivial rootUsable typeScoped
      cases result with
      | Err err =>
        cases Result.ok_injective called
        exact ⟨typeGhost, typeFrame, typeGhosts, typeFrames, typeInvariant, typeStorage,
          typeCache, typeFlow, fun _ success => by cases success⟩
      | Ok typeHandle =>
        obtain ⟨typeValue, typeRead, typeBelow, typeOrigin, typeOrdinary, typeDependency⟩ := typePost typeHandle rfl
        have footprint := ordinary.eval_footprint self nbe.ROOT type _ evaluated ghost frame (.mk id [])
          invariant invariant.store.rootEnv trivial rootUsable typeScoped index.val invariant.prefixes typeScope trivial
        have absent := invariant.local_absent_of_footprint typeInvariant typeFrames index type value
          declared lookup footprint.1
        obtain ⟨actual, actualRead, actualPrefix⟩ := footprint.2.2 typeHandle rfl
        cases Reads.functional actualRead typeRead
        have context : engine.s.context = self.s.context := by
          apply UScalar.eq_of_val_eq
          exact typeInvariant.frame.context.symm.trans (typeFrames.context.trans invariant.frame.context)
        have declaration : engine.locals.val[index.val]? = some (type, value) := by
          rw [← typeInvariant.frame.termLocals, typeFrames.termLocals]
          exact sourceLocal
        have allowed : (ghost.termOrigin W frame nbe.ROOT type).Allows typeFrame :=
          typeFrames.allows (LocalOrigin.join_allows rootUsable (termOrigin_allows W frame type))
        obtain ⟨localId, identified, called⟩ := bind_eq_ok called
        obtain ⟨⟨handle, allocated⟩, pushed, called⟩ := bind_eq_ok called
        obtain ⟨locals, appended, called⟩ := bind_eq_ok called
        obtain ⟨⟨old, table⟩, inserted, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        have contents := Terms.map_insert_contents local_key_eq_spec inserted
        rw [← context] at contents
        obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
          allocate_local typeInvariant index type value typeHandle localId handle locals table absent declaration
            typeValue typeRead (fun k => typeBelow k trivial) actualPrefix valueScope
            (LocalOrigin.refines_context (typeOrigin typeFrame allowed))
            (typeOrdinary typeFrame typeInvariant.current allowed) identified pushed appended contents
        have sameTable : allocated.s.eval = engine.s.eval := by
          obtain ⟨_, _, _, rfl⟩ := push_structure pushed
          rfl
        have flow : DependencyFrameFlow history source frame laterFrame := by
          intro root supported
          have typeFrameSupport := typeFlow root supported
          have declarations := supported.frame_declaration sourceLocal
          have checked := typeDependency root typeFrame typeInvariant.current allowed typeFrameSupport
            (supported_root id) declarations.1
          have typeSupport := (supported_eval_parts checked.formSupport).2.2
          exact allocated_local_frame_support typeInvariant.frame valid.frame frames storage.toStoreExtends
            typeRead identified pushed appended contents typeFrameSupport typeSupport declarations.2
        refine ⟨laterGhost, laterFrame, typeGhosts.trans ghosts typeStorage, typeFrames.trans frames,
          valid, typeStorage.trans storage, typeCache.mono storage.toStoreExtends ghosts sameTable, flow, ?_⟩
        intro returned success
        obtain ⟨result, resultRead, resultBelow, resultOrigin, resultOrdinary⟩ := post returned success
        refine ⟨result, resultRead, resultBelow, ?_, ?_⟩
        · rw [← typeFrames.context]
          exact resultOrigin
        · rw [← typeFrames.context]
          exact resultOrdinary

end Kernel.Proof.ModelConstruction
