import Layered.Check.ModuleCodec
import Layered.Check.ModuleScope

/-! # Lookup of the section manifest's sparse dependencies -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

abbrev SparseRef := (String × Digest) × U32 × alloc.sync.Arc parse.artifact.Installed

def SparseRefAt (input : parse.Input) (importer : U32) (toolchain : Array U8 32#usize)
    (ref : SparseRef) : Prop :=
  ∃ spelling,
    Leap.EndStatement.strToUTF8? spelling = some ref.1.1 ∧
    parse.views.Input.native_module_index input spelling = ok (some ref.2.1) ∧
    parse.views.Input.artifact_imports input importer ref.2.1 = ok true ∧
    moduleMapGet input.views.artifacts ref.2.1 = ok (some ref.2.2) ∧
    (alloc.sync.Arc.deref ref.2.2).toolchain = toolchain ∧
    ref.1.2.toArray = ((alloc.sync.Arc.deref ref.2.2).hash.val.map (fun b => UInt8.ofNat b.val)).toArray

private abbrev SparseReadResult :=
  core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
    (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader

private def sparseReadReturn :
    SparseReadResult ⊕ (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed) ×
      parse.artifact.wire.Reader) → Result SparseReadResult
  | .inl stopped => ok stopped
  | .inr pair =>
    let (refs, tail) := pair
    ok (.Ok refs, tail)

/-- A successful sparse lookup reads its records in wire order and appends exactly their
registered dependencies. Each appended module index is fresh among those already seen. -/
private theorem sparse_read_loop_fields :
    ∀ (r : parse.artifact.wire.Reader) (input : parse.Input) (importer : U32)
      (toolchain : Array U8 32#usize) (count : Usize)
      (prior : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (i : Usize) (out : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (tail : parse.artifact.wire.Reader) result,
      parse.artifact.manifest.read_references_loop r input importer toolchain count prior seen i =
        ok result → sparseReadReturn result = ok (.Ok out, tail) →
      ∃ refs : List SparseRef,
        reads (readMany (count.val - i.val) readDependency) (remainingBytes r)
          (refs.map Prod.fst) (remainingBytes tail) ∧
        out.val = prior.val ++ refs.map (·.2.2) ∧
        (refs.map (·.2.1)).Nodup ∧
        ∀ ref ∈ refs, SparseRefAt input importer toolchain ref ∧ ¬ SetMem seen ref.2.1 := by
  partial_induct parse.artifact.manifest.read_references_loop
  intro loop ih r input importer toolchain count prior seen i out tail result h verdict
  dsimp only at h
  by_cases more : i < count
  · simp only [more, ↓reduceIte] at h
    obtain ⟨⟨text, r₁⟩, hText, h⟩ := bind_eq_ok h
    cases text with
    | Err err =>
      obtain ⟨step, hStep, h⟩ := bind_eq_ok h
      change ok (Sum.inl (core.result.Result.Err err, r₁)) = ok step at hStep
      cases Result.ok_injective hStep
      cases Result.ok_injective h
      cases Result.ok_injective verdict
    | Ok spelling =>
      obtain ⟨step, hStep, h⟩ := bind_eq_ok h
      obtain ⟨⟨digest, r₂⟩, hDigest, hStep⟩ := bind_eq_ok hStep
      cases digest with
      | Err err =>
        obtain ⟨next, nextRun, hStep⟩ := bind_eq_ok hStep
        change ok (Sum.inl (core.result.Result.Err err, r₂)) = ok next at nextRun
        cases Result.ok_injective nextRun
        cases Result.ok_injective hStep
        cases Result.ok_injective h
        cases Result.ok_injective verdict
      | Ok wireHash =>
        obtain ⟨next, nextRun, hStep⟩ := bind_eq_ok hStep
        have same : next = step := by
          cases next <;> exact Result.ok_injective hStep
        subst step
        obtain ⟨registered, hRegistered, nextRun⟩ := bind_eq_ok nextRun
        obtain ⟨resolved, hResolved, nextRun⟩ := bind_eq_ok nextRun
        cases resolved with
        | Err _ =>
          obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
          cases Result.ok_injective nextRun
          cases Result.ok_injective h
          cases Result.ok_injective verdict
        | Ok index =>
          have registeredIndex : registered = some index := by
            cases registered <;> simp [core.option.Option.ok_or] at hResolved
            exact congrArg some hResolved
          rw [registeredIndex] at hRegistered
          obtain ⟨included, hIncluded, nextRun⟩ := bind_eq_ok nextRun
          cases included with
          | false =>
            obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
            cases Result.ok_injective nextRun
            cases Result.ok_injective h
            cases Result.ok_injective verdict
          | true =>
            obtain ⟨⟨fresh, seen₁⟩, hInsert, nextRun⟩ := bind_eq_ok nextRun
            cases fresh with
            | false =>
              obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
              cases Result.ok_injective nextRun
              cases Result.ok_injective h
              cases Result.ok_injective verdict
            | true =>
              obtain ⟨entry, hEntry, nextRun⟩ := bind_eq_ok nextRun
              obtain ⟨effective, hEffective, nextRun⟩ := bind_eq_ok nextRun
              cases effective with
              | Err _ =>
                obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
                cases Result.ok_injective nextRun
                cases Result.ok_injective h
                cases Result.ok_injective verdict
              | Ok installed =>
                have registry : entry = some installed := by
                  cases entry <;> simp [core.option.Option.ok_or] at hEffective
                  exact congrArg some hEffective
                rw [registry] at hEntry
                simp only [lift, bind_ok] at nextRun
                rw [u8_array_ne, bind_ok] at nextRun
                by_cases hToolchain : (alloc.sync.Arc.deref installed).toolchain = toolchain
                · rw [decide_eq_false (fun h => h hToolchain)] at nextRun
                  simp only [Bool.false_eq_true, ↓reduceIte] at nextRun
                  obtain ⟨guarded, hChecks, result⟩ := bind_eq_ok nextRun
                  obtain ⟨different, hDifferent, hChecks⟩ := bind_eq_ok hChecks
                  cases different with
                  | true =>
                    cases Result.ok_injective hChecks
                    obtain ⟨_, _, result⟩ := bind_eq_ok result
                    cases Result.ok_injective result
                    cases Result.ok_injective h
                    cases Result.ok_injective verdict
                  | false =>
                    obtain ⟨_, hPush, hChecks⟩ := bind_eq_ok hChecks
                    cases Result.ok_injective hChecks
                    cases Result.ok_injective result
                    obtain ⟨refs, hReadRest, hOut, hDistinct, hClosed⟩ := ih _ _ _ _ _ _ _ _ _ _ _ h verdict
                    obtain ⟨moduleName, hash, hName, hashBytes, hRead⟩ := reader_dependency_fields hText hDigest
                    have hHash : wireHash = Array.to_slice (alloc.sync.Arc.deref installed).hash :=
                      slice_u8_ne_false hDifferent
                    have spec : SparseRefAt input importer toolchain ((moduleName, hash), index, installed) := by
                      refine ⟨spelling, hName, hRegistered, hIncluded, hEntry, hToolchain, ?_⟩
                      rw [hashBytes, hHash]
                      simp [Array.to_slice]
                    obtain ⟨fresh, _, members⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hInsert
                    have nextIndex := usize_wrapping_succ_val i (len := count.val) (by scalar_tac) (by scalar_tac)
                    refine ⟨((moduleName, hash), index, installed) :: refs, ?_, ?_, ?_, ?_⟩
                    · change i.val < count.val at more
                      have remaining : count.val - i.val = count.val - (i.wrapping_add 1#usize).val + 1 := by
                        rw [nextIndex]
                        omega
                      rw [remaining]
                      change readDependency (remainingBytes r) = some ((moduleName, hash), remainingBytes r₂) at hRead
                      change readMany (count.val - (i.wrapping_add 1#usize).val) readDependency
                        (remainingBytes r₂) = some (refs.map Prod.fst, remainingBytes tail) at hReadRest
                      simp only [reads, readMany, Bind.bind, StateT.bind, hRead, Option.bind_some, hReadRest]
                      rfl
                    · rw [hOut, vec_push_val hPush, List.append_assoc]
                      rfl
                    · refine List.nodup_cons.mpr ⟨?_, hDistinct⟩
                      intro hMem
                      obtain ⟨ref, inRefs, hIndex⟩ := List.mem_map.mp hMem
                      exact (hClosed ref inRefs).2 ((members _).mpr (.inl hIndex))
                    · intro ref inRefs
                      rcases List.mem_cons.mp inRefs with rfl | inRefs
                      · exact ⟨spec, fresh rfl⟩
                      · obtain ⟨witness, unseen⟩ := hClosed ref inRefs
                        exact ⟨witness, fun wasSeen => unseen ((members _).mpr (.inr wasSeen))⟩
                · simp only [decide_eq_true hToolchain, ↓reduceIte, bind_ok] at nextRun
                  obtain ⟨_, _, nextRun⟩ := bind_eq_ok nextRun
                  cases Result.ok_injective nextRun
                  cases Result.ok_injective h
                  cases Result.ok_injective verdict
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    obtain ⟨hOut, rfl⟩ := Prod.mk.inj (Result.ok_injective verdict)
    cases core.result.Result.Ok.inj hOut
    have done : count.val - i.val = 0 := by
      change ¬i.val < count.val at more
      omega
    exact ⟨[], by simp [reads, readMany, done, Pure.pure, StateT.pure], by simp, by simp, by simp⟩

theorem read_references_fields {r tail : parse.artifact.wire.Reader} {input : parse.Input}
    {arg : parse.artifact.Module} {out : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (h : parse.artifact.manifest.read_references r input arg = ok (.Ok out, tail)) :
    ∃ refs : List SparseRef,
      reads (readVec 36 readDependency) (remainingBytes r) (refs.map Prod.fst) (remainingBytes tail) ∧
      out.val = refs.map (·.2.2) ∧ (refs.map (·.2.1)).Nodup ∧
      ∀ ref ∈ refs, SparseRefAt input arg.index arg.toolchain ref := by
  unfold parse.artifact.manifest.read_references at h
  obtain ⟨⟨size, cursor⟩, hCount, h⟩ := bind_eq_ok h
  cases size with
  | Err _ => cases Result.ok_injective h
  | Ok count =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨result, hLoop, hReturn⟩ := bind_eq_ok h
    have returned : sparseReadReturn result = ok (.Ok out, tail) := by
      cases result <;> exact hReturn
    obtain ⟨refs, hRefs, hOut, hDistinct, hProperties⟩ :=
      sparse_read_loop_fields _ _ _ _ _ _ _ _ _ _ _ hLoop returned
    have countRead := reader_count_fields (by decide : 0 < (36#usize).val) hCount
    change readCount 36 (remainingBytes r) = some (count.val, remainingBytes cursor) at countRead
    change readMany (count.val - (0#usize).val) readDependency (remainingBytes cursor) =
      some (refs.map Prod.fst, remainingBytes tail) at hRefs
    have zero : (0#usize).val = 0 := rfl
    simp only [zero, Nat.sub_zero] at hRefs
    refine ⟨refs, ?_, ?_, hDistinct, fun ref mem => (hProperties ref mem).1⟩
    · simp only [reads, readVec, Bind.bind, StateT.bind, countRead, Option.bind_some, hRefs]
    · change out.val = [] ++ refs.map (·.2.2) at hOut
      simpa only [List.nil_append] using hOut

end Layered.Check.ModuleCodec
