import Layered.Check.ModuleArtifactReady
import Layered.Check.ModuleCommit
import Layered.Check.QuotientCalls

/-! # Physical registry and declaration producers for artifact entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models
open Leap.EndStatement ModuleWire

namespace Layered.Check.ModuleCodec

/-- An installation copies the UTF-8 ABI module name into the registry. The
registry's old names keep their exact entries after the outer close. -/
theorem RegistryBinds.names_decode {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = []) (idlePending : before.pending.val = []) (idleBatch : before.pending_batch = none)
    (inactive : before.views.current = none) (old : RegistryNamesDecode before)
    {text : String} (utf8 : strToUTF8? arg.name = some text) : RegistryNamesDecode after := by
  have registry := (call.committed arc mapErr mapErrOk idleJobs idlePending idleBatch inactive).1
  have nameAt : alloc.sync.Arc.as_ref call.moduleName = arg.name := by
    have read := call.ownName
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at read
    exact congrArg alloc.sync.Arc.as_ref (Result.ok_injective read).symm
  intro i entry selected
  have selected := (registry i).symm.trans selected
  by_cases same : i = arg.index
  · simp only [same, ↓reduceIte] at selected
    have entryAt := Option.some.inj (Result.ok_injective selected)
    subst entry
    exact ⟨text, by simpa only [alloc.sync.Arc.as_ref, alloc.sync.Arc.new, ← nameAt] using utf8⟩
  · exact old i entry (by simpa only [same, ↓reduceIte] using selected)

/-- Both quotient producers use the same exact closed list of kind texts. -/
theorem primitive_name_kind_text {kind spelling : Str}
    (call : quotient.primitive_name kind = Result.ok (.Ok spelling)) :
    ∃ q, strToUTF8? kind = some (quotientText q) := by
  unfold quotient.primitive_name at call
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
  have choices : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind" := by
    split at call
    · exact .inl (by simpa using ‹decide _ = true›)
    · split at call
      · exact .inr (.inl (by simpa using ‹decide _ = true›))
      · split at call
        · exact .inr (.inr (.inl (by simpa using ‹decide _ = true›)))
        · split at call
          · exact .inr (.inr (.inr (by simpa using ‹decide _ = true›)))
          · obtain ⟨_, _, contra⟩ := bind_eq_ok call
            cases Result.ok_injective contra
  rcases choices with rfl | rfl | rfl | rfl
  · exact ⟨.type, quotient_wire_strings.1⟩
  · exact ⟨.ctor, quotient_wire_strings.2.1⟩
  · exact ⟨.lift, quotient_wire_strings.2.2.1⟩
  · exact ⟨.ind, quotient_wire_strings.2.2.2⟩

theorem replayed_quotient_text {before after : parse.Input} {row : env.Decl} {display : U32}
    (call : quotient.check_replayed before row display = Result.ok (.Ok (), after))
    {native : String} {text : Str} (kind : row.kind = .Quot native)
    (read : alloc.string.String.as_str native = Result.ok text) :
    ∃ q, strToUTF8? text = some (quotientText q) := by
  obtain ⟨k, value, spelling, _, _, _, _, tag, atText, checked, _⟩ := quotient_replayed_calls call
  have same := env.Kind.Quot.inj (tag.symm.trans kind)
  subst k
  change StdModel.strOfString native = Result.ok text at read
  obtain rfl := Result.ok_injective (atText.symm.trans read)
  exact primitive_name_kind_text checked

/-- The append-only body of owner registration updates one key and leaves the
mapped backing and other lookups fixed. -/
theorem owner_entry_insert {before after : storage.packed.OwnerMap}
    {key : U32} {value : U32 × U32}
    (call : storage.packed.OwnerMap.insert before key value = Result.ok after) :
    ∀ n, storage.packed.OwnerMap.lookup_entry after n =
      if n = key then Result.ok (some value) else storage.packed.OwnerMap.lookup_entry before n := by
  unfold storage.packed.OwnerMap.insert at call
  have update : ∃ old,
      std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before.local key value = Result.ok (old, after.local) ∧
      after.base = before.base := by
    obtain ⟨route, routed, call⟩ := bind_eq_ok call
    cases route with
    | inr out =>
      cases Result.ok_injective call
      split at routed
      · dsimp only at routed
        split at routed
        · obtain ⟨⟨old, entries⟩, inserted, routed⟩ := bind_eq_ok routed
          cases Result.ok_injective routed
          exact ⟨old, inserted, rfl⟩
        · cases Result.ok_injective routed
      · cases Result.ok_injective routed
    | inl _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨old, entries⟩, inserted, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        exact ⟨old, inserted, rfl⟩
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨old, inserted, rfl⟩
  obtain ⟨old, inserted, backing⟩ := update
  obtain ⟨_, selected, other⟩ := hashMap_insert_spec _ _ _ eqSpec_u32 _ _ _ _ old inserted
  intro n
  have lookup (om : storage.packed.OwnerMap) :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 om.local n =
      Result.ok (om.local.contents.lookup n) :=
    hashMap_get_spec _ _ _ eqSpec_u32 om.local n
  unfold storage.packed.OwnerMap.lookup_entry
  rw [lookup after, lookup before]
  by_cases same : n = key
  · subst n
    simp only [selected, bind_ok, eq_self, ↓reduceIte]
  · simp only [other n same, backing, same, ↓reduceIte]

/-- At an active artifact view, registering the actual declaration writes the
current ordinal and consumes its current row index. -/
theorem register_artifact_owner {before after : parse.Input} {n display current : U32}
    {identity : alloc.sync.Arc Str} (active : before.views.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index before.views.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (call : parse.views.Input.register_artifact_declaration before n display = Result.ok after) :
    after.views.current = before.views.current ∧ after.views.identities = before.views.identities ∧
    after.views.next_row = before.views.next_row.wrapping_add 1#u32 ∧
    after.views.installed_blocks = before.views.installed_blocks ∧
    ∀ key, storage.packed.OwnerMap.lookup_entry after.views.owners key =
      if key = n then Result.ok (some (current, before.views.next_row))
      else storage.packed.OwnerMap.lookup_entry before.views.owners key := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨views, registered, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold parse.views.ModuleViews.register at registered
  simp only [active, lift, bind_ok, native, core.option.Option.is_some, Option.isSome, ↓reduceIte] at registered
  obtain ⟨_, _, registered⟩ := bind_eq_ok registered
  obtain ⟨om, inserted, registered⟩ := bind_eq_ok registered
  have owner := owner_entry_insert inserted
  split at registered
  · obtain ⟨found, _, registered⟩ := bind_eq_ok registered
    cases found with
    | none =>
      cases Result.ok_injective registered
      exact ⟨active.symm, rfl, rfl, rfl, owner⟩
    | some copies =>
      obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      split at registered
      · cases Result.ok_injective registered
        exact ⟨active.symm, rfl, rfl, rfl, owner⟩
      · iterate 2 obtain ⟨_, _, registered⟩ := bind_eq_ok registered
        cases Result.ok_injective registered
        exact ⟨active.symm, rfl, rfl, rfl, owner⟩
  · iterate 7 obtain ⟨_, _, registered⟩ := bind_eq_ok registered
    split at registered
    · obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      cases Result.ok_injective registered
      exact ⟨active.symm, rfl, rfl, rfl, owner⟩
    · cases Result.ok_injective registered
      exact ⟨active.symm, rfl, rfl, rfl, owner⟩

end Layered.Check.ModuleCodec
