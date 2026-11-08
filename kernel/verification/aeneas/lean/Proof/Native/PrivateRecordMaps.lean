import Proof.Native.PrivateDeclarations
import Proof.Native.FixedRecordTrace

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- One complete native record updates both private maps by its entire ordered
declaration package. Term and metadata records use the empty package. Every
inserted declaration retains provenance at the record's resulting reader state. -/
def RecordMapUpdate (before after : native.Reference) : Prop :=
  ∃ (declarations : List env.Decl) (members : alloc.vec.Vec U32),
    after.declarations.contents = declarationUpdates before.declarations.contents declarations ∧
    members.val = declarations.map env.Decl.name ∧
    after.group.contents = groupUpdates before.group.contents members.val members ∧
    ∀ decl ∈ declarations, ParsedNativeDeclaration after.input decl

/-- A record without declarations retains both complete private maps. -/
theorem RecordMapUpdate.empty {before after : native.Reference}
    (hd : after.declarations.contents = before.declarations.contents)
    (hg : after.group.contents = before.group.contents) : RecordMapUpdate before after :=
  ⟨[], alloc.vec.Vec.new U32, hd, rfl, hg, by simp⟩

/-- The ordered declaration chunk and generated group loop describe both maps
of a complete package record, including every retained outside binding. -/
theorem RecordMapUpdate.package {before after : native.Reference} {members : alloc.vec.Vec U32}
    (hd : DeclarationChunk after.input before.declarations after.declarations
      (alloc.vec.Vec.new U32) members)
    (hg : after.group.contents = groupUpdates before.group.contents members.val members) :
    RecordMapUpdate before after := by
  obtain ⟨declarations, hd, hm, hp⟩ := hd
  exact ⟨declarations, members, hd, by simpa using hm, hg, hp⟩

macro "native_record_map_step " h:ident : tactic => `(tactic|
  first
  | (guard_cursor_call $h native.Reference.record_loop0
     obtain ⟨out, htypes, $h⟩ := bind_eq_ok $h
     have htypeChunk := reference_type_declarations _ _ _ _ htypes)
  | (guard_cursor_call $h native.Reference.record_loop1
     obtain ⟨out, hctors, $h⟩ := bind_eq_ok $h
     have hctorChunk := reference_constructor_declarations _ _ _ _ hctors)
  | (guard_cursor_call $h native.Reference.record_loop2
     obtain ⟨out, hrecs, $h⟩ := bind_eq_ok $h
     have hrecChunk := reference_recursor_declarations _ _ _ _ hrecs)
  | (guard_cursor_call $h SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
     obtain ⟨iter, hiter, $h⟩ := bind_eq_ok $h
     simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
       core.slice.Slice.iter] at hiter
     cases Result.ok_injective hiter)
  | (guard_cursor_call $h native.Reference.record_loop3
     obtain ⟨out, hgroups, $h⟩ := bind_eq_ok $h
     have hgroupContents := reference_group_loop_contents _ _ _ _ hgroups)
  | (simp only [core.result.Result.expect, core.result.Result.unwrap, core.option.Option.unwrap] at $h:ident; done)
  | (split at $h:ident)
  | native_declaration_step $h)

/-- Every successful generated record implements a complete ordered update of
its private declaration and group maps. This statement does not require
unconditional initialization or a chosen allocation capacity. -/
theorem reference_record_maps {before after : native.Reference} {doc next : json.Document}
    {line : Str} (h : native.Reference.record before doc line = ok (after, next)) :
    RecordMapUpdate before after := by
  unfold native.Reference.record at h
  repeat' native_record_map_step h
  all_goals try (simp at h; done)
  all_goals first
  | (cases Result.ok_injective h
     exact RecordMapUpdate.empty rfl rfl)
  | (cases Result.ok_injective h
     apply RecordMapUpdate.package
     · first
       | exact (by assumption : DeclarationChunk _ _ _ _ _).append
           ((by assumption : DeclarationChunk _ _ _ _ _).append (by assumption))
       | apply DeclarationChunk.cons (by assumption) (by assumption) (by assumption)
         exact DeclarationChunk.nil _ _ _
     · simpa only [List.drop_zero] using (by assumption))

/-- One source-ordered package and its exact parser snapshot. Empty packages
account for records that only extend the reader's source tables. -/
structure PrivatePackage where
  input : parse.Input
  declarations : List env.Decl
  members : alloc.vec.Vec U32

/-- The package vector enumerates exactly its parsed declarations in source
order, including replacements of an existing private binding. -/
def PrivatePackage.Valid (package : PrivatePackage) : Prop :=
  package.members.val = package.declarations.map env.Decl.name ∧
    ∀ decl ∈ package.declarations, ParsedNativeDeclaration package.input decl

/-- Complete finite contents of the two loader-private maps. -/
abbrev PrivateMapContents :=
  Model.FiniteMap U32 env.Decl × Model.FiniteMap U32 (alloc.vec.Vec U32)

/-- The exact finite contents of a generated reference's private maps. -/
def privateMapContents (reference : native.Reference) : PrivateMapContents :=
  (reference.declarations.contents, reference.group.contents)

/-- The full private-map effect of a package, independently of hash capacity. -/
def PrivatePackage.update (before : PrivateMapContents) (package : PrivatePackage) :
    PrivateMapContents :=
  (declarationUpdates before.1 package.declarations,
    groupUpdates before.2 package.members.val package.members)

/-- Every successful fixed record run exposes its complete private-map fold
and all parsed declarations. No binding is discarded from the refinement. -/
theorem FixedRecordTrace.private_maps {lines before after}
    (trace : FixedRecordTrace lines before after) :
    ∃ packages : List PrivatePackage,
      (∀ package ∈ packages, package.Valid) ∧
      privateMapContents after = packages.foldl PrivatePackage.update (privateMapContents before) := by
  induction trace with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons line lines before middle doc after record trace ih =>
    obtain ⟨declarations, members, hd, hm, hg, hp⟩ := reference_record_maps record
    obtain ⟨packages, hv, he⟩ := ih
    let package : PrivatePackage := ⟨middle.input, declarations, members⟩
    have update : privateMapContents middle = package.update (privateMapContents before) :=
      Prod.ext hd hg
    refine ⟨package :: packages, ?_, ?_⟩
    · intro p hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨hm, hp⟩
      · exact hv p hm'
    · simpa only [List.foldl_cons, ← update] using he

/-- Every successful embedded loader run starts this complete private-map fold
at empty declaration and group maps, even when initialization depends on the
model's Arc-ownership choice. -/
theorem FixedRecordTrace.initial_private_maps {lines input after}
    (trace : FixedRecordTrace lines (FixedData.initial input) after) :
    ∃ packages : List PrivatePackage,
      (∀ package ∈ packages, package.Valid) ∧
      privateMapContents after = packages.foldl PrivatePackage.update
        (Model.FiniteMap.empty, Model.FiniteMap.empty) := by
  exact trace.private_maps

end
end Kernel.Proof.Native
