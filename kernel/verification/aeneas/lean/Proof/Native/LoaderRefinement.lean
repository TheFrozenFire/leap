import Proof.Native.ExactInitialization
import Proof.Native.ExactNameRecords
import Proof.Native.ExactLevelRecords
import Proof.Native.ExactExprConstants
import Proof.Native.ExactDeclarationJson
import Proof.Native.PrivateMapReading
import Proof.Native.FixedTraceExtraction

open Aeneas Aeneas.Std Result Proof.Fixpoint ConLeche
namespace Kernel.Proof.Native
open Spec Reader

/-- Full fixed-source reading of a loader state, including every private-map
binding. Mathematical source tables describe all records; private maps retain
the complete enumeration of the records processed so far. -/
structure LoaderStateReads (reference : native.Reference) (tables : RecordTables)
    (constants : List ConstantInfo) (groups : List (Name × List Name)) : Prop where
  tablesRead : ExactTablesRead reference.input tables
  coherent : NamesCoherent reference.input.env
  universes : Levels.UniversesWF reference.input.env.name_keys reference.input.t.u
  declarations : DeclarationMapReads reference.input.t reference.input.env
    reference.declarations.contents constants
  groupsRead : GroupMapReads reference.input.env reference.group.contents groups

/-- Successful initialization establishes the complete empty private maps and
the exact fixed root/zero source bindings. -/
theorem loader_state_initial {input : parse.Input} {tables : RecordTables}
    (hn : tables.names 0 = some .anonymous) (hl : tables.levels 0 = some .zero)
    (h : parse.Input.new FixedData.threads = ok input) :
    LoaderStateReads (FixedData.initial input) tables [] [] where
  tablesRead := exact_tables_initial hn hl h
  coherent := input_new_names_coherent h
  universes := input_new_universes_wf h
  declarations := .nil
  groupsRead := .nil

/-- Arena growth preserves complete private group-map readings. -/
theorem GroupMapReads.mono {t t' e e' map groups}
    (h : GroupMapReads e map groups) (he : ReadingExtends t t' e e') :
    GroupMapReads e' map groups :=
  List.Forall₂.imp (fun _ _ hr => ⟨hr.1.mono he,
    hr.2.imp (fun _ _ hn => hn.mono he)⟩) h

/-- A successful generated private declaration insertion has the complete
mathematical insertion reading, retaining all outside bindings. -/
theorem DeclarationMapReads.insert {t e constants decl ci old} {before after : DeclarationMap}
    (ht : DeclarationMapReads t e before.contents constants)
    (hw : NamesCoherent e) (hr : DeclReads t e decl ci)
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before decl.name decl = ok (old, after)) :
    DeclarationMapReads t e after.contents (insertReading constants ci) := by
  rw [Terms.map_insert_contents Terms.u32_eq_spec h]
  apply ht.put (fun a b nm ha hb => ?_) hr.name hr
  obtain ⟨A, hA, heA⟩ := ha
  obtain ⟨B, hB, heB⟩ := hb
  exact hw.namesInjective _ _ _ _ hA hB (heA.symm.trans heB)

/-- A successful generated private group insertion has the complete named
member-vector reading, retaining all outside bindings. -/
theorem GroupMapReads.insert {e groups key nm names old} {before after : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global} {members : alloc.vec.Vec U32}
    (ht : GroupMapReads e before.contents groups) (hw : NamesCoherent e)
    (hn : CNameReads e key nm) (hm : List.Forall₂ (CNameReads e) members.val names)
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before key members = ok (old, after)) :
    GroupMapReads e after.contents (insertGroupReading groups nm names) := by
  rw [Terms.map_insert_contents Terms.u32_eq_spec h]
  apply ht.put (fun a b nm ha hb => ?_) hn hm
  obtain ⟨A, hA, heA⟩ := ha
  obtain ⟨B, hB, heB⟩ := hb
  exact hw.namesInjective _ _ _ _ hA hB (heA.symm.trans heB)

/-- A term-only loader record preserves the entire private-map enumeration
while extending the exact source tables and their arena readings. -/
theorem LoaderStateReads.term {before after : native.Reference} {tables constants groups}
    (ht : LoaderStateReads before tables constants groups)
    (tablesRead : ExactTablesRead after.input tables)
    (hw : NamesCoherent after.input.env)
    (hu : Levels.UniversesWF after.input.env.name_keys after.input.t.u)
    (he : ReadingExtends before.input.t after.input.t before.input.env after.input.env)
    (hd : after.declarations.contents = before.declarations.contents)
    (hg : after.group.contents = before.group.contents) :
    LoaderStateReads after tables constants groups where
  tablesRead := tablesRead
  coherent := hw
  universes := hu
  declarations := by rw [hd]; exact ht.declarations.mono he
  groupsRead := by rw [hg]; exact ht.groupsRead.mono he

/-- One fixed source record's complete mathematical package update. Empty
packages account for term and metadata records. -/
structure FixedPackageImage where
  declarations : List ConstantInfo
  members : List Name

/-- The exact mathematical declaration and group updates for one fixed record. -/
def FixedPackageImage.update (package : FixedPackageImage)
    (before : List ConstantInfo × List (Name × List Name)) :
    List ConstantInfo × List (Name × List Name) :=
  (package.declarations.foldl insertReading before.1,
    package.members.foldl (fun groups key => insertGroupReading groups key package.members) before.2)

/-- A record certificate refines the actual generated loader transition for
all successful incoming states, without choosing hash or allocation outcomes. -/
def FixedRecordRefinement (tables : RecordTables) (line : Str) (package : FixedPackageImage) : Prop :=
  ∀ before after doc constants groups, LoaderStateReads before tables constants groups →
    native.Reference.record before FixedData.document line = ok (after, doc) →
    LoaderStateReads after tables (package.update (constants, groups)).1
      (package.update (constants, groups)).2

/-- Complete certificates compose over the balanced fixed-source tree. -/
theorem fixed_record_refinements_append {tables left right leftPackages rightPackages}
    (hl : List.Forall₂ (FixedRecordRefinement tables) left.rustLines leftPackages)
    (hr : List.Forall₂ (FixedRecordRefinement tables) right.rustLines rightPackages) :
    List.Forall₂ (FixedRecordRefinement tables)
      (SourceTree.append left right).rustLines (leftPackages ++ rightPackages) := by
  simpa only [SourceTree.rustLines, SourceTree.lines, List.map_append] using List.rel_append hl hr

/-- Complete record certificates compose along the actual successful record
trace. Both private maps retain all bindings in their exact fold order. -/
theorem FixedRecordTrace.refines {tables lines before after packages}
    (trace : FixedRecordTrace lines before after)
    (certs : List.Forall₂ (FixedRecordRefinement tables) lines packages)
    {constants groups} (ht : LoaderStateReads before tables constants groups) :
    LoaderStateReads after tables
      (packages.foldl (fun state package => package.update state) (constants, groups)).1
      (packages.foldl (fun state package => package.update state) (constants, groups)).2 := by
  induction trace generalizing packages constants groups with
  | nil => cases certs; exact ht
  | cons record _ ih =>
    cases certs with
    | cons head tail => exact ih tail (head _ _ _ _ _ ht record)

/-- A complete successful-run record refinement supplies both map-reading
obligations used by the native semantic adapter. -/
theorem successful_maps_of_record_refinements
    {tables : RecordTables} {packages : List FixedPackageImage} {reference : native.Reference}
    {lines : List Str} {input : parse.Input}
    (hn : tables.names 0 = some .anonymous) (hl : tables.levels 0 = some .zero)
    (certs : List.Forall₂ (FixedRecordRefinement tables) lines packages)
    (initialized : parse.Input.new FixedData.threads = ok input)
    (trace : FixedRecordTrace lines (FixedData.initial input) reference) :
    let state := packages.foldl (fun state package => package.update state) ([], [])
    ReferenceReads reference ⟨state.1, Spec.projectionTables state.1⟩ ∧
      GroupMapReads reference.input.env reference.group.contents state.2 := by
  have result := trace.refines certs (loader_state_initial hn hl initialized)
  exact ⟨referenceReads_of_declarationMapReads result.declarations, result.groupsRead⟩

end Kernel.Proof.Native
