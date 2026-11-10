module

public import Proof.Native.ReferenceData
public import Proof.Native.BoundReadings
public import Proof.Native.MatchData

@[expose] public section

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- The mathematical image of every declaration loaded into a reference's
private declaration map. It uses structural names, full declaration readings,
and the denotation projection tables. Map capacity is not part of the image. -/
structure ReferenceReads (reference : native.Reference) (image : Env) : Prop where
  declarations : List.Forall₂
    (fun raw ci => Spec.CNameReads reference.input.env raw.1 ci.name ∧
      Spec.DeclReads reference.input.t reference.input.env raw.2 ci)
    reference.declarations.contents.entries image.consts
  projections : image.tables = Spec.projectionTables image.consts
  nameStorage : Spec.ArenaWF reference.input.env.name_keys
  nodeStorage : Spec.ArenaWF reference.input.t.scope.nodes
  levelStorage : Spec.ArenaWF reference.input.t.u.levels

/-- A fixed successful loader result has a unique complete mathematical
reading, independently of the chosen reading proofs. -/
theorem ReferenceReads.functional {r : native.Reference} {a b : Env}
    (ha : ReferenceReads r a) (hb : ReferenceReads r b) : a = b := by
  have hc : a.consts = b.consts := Spec.forall₂_functional
    (fun h h' => h.2.functional h'.2) ha.declarations hb.declarations
  cases a
  cases b
  simp_all only [Env.mk.injEq, true_and]
  exact ha.projections.trans hb.projections.symm

/-- Every fixed inductive's constructor names occur in its loader group.
This is a structural property of the fixed group map, independent of models. -/
def ReferenceGroups (reference : native.Reference) (image : Env) : Prop :=
  ∀ n cv caps, image.find? n = some (.indInfo cv caps) →
    ∀ id, Spec.CNameReads reference.input.env id n →
      ∃ group, reference.group.contents.lookup id = some group ∧
        ∀ ctor ∈ caps.ctors, ∃ k ∈ group.val, Spec.CNameReads reference.input.env k ctor

/-- The source image is tied to this version's embedded bytes. The reference
and its image are witnesses of fixed data, not choices made from the actual
input. `ReferenceReads` exposes the loader's readability obligation. -/
structure VersionReading (version : ReferenceVersion) where
  reference : native.Reference
  loaded : native.Reference.load version.source = ok reference
  image : Env
  reads : ReferenceReads reference image
  groups : ReferenceGroups reference image

/-- Successful loads of the same embedded release have the same full image.
This is the determinism fact used when model and authorization witnesses
refer to the same generated loader. -/
theorem versionReading_unique {version : ReferenceVersion} (a b : VersionReading version) :
    a.image = b.image := by
  have hr := Result.ok_injective (a.loaded.symm.trans b.loaded)
  exact (hr ▸ a.reads).functional b.reads

/-- Agreement of selected declaration readings, up to renaming
of bound universe parameters and reducibility hints. Members are declaration
names, so enumeration order and hash-table capacity do not enter the relation. -/
def DeclarationsMatch (actual pinned : Env) (members : List Name) : Prop :=
  ∀ n ∈ members, ∃ a b, actual.find? n = some a ∧ pinned.find? n = some b ∧ BoundReadingEq a b

/-- Every selected member has a declaration on both sides; an absent member
cannot satisfy package equality. -/
theorem DeclarationsMatch.member {actual pinned : Env} {members : List Name}
    (h : DeclarationsMatch actual pinned members) {n : Name} (hn : n ∈ members) :
    ∃ a b, actual.find? n = some a ∧ pinned.find? n = some b ∧ BoundReadingEq a b := h n hn

/-- Declaration agreement restricts to every subset of its selected names. -/
theorem DeclarationsMatch.restrict {actual pinned : Env} {members needed : List Name}
    (h : DeclarationsMatch actual pinned members) (hs : ∀ n ∈ needed, n ∈ members) :
    DeclarationsMatch actual pinned needed := fun n hn => h n (hs n hn)

/-- Structural names of the complete checked handle list in source-image order. -/
noncomputable def packageNames (r : native.Reference) (pinned : Env) (ids : List U32) : List Name := by
  classical
  exact (pinned.consts.map ConstantInfo.name).filter
    (fun nm => decide (∃ n ∈ ids, Spec.CNameReads r.input.env n nm))

/-- A whole matched package retains the exact successful comparisons, their
complete dependency/group closure and the association of checked handles with
structural member names. Both complete images read those same comparisons. -/
structure PackageReading (actual pinned : Env) (members : List Name) : Prop where
  declarations : DeclarationsMatch actual pinned members
  closed : ∃ t e reference ids,
    Spec.EnvironmentReads t e actual ∧ Spec.LookupCoherent t e actual ∧
    ReferenceReads reference pinned ∧
    (∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b) ∧ ReferenceGroups reference pinned ∧
    CheckedPackage t e reference ids ∧ members = packageNames reference pinned ids

/-- A closed package exposes the full matched declarations of each member. -/
theorem PackageReading.member {actual pinned members}
    (h : PackageReading actual pinned members) {n} (hn : n ∈ members) :
    ∃ a b, actual.find? n = some a ∧ pinned.find? n = some b ∧ BoundReadingEq a b :=
  h.declarations n hn

end Kernel.Proof.Native
