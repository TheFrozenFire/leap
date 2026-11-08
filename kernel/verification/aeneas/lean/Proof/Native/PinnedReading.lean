module

public import Proof.Native.ReferenceData
public import Proof.Native.BoundReadings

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

/-- The source image is tied to this version's embedded bytes. The reference
and its image are witnesses of fixed data, not choices made from the actual
input. `ReferenceReads` exposes the loader's readability obligation. -/
structure VersionReading (version : ReferenceVersion) where
  reference : native.Reference
  loaded : native.Reference.load version.source = ok reference
  image : Env
  reads : ReferenceReads reference image

/-- Successful loads of the same embedded release have the same full image.
This is the determinism fact used when model and authorization witnesses
refer to the same generated loader. -/
theorem versionReading_unique {version : ReferenceVersion} (a b : VersionReading version) :
    a.image = b.image := by
  have hr := Result.ok_injective (a.loaded.symm.trans b.loaded)
  exact (hr ▸ a.reads).functional b.reads

/-- Agreement of whole package readings at their member names, up to renaming
of bound universe parameters and reducibility hints. Members are declaration
names, so enumeration order and hash-table capacity do not enter the relation. -/
def PackageReading (actual pinned : Env) (members : List Name) : Prop :=
  ∀ n ∈ members, ∃ a b, actual.find? n = some a ∧ pinned.find? n = some b ∧ BoundReadingEq a b

/-- Every selected member has a declaration on both sides; an absent member
cannot satisfy package equality. -/
theorem PackageReading.member {actual pinned : Env} {members : List Name}
    (h : PackageReading actual pinned members) {n : Name} (hn : n ∈ members) :
    ∃ a b, actual.find? n = some a ∧ pinned.find? n = some b ∧ BoundReadingEq a b := h n hn

/-- A package equality restricts to every subset of its member names. -/
theorem PackageReading.restrict {actual pinned : Env} {members needed : List Name}
    (h : PackageReading actual pinned members) (hs : ∀ n ∈ needed, n ∈ members) :
    PackageReading actual pinned needed := fun n hn => h n (hs n hn)

end Kernel.Proof.Native
