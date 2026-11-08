import Proof.Native.PrivateRecordMaps
import Proof.Native.PinnedReading
import Proof.Native.ReferenceLookup

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

noncomputable section

/-- A complete private declaration enumeration at one reader snapshot. Both
the map key and declaration body retain their exact structural readings. -/
def DeclarationMapReads (t : term.Terms) (e : env.Environment)
    (map : Model.FiniteMap U32 env.Decl) (constants : List ConstantInfo) : Prop :=
  List.Forall₂ (fun raw ci => Spec.CNameReads e raw.1 ci.name ∧
    Spec.DeclReads t e raw.2 ci) map.entries constants

/-- A source-ordered mathematical insertion mirrors the private map's complete
enumeration, including removal of a replaced structural name. -/
def insertReading (constants : List ConstantInfo) (ci : ConstantInfo) : List ConstantInfo :=
  ci :: constants.filter (fun previous => decide (previous.name ≠ ci.name))

private theorem forall₂_filter {A B : Type} {R : A → B → Prop}
    {left : List A} {right : List B} (h : List.Forall₂ R left right)
    (p : A → Bool) (q : B → Bool) (agree : ∀ a b, R a b → p a = q b) :
    List.Forall₂ R (left.filter p) (right.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons a b left right hr ht ih =>
    simp only [List.filter_cons]
    rw [agree a b hr]
    split
    · exact .cons hr ih
    · exact ih

/-- One generated private insertion has the exact mathematical insertion
reading. Structural-name injectivity connects replacement by raw handle to
replacement by name; neither hash capacity nor display rendering is used. -/
theorem DeclarationMapReads.put {t e map constants key decl ci}
    (h : DeclarationMapReads t e map constants)
    (injective : ∀ a b nm, Spec.CNameReads e a nm → Spec.CNameReads e b nm → a = b)
    (hname : Spec.CNameReads e key ci.name) (hdecl : Spec.DeclReads t e decl ci) :
    DeclarationMapReads t e (map.put key decl) (insertReading constants ci) := by
  classical
  unfold DeclarationMapReads insertReading Model.FiniteMap.put Model.FiniteMap.erase
  apply List.Forall₂.cons ⟨hname, hdecl⟩
  exact forall₂_filter h _ _ (by
    intro raw previous hr
    apply decide_eq_decide.mpr
    constructor
    · intro hn he
      have hp : Spec.CNameReads e raw.1 ci.name := he ▸ hr.1
      exact hn (injective _ _ _ hp hname)
    · intro hn he
      subst key
      exact hn (hr.1.functional hname))

/-- Arena extension preserves every exact private-map reading without adding
or removing any declaration binding. -/
theorem DeclarationMapReads.mono {t t' e e' map constants}
    (h : DeclarationMapReads t e map constants) (he : Spec.ReadingExtends t t' e e') :
    DeclarationMapReads t' e' map constants := by
  exact List.Forall₂.imp (fun _ _ hr => ⟨hr.1.mono he, hr.2.mono he⟩) h

/-- A complete ordered declaration chunk composes its exact mathematical
readings by the same replacement fold as the generated private map. -/
theorem DeclarationMapReads.updates {t e map constants declarations images}
    (h : DeclarationMapReads t e map constants)
    (injective : ∀ a b nm, Spec.CNameReads e a nm → Spec.CNameReads e b nm → a = b)
    (hd : List.Forall₂ (Spec.DeclReads t e) declarations images) :
    DeclarationMapReads t e (declarationUpdates map declarations)
      (images.foldl insertReading constants) := by
  induction hd generalizing map constants with
  | nil => exact h
  | cons hr _ ih => exact ih (h.put injective hr.name hr)

/-- The empty private declaration map has the empty mathematical reading. -/
theorem declarationMapReads_empty (t e) :
    DeclarationMapReads t e Model.FiniteMap.empty [] := .nil

/-- Full private-map enumeration and its denotation projection tables yield
the complete reference reading required by whole-package matching. -/
theorem referenceReads_of_declarationMapReads {reference : native.Reference} {constants}
    (h : DeclarationMapReads reference.input.t reference.input.env
      reference.declarations.contents constants) :
    ReferenceReads reference ⟨constants, Spec.projectionTables constants⟩ := ⟨h, rfl⟩

/-- Folding complete private packages has the same declaration contents as
inserting their concatenated declaration sequences in source order. -/
theorem private_packages_declarations (before : PrivateMapContents)
    (packages : List PrivatePackage) :
    (packages.foldl PrivatePackage.update before).1 =
      declarationUpdates before.1 (packages.flatMap PrivatePackage.declarations) := by
  induction packages generalizing before with
  | nil => rfl
  | cons package packages ih =>
    rw [List.foldl_cons, ih]
    simp only [PrivatePackage.update, List.flatMap_cons, declarationUpdates, List.foldl_append]

/-- Exact per-declaration reading certificates assemble into the complete
loader image through its proved private-map fold. The image includes every
declaration and the projection tables derived from that complete enumeration. -/
theorem referenceReads_of_private_packages {reference : native.Reference}
    {packages : List PrivatePackage} {images : List ConstantInfo}
    (hmap : privateMapContents reference = packages.foldl PrivatePackage.update
      (Model.FiniteMap.empty, Model.FiniteMap.empty))
    (injective : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b)
    (hread : List.Forall₂ (Spec.DeclReads reference.input.t reference.input.env)
      (packages.flatMap PrivatePackage.declarations) images) :
    ReferenceReads reference
      ⟨images.foldl insertReading [], Spec.projectionTables (images.foldl insertReading [])⟩ := by
  apply referenceReads_of_declarationMapReads
  have contents := congrArg Prod.fst hmap
  change reference.declarations.contents = _ at contents
  rw [private_packages_declarations] at contents
  rw [contents]
  exact (declarationMapReads_empty _ _).updates injective hread

/-- Complete structural reading of the loader's private group map, including
every group's full ordered member vector. -/
def GroupMapReads (e : env.Environment)
    (map : Model.FiniteMap U32 (alloc.vec.Vec U32))
    (groups : List (Name × List Name)) : Prop :=
  List.Forall₂ (fun raw named => Spec.CNameReads e raw.1 named.1 ∧
    List.Forall₂ (Spec.CNameReads e) raw.2.val named.2) map.entries groups

/-- Named group insertion has the same complete replacement order as the
loader's finite private group map. -/
def insertGroupReading (groups : List (Name × List Name)) (name_ : Name)
    (members : List Name) : List (Name × List Name) :=
  (name_, members) :: groups.filter (fun previous => decide (previous.1 ≠ name_))

/-- Structural readings commute with a complete private group insertion. -/
theorem GroupMapReads.put {e map groups key nm names} {members : alloc.vec.Vec U32}
    (h : GroupMapReads e map groups)
    (injective : ∀ a b n, Spec.CNameReads e a n → Spec.CNameReads e b n → a = b)
    (hk : Spec.CNameReads e key nm)
    (hm : List.Forall₂ (Spec.CNameReads e) members.val names) :
    GroupMapReads e (map.put key members) (insertGroupReading groups nm names) := by
  classical
  unfold GroupMapReads insertGroupReading Model.FiniteMap.put Model.FiniteMap.erase
  apply List.Forall₂.cons ⟨hk, hm⟩
  exact forall₂_filter h _ _ (by
    intro raw named hr
    apply decide_eq_decide.mpr
    constructor
    · intro hn he
      exact hn (injective _ _ _ (he ▸ hr.1) hk)
    · intro hn he
      subst key
      exact hn (hr.1.functional hk))

/-- Every member insertion of a generated package group has its exact named
group reading; groups outside the inserted keys remain in the enumeration. -/
theorem GroupMapReads.updates {e map groups keys namedKeys names} {members : alloc.vec.Vec U32}
    (h : GroupMapReads e map groups)
    (injective : ∀ a b n, Spec.CNameReads e a n → Spec.CNameReads e b n → a = b)
    (hk : List.Forall₂ (Spec.CNameReads e) keys namedKeys)
    (hm : List.Forall₂ (Spec.CNameReads e) members.val names) :
    GroupMapReads e (groupUpdates map keys members)
      (namedKeys.foldl (fun groups key => insertGroupReading groups key names) groups) := by
  induction hk generalizing map groups with
  | nil => exact h
  | cons hr _ ih => exact ih (h.put injective hr hm)

/-- Complete package-member readings assemble the loader's entire group map,
including its insertion order and replacement of an earlier group binding. -/
theorem groupMapReads_of_private_packages {reference : native.Reference}
    {packages : List PrivatePackage} {namedPackages : List (List Name)}
    (hmap : privateMapContents reference = packages.foldl PrivatePackage.update
      (Model.FiniteMap.empty, Model.FiniteMap.empty))
    (injective : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b)
    (hread : List.Forall₂ (fun package names =>
      List.Forall₂ (Spec.CNameReads reference.input.env) package.members.val names)
      packages namedPackages) :
    GroupMapReads reference.input.env reference.group.contents
      (namedPackages.foldl (fun groups members =>
        members.foldl (fun groups key => insertGroupReading groups key members) groups) []) := by
  have foldReads : ∀ (before : PrivateMapContents) groups,
      GroupMapReads reference.input.env before.2 groups →
      GroupMapReads reference.input.env
        (packages.foldl PrivatePackage.update before).2
        (namedPackages.foldl (fun groups members =>
          members.foldl (fun groups key => insertGroupReading groups key members) groups) groups) := by
    clear hmap
    induction hread with
    | nil => exact fun _ _ h => h
    | @cons package names packages namedPackages hnames htail ih =>
      intro before groups hg
      exact ih (package.update before) _ (hg.updates injective hnames hnames)
  have result := foldReads (Model.FiniteMap.empty, Model.FiniteMap.empty) [] .nil
  rw [← hmap] at result
  exact result

/-- A checked named group lookup supplies the exact raw private-map group
and every requested constructor member. Structural-name injectivity identifies
the key; the statement does not assume anything about display bytes. -/
theorem GroupMapReads.constructors {e map groups nm members id} {constructors : List Name}
    (h : GroupMapReads e map groups)
    (injective : ∀ a b n, Spec.CNameReads e a n → Spec.CNameReads e b n → a = b)
    (hn : Spec.CNameReads e id nm)
    (hf : groups.find? (fun p => p.1 == nm) = some (nm, members))
    (hc : ∀ name_ ∈ constructors, name_ ∈ members) :
    ∃ group, map.lookup id = some group ∧
      ∀ name_ ∈ constructors, ∃ k ∈ group.val, Spec.CNameReads e k name_ := by
  obtain ⟨⟨key, group⟩, he, hk, hm⟩ := Spec.forall₂_mem_right h (List.mem_of_find?_eq_some hf)
  obtain rfl := injective key id nm hk hn
  refine ⟨group, finite_mem_lookup he, ?_⟩
  intro name_ hn
  exact Spec.forall₂_mem_right hm (hc name_ hn)

end
end Kernel.Proof.Native
