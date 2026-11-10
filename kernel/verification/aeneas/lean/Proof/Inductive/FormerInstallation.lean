import Proof.Inductive.DeclarationImage
import Proof.Inductive.HistoryBridge
import Proof.Inductive.PackageAssembly

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- A projection table depends only on the selected constructor entry. -/
private theorem projectionTable_of_constructor_lookup {source target ci table}
    (constructors : ∀ nm cv np nf,
      target.find? (fun item : ConLeche.ConstantInfo => item.name == nm) = some (.ctorInfo cv np nf) →
      source.find? (fun item : ConLeche.ConstantInfo => item.name == nm) = some (.ctorInfo cv np nf))
    (computed : projectionTable target ci = some table) :
    projectionTable source ci = some table := by
  cases ci <;> simp only [projectionTable] at computed ⊢ <;> try contradiction
  case indInfo cv caps =>
    split at computed <;> try contradiction
    next ctor eq =>
      split at computed <;> try contradiction
      next ctorCv np nf found =>
        rw [constructors ctor ctorCv np nf found]
        exact computed

/-- Installing only type formers preserves the complete installer invariant.
Their constructor slots are still absent at this checkpoint. The new image is
constructed from the executed lookup and declaration readings. -/
theorem Insertions.former_installer
    {terms before after declarations sourceImage}
    (trace : Insertions before after declarations)
    (source : InstallerInvariant terms before sourceImage)
    (readings : ∀ raw ∈ declarations, ∃ ci, DeclReads terms before raw ci)
    (formers : ∀ raw ∈ declarations, ∃ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all)
    (pending : ∀ raw ∈ declarations, ∀ np ni ctors recursive reflexive nested all,
      raw.kind = .Inductive np ni ctors recursive reflexive nested all →
      ∀ ctor ∈ ctors.val, lookupDecl after ctor = ok none) :
    ∃ image, InstallerInvariant terms after image := by
  have growth := (trace.extension terms).toReadingExtends
  have readable : ∀ handle raw, lookupDecl after handle = ok (some raw) →
      ∃ ci, DeclReads terms after raw ci := by
    intro handle raw found
    rcases trace.coverage handle raw found with old | ⟨member, _⟩
    · obtain ⟨ci, reading⟩ := environment_read_lookup source.reading old
      exact ⟨ci, reading.mono growth⟩
    · obtain ⟨ci, reading⟩ := readings raw member
      exact ⟨ci, reading.mono growth⟩
  have keys : ∀ handle raw, lookupDecl after handle = ok (some raw) → raw.name = handle := by
    intro handle raw found
    rcases trace.coverage handle raw found with old | ⟨_, key⟩
    · exact source.lookup.keys handle raw old
    · exact key
  obtain ⟨image, imageRead, coherent⟩ := declaration_image_exists
    (by simpa only [trace.nameKeys] using source.lookup.nameStorage)
    source.lookup.nodeStorage source.lookup.levelStorage
    (trace.effect.lookup_valid source.lookup.declarations)
    (by simpa only [trace.displayNames] using source.lookup.displayStorage)
    (by simpa only [trace.nameKeys] using environment_read_name_bound source.reading)
    keys (by simpa only [CNameReads, trace.nameKeys] using source.lookup.names) readable
  have oldConstructor : ∀ handle raw parent np nf,
      lookupDecl after handle = ok (some raw) → raw.kind = .Constructor parent np nf →
      lookupDecl before handle = ok (some raw) := by
    intro handle raw parent np nf found kind
    rcases trace.coverage handle raw found with old | ⟨member, _⟩
    · exact old
    · obtain ⟨_, _, _, _, _, _, _, former⟩ := formers raw member
      rw [former] at kind
      cases kind
  have oldRecursor : ∀ handle raw np ni nm minors rules k parent,
      lookupDecl after handle = ok (some raw) → raw.kind = .Recursor np ni nm minors rules k parent →
      lookupDecl before handle = ok (some raw) := by
    intro handle raw np ni nm minors rules k parent found kind
    rcases trace.coverage handle raw found with old | ⟨member, _⟩
    · exact old
    · obtain ⟨_, _, _, _, _, _, _, former⟩ := formers raw member
      rw [former] at kind
      cases kind
  refine ⟨image, imageRead, coherent, ?_, ?_, ?_, ?_⟩
  · intro handle raw parent np nf found kind
    obtain ⟨p, ni, ctors, recursive, reflexive, nested, all, declared, pkind, member⟩ :=
      source.constructors handle raw parent np nf (oldConstructor _ _ _ _ _ found kind) kind
    exact ⟨p, ni, ctors, recursive, reflexive, nested, all, trace.retains _ _ declared, pkind, member⟩
  · intro handle raw np ni nm minors rules k parent found kind
    obtain ⟨p, ctors, recursive, reflexive, nested, all, declared, pkind⟩ :=
      source.recursors handle raw np ni nm minors rules k parent
        (oldRecursor _ _ _ _ _ _ _ _ _ found kind) kind
    exact ⟨p, ctors, recursive, reflexive, nested, all, trace.retains _ _ declared, pkind⟩
  · intro handle raw np ni nm minors rules k parent found kind rule member
    obtain ⟨ctor, ctorParams, declared, ckind⟩ :=
      source.rules handle raw np ni nm minors rules k parent
        (oldRecursor _ _ _ _ _ _ _ _ _ found kind) kind rule member
    exact ⟨ctor, ctorParams, trace.retains _ _ declared, ckind⟩
  · intro table member
    have tables : image.tables = projectionTables image.consts := by cases imageRead; rfl
    rw [tables] at member
    obtain ⟨ci, included, computed⟩ := List.mem_filterMap.mp member
    obtain ⟨handle, raw, found, reading⟩ := (imageRead.mem_iff ci).mp included
    have retained : lookupDecl before handle = ok (some raw) := by
      rcases trace.coverage handle raw found with old | ⟨fresh, _⟩
      · exact old
      · obtain ⟨np, ni, ctors, recursive, reflexive, nested, all, kind⟩ := formers raw fresh
        cases reading with
        | decl cv kindRead =>
          rw [kind] at kindRead
          cases kindRead with
          | inductiveK members ctorNames =>
            simp only [projectionTable] at computed
            split at computed <;> try contradiction
            next =>
              rename_i _ ctorName
              obtain ⟨ctor, ctorsEq⟩ := List.length_eq_one_iff.mp (by simpa using ctorNames.length_eq)
              have named : CNameReads after ctor ctorName := by
                rw [ctorsEq] at ctorNames
                cases ctorNames with | cons named _ => exact named
              split at computed <;> try contradiction
              next ctorCv cnp nf lookup =>
                have imageFound : image.find? ctorName = some (.ctorInfo ctorCv cnp nf) := lookup
                obtain ⟨cd, ctorFound, _⟩ := (imageRead.lookup_iff coherent named).mp imageFound
                rw [pending raw fresh _ _ _ _ _ _ _ kind ctor (by simp [ctorsEq])] at ctorFound
                cases Result.ok_injective ctorFound
    obtain ⟨original, sourceReading⟩ := environment_read_lookup source.reading retained
    have same := (sourceReading.mono growth).functional reading
    subst original
    have previousTable : projectionTable sourceImage.consts ci = some table := by
      apply projectionTable_of_constructor_lookup (computed := computed)
      intro nm cv np nf lookup
      have targetFound : image.find? nm = some (.ctorInfo cv np nf) := lookup
      obtain ⟨ctorHandle, ctorRaw, ctorFound, ctorRead⟩ :=
        (imageRead.mem_iff (.ctorInfo cv np nf)).mp (List.mem_of_find?_eq_some lookup)
      have ctorKind : ∃ parent params fields, ctorRaw.kind = .Constructor parent params fields := by
        cases ctorRead with
        | decl _ kindRead =>
          generalize rawKind : ctorRaw.kind = rawK at kindRead
          cases kindRead
          exact ⟨_, _, _, rfl⟩
      obtain ⟨parent, params, fields, kind⟩ := ctorKind
      have ctorOld := oldConstructor _ _ _ _ _ ctorFound kind
      have ctorName : CNameReads before ctorHandle nm := by
        have equal : (.ctorInfo cv np nf : ConLeche.ConstantInfo).name = nm := by
          simpa using List.find?_some lookup
        have named := ctorRead.name
        rw [coherent.keys _ _ ctorFound, equal] at named
        simpa only [CNameReads, trace.nameKeys] using named
      have readBack : DeclReads terms before ctorRaw (.ctorInfo cv np nf) := by
        obtain ⟨oldCi, oldRead⟩ := environment_read_lookup source.reading ctorOld
        have same := (oldRead.mono growth).functional ctorRead
        exact same ▸ oldRead
      exact (source.reading.lookup_iff source.lookup ctorName).mpr ⟨ctorRaw, ctorOld, readBack⟩
    have previousMember : table ∈ sourceImage.tables := by
      have previousTables : sourceImage.tables = projectionTables sourceImage.consts := by cases source.reading; rfl
      rw [previousTables]
      exact List.mem_filterMap.mpr ⟨ci, (source.reading.mem_iff ci).mpr
        ⟨handle, raw, retained, sourceReading⟩, previousTable⟩
    obtain ⟨id, d, np, ni, ctors, recursive, reflexive, nested, all, ctor, cd, nf,
      named, declared, kind, singleton, ctorDeclared, ctorKind, parameters, fields⟩ :=
      source.projections table previousMember
    exact ⟨id, d, np, ni, ctors, recursive, reflexive, nested, all, ctor, cd, nf,
      named.mono growth, trace.retains _ _ declared, kind, singleton,
      trace.retains _ _ ctorDeclared, ctorKind, parameters, fields⟩

end Kernel.Proof.Inductive
