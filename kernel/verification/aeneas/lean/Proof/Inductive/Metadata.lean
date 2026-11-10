import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Reciprocal constructor-list, parent, index-count and rule-field facts, parameterized by declaration membership. This permits certification of a mutual package before it is installed. -/
def MetadataLinks (declared : U32 → env.Decl → Prop) (id : U32) (d : env.Decl) : Prop :=
  match d.kind with
  | .Inductive np _ ctors _ _ _ _ => ∀ ctor ∈ ctors.val,
      ∃ cd nf, declared ctor cd ∧ cd.kind = .Constructor id np nf
  | .Constructor parent np _ =>
      ∃ p ni ctors recursive reflexive nested all, declared parent p ∧
        p.kind = .Inductive np ni ctors recursive reflexive nested all ∧ id ∈ ctors.val
  | .Recursor np ni _ _ rules _ parent =>
      (∃ p ctors recursive reflexive nested all, declared parent p ∧
        p.kind = .Inductive np ni ctors recursive reflexive nested all) ∧
      ∀ rule ∈ rules.val, ∃ ctor ctorParams,
        declared rule.ctor ctor ∧ ctor.kind = .Constructor parent ctorParams rule.nfields
  | _ => True

/-- One installed declaration has reciprocal metadata links in its environment. -/
def MetadataGood (e : env.Environment) (id : U32) (d : env.Decl) : Prop :=
  MetadataLinks (fun n decl => lookupDecl e n = ok (some decl)) id d

/-- Every stored declaration has reciprocal package metadata in the same environment. -/
def MetadataInvariant (e : env.Environment) : Prop :=
  ∀ id d, lookupDecl e id = ok (some d) → MetadataGood e id d

/-- Local package certificates survive enlargement of their declaration membership relation. -/
theorem MetadataLinks.mono {before after : U32 → env.Decl → Prop} {id d}
    (growth : ∀ n decl, before n decl → after n decl)
    (h : MetadataLinks before id d) : MetadataLinks after id d := by
  unfold MetadataLinks at *
  cases hk : d.kind <;> simp only [hk] at h ⊢
  case Inductive np ni ctors recursive reflexive nested all =>
    intro ctor hc
    obtain ⟨cd, nf, hd, hk⟩ := h ctor hc
    exact ⟨cd, nf, growth _ _ hd, hk⟩
  case Constructor parent np nf =>
    obtain ⟨p, ni, ctors, recursive, reflexive, nested, all, hp, hk, hc⟩ := h
    exact ⟨p, ni, ctors, recursive, reflexive, nested, all, growth _ _ hp, hk, hc⟩
  case Recursor np ni nm minors rules k parent =>
    obtain ⟨⟨p, ctors, recursive, reflexive, nested, all, hp, hk⟩, hr⟩ := h
    refine ⟨⟨p, ctors, recursive, reflexive, nested, all, growth _ _ hp, hk⟩, ?_⟩
    intro rule hm
    obtain ⟨ctor, params, hc, hk⟩ := hr rule hm
    exact ⟨ctor, params, growth _ _ hc, hk⟩

/-- Metadata links survive any declaration-map extension, independently of the term arenas. -/
theorem MetadataGood.mono {before after id d}
    (growth : ∀ n decl, lookupDecl before n = ok (some decl) → lookupDecl after n = ok (some decl))
    (h : MetadataGood before id d) : MetadataGood after id d := MetadataLinks.mono growth h

/-- Old package metadata and the local certificates of newly installed declarations compose. No metadata of an old declaration is rechecked. -/
theorem metadata_extend {before after : env.Environment}
    (old : MetadataInvariant before)
    (growth : ∀ n decl, lookupDecl before n = ok (some decl) → lookupDecl after n = ok (some decl))
    (coverage : ∀ id d, lookupDecl after id = ok (some d) →
      lookupDecl before id = ok (some d) ∨ MetadataGood after id d) : MetadataInvariant after := by
  intro id d hd
  rcases coverage id d hd with hold | hnew
  · exact (old id d hold).mono growth
  · exact hnew

/-- A new declaration's local metadata certificate preserves all old metadata through generated `Environment.insert`. -/
theorem metadata_insert {before after : env.Environment} {d : env.Decl}
    (old : MetadataInvariant before)
    (inserted : env.Environment.insert before d = ok (.Ok (), after))
    (new : MetadataGood after d.name d) : MetadataInvariant after := by
  obtain ⟨absent, lookup, _, _⟩ := environment_insert_spec inserted
  apply metadata_extend old
  · intro n decl hd
    rw [lookup]
    split
    · next hn => rw [hn, absent] at hd; simp at hd
    · exact hd
  · intro id decl hd
    rw [lookup] at hd
    split at hd
    · next hn =>
      cases Result.ok_injective hd
      subst id
      exact .inr new
    · exact .inl hd

/-- All metadata links of a finite package resolve either in the original environment or within the package itself, with matching declaration names. This certificate contains no post-installation environment. -/
def PackageMetadata (before : env.Environment) (declarations : List env.Decl) : Prop :=
  ∀ d ∈ declarations, MetadataLinks
    (fun n decl => lookupDecl before n = ok (some decl) ∨ decl ∈ declarations ∧ decl.name = n)
    d.name d

/-- Successful generated insertions turn an independently certified finite package into reciprocal metadata in the complete installation environment. -/
theorem insertions_metadata {before after ds}
    (old : MetadataInvariant before) (trace : Insertions before after ds)
    (package : PackageMetadata before ds) : MetadataInvariant after := by
  apply metadata_extend old trace.retains
  intro id d hd
  rcases trace.coverage id d hd with hold | ⟨hm, hn⟩
  · exact .inl hold
  · right
    rw [← hn]
    apply (package d hm).mono
    intro n decl hdecl
    rcases hdecl with hold | ⟨hm, hn⟩
    · exact trace.retains _ _ hold
    · rw [← hn]
      exact trace.present decl hm

/-- Projection tables derived from declaration readings have the stored constructor's actual parent and arities when package metadata is reciprocal. -/
theorem metadata_projections {t e image} (metadata : MetadataInvariant e)
    (reading : EnvironmentReads t e image) (coherent : LookupCoherent t e image) :
    ∀ table ∈ image.tables, ∃ id d np ni ctors recursive reflexive nested all ctor cd nf,
      CNameReads e id table.structName ∧ lookupDecl e id = ok (some d) ∧
      d.kind = .Inductive np ni ctors recursive reflexive nested all ∧ ctors.val = [ctor] ∧
      lookupDecl e ctor = ok (some cd) ∧ cd.kind = .Constructor id np nf ∧
      table.numParams = np.val ∧ table.numFields = nf.val := by
  intro table ht
  have tables : image.tables = projectionTables image.consts := by cases reading; rfl
  rw [tables] at ht
  obtain ⟨ci, hci, ht⟩ := List.mem_filterMap.mp ht
  obtain ⟨id, d, hd, hr⟩ := (reading.mem_iff ci).mp hci
  cases hr with
  | decl hv hk =>
    generalize hkind : d.kind = kind at hk
    cases hk <;> simp only [projectionTable] at ht <;> try contradiction
    case inductiveK np ni ctors recursive reflexive nested all ns cs hn hc =>
      cases cs with
      | nil => simp at ht
      | cons cn tail =>
        cases tail with
        | cons next tail => cases tail <;> simp at ht
        | nil =>
          obtain ⟨ctor, hctors⟩ := List.length_eq_one_iff.mp (by simpa using hc.length_eq)
          have hcn : CNameReads e ctor cn := by
            rw [hctors] at hc
            cases hc with | cons h _ => exact h
          have hm := metadata id d hd
          simp only [MetadataGood, MetadataLinks, hkind] at hm
          obtain ⟨cd, nf, hcd, hcdkind⟩ := hm ctor (by simp [hctors])
          cases hfound : image.consts.find? (fun c => c.name == cn) with
          | none => simp [hfound] at ht
          | some ctorImage =>
            obtain ⟨jd, raw, hj, hjread⟩ := (reading.mem_iff ctorImage).mp (List.mem_of_find?_eq_some hfound)
            have hnm : ctorImage.name = cn := by simpa using List.find?_some hfound
            have hname := hjread.name
            rw [coherent.keys jd raw hj, hnm] at hname
            have he : jd = ctor := coherent.names jd ctor cn hname hcn
            subst jd
            have hdEq : raw = cd := Option.some.inj (Result.ok_injective (hj.symm.trans hcd))
            subst raw
            cases hjread with
            | decl cv hctor =>
              rw [hcdkind] at hctor
              cases hctor
              simp only [hfound] at ht
              cases Option.some.inj ht
              exact ⟨id, d, np, ni, ctors, recursive, reflexive, nested, all, ctor, cd, nf,
                by simpa [coherent.keys id d hd] using hv.nm,
                hd, hkind, hctors, hcd, hcdkind, rfl, rfl⟩

/-- All installer metadata obligations follow from reciprocal local metadata, a complete declaration reading and coherent keys and names. -/
theorem metadata_installer_fields {t e image} (metadata : MetadataInvariant e)
    (reading : EnvironmentReads t e image) (coherent : LookupCoherent t e image) :
    InstallerInvariant t e image where
  reading := reading
  lookup := coherent
  constructors id d parent np nf hd hk := by
    have h := metadata id d hd
    simpa only [MetadataGood, MetadataLinks, hk] using h
  recursors id d np ni nm minors rules k parent hd hk := by
    have h := metadata id d hd
    simp only [MetadataGood, MetadataLinks, hk] at h
    exact h.1
  rules id d np ni nm minors rules k parent hd hk := by
    have h := metadata id d hd
    simp only [MetadataGood, MetadataLinks, hk] at h
    exact h.2
  projections := metadata_projections metadata reading coherent

/-- A certified finite package installed by the actual insertion API establishes every metadata and projection obligation of the evaluator's installer invariant. -/
theorem insertions_installer_invariant {before after ds t image}
    (old : MetadataInvariant before) (trace : Insertions before after ds)
    (package : PackageMetadata before ds) (reading : EnvironmentReads t after image)
    (coherent : LookupCoherent t after image) : InstallerInvariant t after image :=
  metadata_installer_fields (insertions_metadata old trace package) reading coherent

end Kernel.Proof.Inductive
