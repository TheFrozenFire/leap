import Proof.Native.PackageMatching
import Proof.Native.ReferenceLookup
import Proof.Native.Versions

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- A complete environment reading supplies a reading for every present raw
declaration, rather than merely preserving declarations already read. -/
theorem environment_declaration_readable {t e image}
    (hr : Spec.EnvironmentReads t e image) {n raw}
    (hd : Spec.lookupDecl e n = ok (some raw)) :
    ∃ ci, Spec.DeclReads t e raw ci := by
  cases hr with
  | image coverage slots =>
    obtain ⟨slot, _, hs⟩ := Spec.forall₂_mem_left slots
      (List.mem_range.mpr (coverage n raw hd))
    cases hs with
    | missing bound hnone =>
      have he : U32.ofNat n.val bound = n := by scalar_tac
      rw [he, hd] at hnone
      cases Result.ok_injective hnone
    | present bound hd' hr =>
      have he : U32.ofNat n.val bound = n := by scalar_tac
      rw [he, hd] at hd'
      cases Result.ok_injective hd'
      exact ⟨_, hr⟩

/-- Every generated declaration check equates its two complete semantic
readings at each common positional universe instantiation, up to hints.
Only the actual lookup invariant and reference name-interner injectivity
are needed beyond the two complete environment readings. -/
theorem DeclarationCheck.reading {t e r n out image pinned}
    (h : DeclarationCheck t e r n out)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (hp : ReferenceReads r pinned)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b) :
    ∃ nm a b, Spec.CNameReads r.input.env n nm ∧
      image.find? nm = some a ∧ pinned.find? nm = some b ∧ BoundReadingEq a b := by
  obtain ⟨actualId, actual, expected, memo, typed, _, _, _, he, ha, hmemo,
    hlen, _, _, hn, ht, hk⟩ := h
  obtain ⟨a, hA⟩ := environment_declaration_readable hr ha
  obtain ⟨b, hB, hname, hb, hkey⟩ := hp.lookup hi he
  have hkeyA := hw.keys actualId actual ha
  have hn' : native.Match.name (declarationMatcher t e r actual expected memo)
      actual.name expected.name = ok true := by simpa only [hkeyA, hkey] using hn
  have hnames : a.name = b.name := match_name_reads hA.name hb.name hn'
  refine ⟨b.name, a, b, hname, ?_, hB, ?_⟩
  · apply (hr.lookup_iff hw ?_).mpr ⟨actual, ha, hA⟩
    rw [← hnames, ← hkeyA]
    exact hA.name
  · exact matched_declaration_boundReading
      (m := declarationMatcher t e r actual expected memo)
      (by simp [declarationMatcher, alloc.vec.Vec.val, alloc.vec.Vec.deref])
      (by simp [declarationMatcher, alloc.vec.Vec.val, alloc.vec.Vec.deref]) hlen hmemo hmemo
      hw.names hi hn' ht hk hA hb

/-- The structural names of all checked package members, in the fixed
reference image's enumeration order. Selection depends on structural reading,
not on display strings or hash-map order. -/
noncomputable def packageNames (r : native.Reference) (pinned : Env) (ids : List U32) : List Name := by
  classical
  exact (pinned.consts.map ConstantInfo.name).filter
    (fun nm => decide (∃ n ∈ ids, Spec.CNameReads r.input.env n nm))

/-- A checked package reads as its fixed reference package up to renaming
of bound universe parameters and reducibility hints, for every checked member.
The accompanying coverage clause keeps every raw checked member represented
in the whole-package reading. -/
theorem CheckedPackage.reading {t e r ids image pinned}
    (h : CheckedPackage t e r ids)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (hp : ReferenceReads r pinned)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b) :
    PackageReading image pinned (packageNames r pinned ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames r pinned ids, Spec.CNameReads r.input.env n nm) := by
  classical
  constructor
  · intro nm hn
    have hs : ∃ n ∈ ids, Spec.CNameReads r.input.env n nm := by
      have := (List.mem_filter.mp hn).2
      exact of_decide_eq_true this
    obtain ⟨n, hn, hname⟩ := hs
    obtain ⟨out, hc, _⟩ := h n hn
    obtain ⟨nm', a, b, hname', ha, hb, he⟩ := hc.reading hr hw hp hi
    obtain rfl := hname.functional hname'
    exact ⟨a, b, ha, hb, he⟩
  · intro n hn
    obtain ⟨out, hc, _⟩ := h n hn
    obtain ⟨nm, a, b, hname, _, hb, _⟩ := hc.reading hr hw hp hi
    refine ⟨nm, List.mem_filter.mpr ⟨?_, ?_⟩, hname⟩
    · exact List.mem_map.mpr ⟨b, List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb⟩
    · exact decide_eq_true (show ∃ n ∈ ids, Spec.CNameReads r.input.env n nm from ⟨n, hn, hname⟩)

/-- A successful generated match reads every declaration of a closed defining
package as the same fixed reference package, up to bound universe names and
reducibility hints. The root is selected by the matcher's concrete display
lookup; no rendering law is inferred from name-interner coherence. -/
theorem matches_package_reading {t e r handle image pinned}
    (h : native.matches r t e handle = ok true)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (hp : ReferenceReads r pinned)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b) :
    ∃ text root ids,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
        (UScalar.cast .Usize handle) = ok text ∧
      r.input.env.name_map.contents.lookup text = some root ∧ root ∈ ids ∧
      CheckedPackage t e r ids ∧ PackageReading image pinned (packageNames r pinned ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames r pinned ids, Spec.CNameReads r.input.env n nm) := by
  obtain ⟨text, root, ids, htext, hroot, hm, hc⟩ := matches_checked_package h
  obtain ⟨hpkg, hnames⟩ := hc.reading hr hw hp hi
  exact ⟨text, root, ids, htext, hroot, hm, hc, hpkg, hnames⟩

/-- Successful authorization reads a whole closed package from the exact
embedded bytes of one of the three releases. The fixed loader's complete
reading is supplied by `VersionReading`; its structural name uniqueness is
the reader invariant, separate from semantic model construction. -/
theorem authorized_package_reading {t e handle image}
    (h : native.authorized t e handle = ok true)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (pins : ∀ version, VersionReading version)
    (hi : ∀ version a b nm, Spec.CNameReads (pins version).reference.input.env a nm →
      Spec.CNameReads (pins version).reference.input.env b nm → a = b) :
    ∃ version text root ids,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
        (UScalar.cast .Usize handle) = ok text ∧
      (pins version).reference.input.env.name_map.contents.lookup text = some root ∧ root ∈ ids ∧
      CheckedPackage t e (pins version).reference ids ∧
      PackageReading image (pins version).image (packageNames (pins version).reference (pins version).image ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames (pins version).reference (pins version).image ids,
        Spec.CNameReads (pins version).reference.input.env n nm) := by
  obtain ⟨version, reference, hl, hm⟩ := authorized_version h
  have he := Result.ok_injective (hl.symm.trans (pins version).loaded)
  subst reference
  obtain ⟨text, root, ids, ht, hr, hm, hc, hp, hn⟩ :=
    matches_package_reading hm hr hw (pins version).reads (hi version)
  exact ⟨version, text, root, ids, ht, hr, hm, hc, hp, hn⟩

end Kernel.Proof.Native
