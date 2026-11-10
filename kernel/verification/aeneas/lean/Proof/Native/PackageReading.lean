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
  have hnames : a.name = b.name := match_name_reads hw.nameStorage hp.nameStorage hA.name hb.name hn'
  refine ⟨b.name, a, b, hname, ?_, hB, ?_⟩
  · apply (hr.lookup_iff hw ?_).mpr ⟨actual, ha, hA⟩
    rw [← hnames, ← hkeyA]
    exact hA.name
  · exact matched_declaration_boundReading
      (m := declarationMatcher t e r actual expected memo)
      (by simp [declarationMatcher, alloc.vec.Vec.val, alloc.vec.Vec.deref])
      (by simp [declarationMatcher, alloc.vec.Vec.val, alloc.vec.Vec.deref]) hlen hmemo hmemo
      ⟨hw.levelStorage, hp.levelStorage, hw.nodeStorage, hp.nodeStorage⟩
      hw.nameStorage hp.nameStorage hw.names hi hn' ht hk hA hb

/-- A checked package reads as its fixed reference package up to renaming
of bound universe parameters and reducibility hints, for every checked member.
The accompanying coverage clause keeps every raw checked member represented
in the whole-package reading. -/
theorem CheckedPackage.reading {t e r ids image pinned}
    (h : CheckedPackage t e r ids)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (hp : ReferenceReads r pinned)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b)
    (groups : ReferenceGroups r pinned) :
    PackageReading image pinned (packageNames r pinned ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames r pinned ids, Spec.CNameReads r.input.env n nm) := by
  classical
  constructor
  · refine ⟨?_, ⟨t, e, r, ids, hr, hw, hp, hi, groups, h, rfl⟩⟩
    intro nm hn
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

/-- Every checked handle has a declaration in the loader's private map. -/
theorem CheckedPackage.reference_entry {t e r ids} (h : CheckedPackage t e r ids)
    {k} (hk : k ∈ ids) : ∃ raw, r.declarations.contents.lookup k = some raw := by
  obtain ⟨_, hc, _⟩ := h k hk
  obtain ⟨_, _, raw, _, _, _, _, _, he, _⟩ := hc
  exact ⟨raw, he⟩

/-- A checked handle's structural name is a member of the whole-package image. -/
theorem CheckedPackage.name_mem {t e r ids image} (h : CheckedPackage t e r ids)
    (hp : ReferenceReads r image) {k nm} (hk : k ∈ ids)
    (hn : Spec.CNameReads r.input.env k nm) : nm ∈ packageNames r image ids := by
  classical
  obtain ⟨raw, he⟩ := h.reference_entry hk
  obtain ⟨ci, hc, hname, _⟩ := hp.entry he
  obtain rfl := hn.functional hname
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ci, hc, rfl⟩,
    decide_eq_true ⟨k, hk, hn⟩⟩

/-- Group closure retains the named constructors of a checked inductive type. -/
theorem CheckedPackage.named_group {t e r ids image}
    (h : CheckedPackage t e r ids) (hp : ReferenceReads r image)
    {nm : Name} {constructors : List Name} (hn : nm ∈ packageNames r image ids)
    (hg : ∀ id, Spec.CNameReads r.input.env id nm →
      ∃ group, r.group.contents.lookup id = some group ∧
        ∀ name_ ∈ constructors, ∃ k ∈ group.val, Spec.CNameReads r.input.env k name_) :
    ∀ name_ ∈ constructors, name_ ∈ packageNames r image ids := by
  classical
  obtain ⟨id, hid, hname⟩ := of_decide_eq_true (List.mem_filter.mp hn).2
  obtain ⟨group, hf, hm⟩ := hg id hname
  obtain ⟨_, _, _, hclosed⟩ := h id hid
  intro name_ hn
  obtain ⟨k, hk, hname⟩ := hm name_ hn
  exact h.name_mem hp (hclosed group hf k hk) hname

/-- A retained inductive retains every source constructor of that family.
The proof uses the checked handle list and its actual loader-group closure. -/
theorem PackageReading.constructor_mem {actual source members}
    (package : PackageReading actual source members) {n cv caps}
    (member : n ∈ members) (found : source.find? n = some (.indInfo cv caps)) :
    ∀ ctor ∈ caps.ctors, ctor ∈ members := by
  obtain ⟨t, e, reference, ids, _, _, reads, _, groups, checked, rfl⟩ := package.closed
  exact checked.named_group reads member (groups n cv caps found)

/-- A successful generated match reads every declaration of a closed defining
package as the same fixed reference package, up to bound universe names and
reducibility hints. The root is selected by the matcher's concrete display
lookup; no rendering law is inferred from name-interner coherence. -/
theorem matches_package_reading {t e r handle image pinned}
    (h : native.matches r t e handle = ok true)
    (hr : Spec.EnvironmentReads t e image) (hw : Spec.LookupCoherent t e image)
    (hp : ReferenceReads r pinned)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b)
    (groups : ReferenceGroups r pinned) :
    ∃ text root ids,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
        (UScalar.cast .Usize handle) = ok text ∧
      Reader.displayLookup r.input.env text = ok (some root) ∧ root ∈ ids ∧
      CheckedPackage t e r ids ∧ PackageReading image pinned (packageNames r pinned ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames r pinned ids, Spec.CNameReads r.input.env n nm) := by
  obtain ⟨text, root, ids, htext, hroot, hm, hc⟩ := matches_checked_package h
  obtain ⟨hpkg, hnames⟩ := hc.reading hr hw hp hi groups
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
      Reader.displayLookup (pins version).reference.input.env text = ok (some root) ∧ root ∈ ids ∧
      CheckedPackage t e (pins version).reference ids ∧
      PackageReading image (pins version).image (packageNames (pins version).reference (pins version).image ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ packageNames (pins version).reference (pins version).image ids,
        Spec.CNameReads (pins version).reference.input.env n nm) := by
  obtain ⟨version, reference, hl, hm⟩ := authorized_version h
  have he := Result.ok_injective (hl.symm.trans (pins version).loaded)
  subst reference
  obtain ⟨text, root, ids, ht, hr, hm, hc, hp, hn⟩ :=
    matches_package_reading hm hr hw (pins version).reads (hi version) (pins version).groups
  exact ⟨version, text, root, ids, ht, hr, hm, hc, hp, hn⟩

end Kernel.Proof.Native
