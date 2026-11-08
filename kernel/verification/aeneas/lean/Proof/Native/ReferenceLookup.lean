import Proof.Native.PinnedReading

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- A successful finite-map lookup names an actual stored entry. -/
theorem finite_lookup_mem {K V : Type} {m : Model.FiniteMap K V} {k v}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  classical
  unfold Model.FiniteMap.lookup at h
  cases hf : m.entries.find? (fun p => decide (p.1 = k)) with
  | none => simp [hf] at h
  | some p =>
    have hk : p.1 = k := by simpa using List.find?_some hf
    have hv : p.2 = v := by simpa [hf] using h
    simpa only [← hk, ← hv, Prod.mk.eta] using List.mem_of_find?_eq_some hf

/-- Unique stored keys make every finite-map entry recoverable by lookup. -/
theorem finite_mem_lookup {K V : Type} {m : Model.FiniteMap K V} {k v}
    (h : (k, v) ∈ m.entries) : m.lookup k = some v := by
  classical
  have helper : ∀ (entries : List (K × V)), (entries.map Prod.fst).Nodup →
      (k, v) ∈ entries →
      (entries.find? (fun p => decide (p.1 = k))).map Prod.snd = some v := by
    intro entries
    induction entries with
    | nil => simp
    | cons p tail ih =>
      intro hu hm
      simp only [List.map_cons, List.nodup_cons] at hu
      rcases List.mem_cons.mp hm with he | hm
      · subst p; simp
      · have hne : p.1 ≠ k := by
          intro he
          exact hu.1 (List.mem_map.mpr ⟨(k, v), hm, he.symm⟩)
        simpa [hne] using ih hu.2 hm
  exact helper m.entries m.unique h

/-- Reading a declaration retains the name of its full signature. -/
theorem declReads_signature_name {t e d ci} (h : Spec.DeclReads t e d ci) :
    Spec.CNameReads e d.name ci.name := h.name

/-- Every reference-map entry has its full source reading in the fixed image. -/
theorem ReferenceReads.entry {r : native.Reference} {image : Env}
    (h : ReferenceReads r image) {n d} (hd : r.declarations.contents.lookup n = some d) :
    ∃ ci ∈ image.consts, Spec.CNameReads r.input.env n ci.name ∧
      Spec.DeclReads r.input.t r.input.env d ci := by
  exact Spec.forall₂_mem_left h.declarations (finite_lookup_mem hd)

/-- A reference's structural name interner and complete reading make every
image name unique, independently of hash-map enumeration order. -/
theorem ReferenceReads.unique {r : native.Reference} {image : Env}
    (h : ReferenceReads r image)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b) :
    ∀ c ∈ image.consts, ∀ d ∈ image.consts, c.name = d.name → c = d := by
  intro c hc d hd he
  obtain ⟨⟨i, raw⟩, hir, hn, hr⟩ := Spec.forall₂_mem_right h.declarations hc
  obtain ⟨⟨j, raw'⟩, hjr, hn', hr'⟩ := Spec.forall₂_mem_right h.declarations hd
  obtain rfl := hi i j c.name hn (he ▸ hn')
  obtain rfl := Option.some.inj ((finite_mem_lookup hir).symm.trans (finite_mem_lookup hjr))
  exact hr.functional hr'

/-- Complete reference readings and structural name uniqueness identify the
reference's map lookup with the fixed image's name lookup. -/
theorem ReferenceReads.lookup {r : native.Reference} {image : Env}
    (h : ReferenceReads r image)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b)
    {n d} (hd : r.declarations.contents.lookup n = some d) :
    ∃ ci, image.find? ci.name = some ci ∧ Spec.CNameReads r.input.env n ci.name ∧
      Spec.DeclReads r.input.t r.input.env d ci ∧ d.name = n := by
  obtain ⟨ci, hc, hn, hr⟩ := h.entry hd
  refine ⟨ci, Spec.find_constant_of_mem hc (fun c hc' => h.unique hi c hc' ci hc), hn, hr, ?_⟩
  exact hi d.name n ci.name hr.name hn

end Kernel.Proof.Native
