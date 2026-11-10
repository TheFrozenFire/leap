import Proof.Spec.Storage
import Kernel.Model.StdSpec

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Levels

/-- An ordinary frozen vector represents its list of values. -/
theorem base_values_wf {α : Type} (values : alloc.vec.Vec α) :
    BaseWF { values, len := alloc.vec.Vec.len values, flat := none } := by
  constructor
  · simp [baseData]
  · trivial

/-- An empty base has a valid empty representation. -/
theorem base_new_wf {α : Type} {b : storage.Base α}
    (h : storage.Base.new α = ok b) : BaseWF b ∧ baseData b = [] := by
  simp only [storage.Base.new, Result.ok.injEq] at h
  subst b
  exact ⟨base_values_wf (alloc.vec.Vec.new α), rfl⟩

/-- Packing a trusted sequence preserves the representation when its supplied
length equals the sequence length. The loader supplies this premise. -/
theorem base_packed_wf {α : Type} {b : storage.Base α} (n : Usize)
    (pages : storage.packed.Pages α)
    (hl : n.val = (show List α from pages).length)
    (h : storage.Base.from_packed n pages = ok b) : BaseWF b := by
  simp only [storage.Base.from_packed, Result.ok.injEq] at h
  subst b
  constructor
  · change n.val = ((show List α from pages) ++ []).length
    exact hl.trans (congrArg List.length (List.append_nil (show List α from pages))).symm
  · exact ⟨rfl, hl⟩

private theorem slice_get_eq {α : Type} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i =
      ok s.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

/-- Packed lookup refines the frozen logical sequence. Ordinary bases have no
packed suffix. -/
theorem base_get_packed {α : Type} {b : storage.Base α} (hw : BaseWF b) (i : Usize) :
    storage.Base.get_packed b i =
      ok (match b.flat with
        | none => none
        | some flat => ((show List α from flat.pages) ++ flat.tail.val)[i.val]?) := by
  unfold storage.Base.get_packed
  cases hf : b.flat with
  | none => simp [core.option.Option.as_ref]
  | some f =>
    have hp := hw.layout
    simp only [hf] at hp
    simp only [core.option.Option.as_ref, bind_ok]
    split
    · next hge =>
      have hle : f.prefix_len.val ≤ i.val := by scalar_tac
      let j : Usize := ⟨BitVec.ofNat _ (i.val - f.prefix_len.val)⟩
      have hj : i - f.prefix_len = ok j := by
        change UScalar.sub i f.prefix_len = ok j
        simp [UScalar.sub, Nat.not_lt_of_ge hle, j]
      have hjv := UScalar.sub_equiv i f.prefix_len
      rw [hj] at hjv
      simp only [Result.match.ok] at hjv
      rw [hj]
      simp only [bind_ok, slice_get_eq, alloc.vec.Vec.deref]
      have he := List.getElem?_append_right (l₁ := (show List α from f.pages))
        (l₂ := f.tail.val) (i := i.val) (by simpa only [← hp.2] using hle)
      have hjval : j.val = i.val - (show List α from f.pages).length := by
        rw [← hp.2]
        omega
      simpa only [hjval, Slice.from_val] using congrArg (fun x : Option α => ok x) he.symm
    · next hlt =>
      have hi : i.val < (show List α from f.pages).length := by scalar_tac
      simp only [storage.packed.Pages.get]
      rw [List.getElem?_append_left hi]
      cases hv : (show List α from f.pages)[i.val]? with
      | some v => simp
      | none => have := List.getElem?_eq_none_iff.mp hv; omega

/-- Safe base lookup agrees with the logical list for every index. -/
@[simp] theorem base_get {α : Type} {b : storage.Base α} (hw : BaseWF b) (i : Usize) :
    storage.Base.get b i = ok (baseData b)[i.val]? := by
  unfold storage.Base.get
  simp only [alloc.vec.Vec.deref, slice_get_eq, bind_ok]
  cases hf : b.flat with
  | none =>
    simp only [baseData, hf]
    cases hv : b.values.val[i.val]? <;> simp [core.option.Option.is_none, hv]
  | some f =>
    have hp := hw.layout
    simp only [hf] at hp
    simp only [hp.1]
    simp only [core.option.Option.is_none]
    simpa [baseData, hf] using base_get_packed hw i

/-- Subtraction does not wrap for actual suffix indices. -/
theorem tail_index_no_wrap (i n : Usize) (hi : n.val ≤ i.val) :
    (core.num.Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) =
      (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Prefix probes wrap intentionally. The combined length bound makes their
wrapped indices larger than every occupied private-tail index. -/
theorem tail_index_misses_prefix (i n : Usize) (length : Nat)
    (hi : i.val < n.val) (hb : n.val + length ≤ Usize.max + 1) :
    length ≤ (core.num.Usize.wrapping_sub i n).val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [Nat.mod_eq_of_lt (show i.val + (UScalar.size .Usize - n.val) <
    UScalar.size .Usize by omega)]
  omega

/-- Base/private-tail lookup refines list concatenation. The bound excludes a
wrapped prefix probe aliasing the private suffix. -/
@[simp] theorem base_get_with_tail {α : Type} {b : storage.Base α}
    (hw : BaseWF b) (tail : Slice α) (i : Usize)
    (hb : (baseData b).length + tail.val.length ≤ Usize.max + 1) :
    storage.Base.get_with_tail b i tail = ok ((baseData b) ++ tail.val)[i.val]? := by
  have hl := hw.length
  unfold storage.Base.get_with_tail
  simp only [alloc.vec.Vec.deref, slice_get_eq, bind_ok]
  by_cases hi : i.val < b.len.val
  · have ht := tail_index_misses_prefix i b.len tail.val.length hi (by simpa [hw.length] using hb)
    simp only [lift, bind_ok]
    rw [List.getElem?_eq_none (show tail.val.length ≤ (core.num.Usize.wrapping_sub i b.len).val from ht)]
    have ha : ((baseData b) ++ tail.val)[i.val]? = (baseData b)[i.val]? :=
      List.getElem?_append_left (by omega)
    rw [ha]
    have hg := base_get hw i
    unfold storage.Base.get at hg
    simp only [alloc.vec.Vec.deref, slice_get_eq, bind_ok] at hg
    cases hv : b.values.val[i.val]? with
    | some v => simpa [hv] using hg
    | none =>
      cases hf : b.flat with
      | some f => simpa [core.option.Option.is_none, hf] using hg
      | none => simp [baseData, hf, hv, storage.Base.get_packed, core.option.Option.as_ref]
  · have hni : b.len.val ≤ i.val := by omega
    have ht := tail_index_no_wrap i b.len hni
    have ha : ((baseData b) ++ tail.val)[i.val]? = tail.val[i.val - b.len.val]? := by
      rw [List.getElem?_append_right (by omega), ← hw.length]
    rw [ha]
    have hv : b.values.val[i.val]? = none := by
      cases hf : b.flat with
      | none => apply List.getElem?_eq_none; simpa [baseData, hf] using (show (baseData b).length ≤ i.val by omega)
      | some f => have hp := hw.layout; simp only [hf] at hp; simp [hp.1]
    simp only [lift, bind_ok, ht]
    have hp : storage.Base.get_packed b i = ok none := by
      rw [base_get_packed hw i]
      cases hf : b.flat with
      | none => rfl
      | some f =>
        change ok ((show List α from f.pages) ++ f.tail.val)[i.val]? = ok none
        apply congrArg (fun x : Option α => ok x)
        apply List.getElem?_eq_none
        simpa only [baseData, hf] using (show (baseData b).length ≤ i.val by omega)
    cases tail.val[i.val - b.len.val]? <;> simp_all

/-- A progress specification for base lookup. -/
@[step] theorem base_get_spec {α : Type} {b : storage.Base α} (hw : BaseWF b) (i : Usize) :
    storage.Base.get b i ⦃ result => result = (baseData b)[i.val]? ⦄ := by
  rw [base_get hw i]
  simp [WP.spec_ok]

/-- A progress specification for base/private-tail lookup. -/
@[step] theorem base_get_with_tail_spec {α : Type} {b : storage.Base α}
    (hw : BaseWF b) (tail : Slice α) (i : Usize)
    (hb : (baseData b).length + tail.val.length ≤ Usize.max + 1) :
    storage.Base.get_with_tail b i tail
      ⦃ result => result = ((baseData b) ++ tail.val)[i.val]? ⦄ := by
  rw [base_get_with_tail hw tail i hb]
  simp [WP.spec_ok]

end Kernel.Proof.Levels
