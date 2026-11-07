import Proof.Terms.Reading
import Proof.Levels.Arena
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem suffix_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

theorem same_indices_loop_sound (a b : Slice U32) (hlen : a.val.length = b.val.length) :
    ∀ i, verified_node_eq.same_indices_loop a b i = ok (.inr ()) →
      a.val.drop i.val = b.val.drop i.val := by
  partial_induct verified_node_eq.same_indices_loop
  intro f ih i h
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    split at h
    · simp at h
    · next heq =>
      have he : x = y := by scalar_tac
      subst y
      obtain ⟨next, hs, h⟩ := bind_eq_ok h
      have hn := UScalar.add_equiv i 1#usize
      rw [hs] at hn
      simp only [Result.match.ok] at hn
      rw [suffix_get (slice_index hx), suffix_get (slice_index hy)]
      congr 1
      simpa [hn.2.1] using ih next h
  · have hi : a.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi, List.drop_eq_nil_iff.mpr (show b.val.length ≤ i.val by omega)]

theorem same_indices_sound {a b : Slice U32}
    (h : verified_node_eq.same_indices a b = ok true) : a.val = b.val := by
  unfold verified_node_eq.same_indices at h
  dsimp only at h
  split at h
  · simp at h
  · next hlen =>
    have hl : a.val.length = b.val.length := by scalar_tac
    obtain ⟨out, ho, h⟩ := bind_eq_ok h
    cases out with
    | inl u => simp at h
    | inr u =>
      cases u
      simpa using same_indices_loop_sound a b hl 0#usize ho

theorem universe_args_slice {us s}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = ok s) : s.val = universeIds us := by
  cases us <;>
    simp_all [expr_ast.universe_args.UniverseArgs.as_slice, universeIds,
      lift, alloc.vec.Vec.as_slice, Array.to_slice] <;>
    subst s <;> rfl

private theorem as_str_bytes {s : String} {raw : Str}
    (h : alloc.string.String.as_str s = ok raw) :
    raw.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList := by
  unfold alloc.string.String.as_str StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [List.map_map, Function.comp_def]
  · simp_all

private theorem byte_list_loop (bytes : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · next hi =>
    rw [byte_list_loop bytes (i + 1)]
    have hd : bytes.data.toList.drop i = bytes.get! i :: bytes.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < bytes.data.toList.length by simpa using hi)]
      simp [ByteArray.get!, hi]
    simp [List.reverse_cons, List.append_assoc, hd]
  · next hi =>
    have he : bytes.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)
    simp [he]
termination_by bytes.size - i

private theorem byte_list_eq (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  simpa [ByteArray.toList] using byte_list_loop bytes 0 []

private theorem as_str_injective {a b : String} {x y : Str}
    (ha : alloc.string.String.as_str a = ok x)
    (hb : alloc.string.String.as_str b = ok y) (he : x = y) : a = b := by
  have hh := (as_str_bytes ha).symm.trans (he ▸ as_str_bytes hb)
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa only [byte_list_eq] using hh)))

/-- Equality checks compare immediate syntax, including universe argument contents. -/
theorem same_node_reads {t e locals a b x} (hr : NodeReads t e locals a x)
    (h : verified_node_eq.same a b = ok true) : NodeReads t e locals b x := by
  cases hr <;> cases b <;>
    simp [verified_node_eq.same, lift, core.cmp.impls.PartialEqU32.eq,
      Aeneas.Std.bind_assoc] at h
  all_goals try { subst_vars; constructor <;> assumption }
  all_goals repeat' (split at h <;> simp_all)
  all_goals try { subst_vars; constructor <;> assumption }
  · obtain ⟨xs, hx, h⟩ := bind_eq_ok h
    obtain ⟨ys, hy, h⟩ := bind_eq_ok h
    have he := same_indices_sound h
    have hu := (universe_args_slice hx).symm.trans (he.trans (universe_args_slice hy))
    constructor
    · assumption
    · rwa [← hu]
  · obtain ⟨xs, hx, h⟩ := bind_eq_ok h
    obtain ⟨ys, hy, h⟩ := bind_eq_ok h
    simp only [Str.Insts.CoreCmpPartialEqStr.eq] at h
    have he : xs = ys := by simpa using h
    rw [as_str_injective hx hy he]
    exact .str

/-- A validated hint can transfer the requested reading to the stored candidate in either comparison direction. -/
theorem same_node_reads_left {t e locals a b x} (hr : NodeReads t e locals b x)
    (h : verified_node_eq.same a b = ok true) : NodeReads t e locals a x := by
  cases hr <;> cases a <;>
    simp [verified_node_eq.same, lift, core.cmp.impls.PartialEqU32.eq,
      Aeneas.Std.bind_assoc] at h
  all_goals try { subst_vars; constructor <;> assumption }
  all_goals repeat' (split at h <;> simp_all)
  all_goals try { subst_vars; constructor <;> assumption }
  all_goals try (solve | (constructor <;> simp_all [NatReads]))
  · obtain ⟨xs, hx, h⟩ := bind_eq_ok h
    obtain ⟨ys, hy, h⟩ := bind_eq_ok h
    have he := same_indices_sound h
    have hu := (universe_args_slice hy).symm.trans (he.symm.trans (universe_args_slice hx))
    constructor
    · assumption
    · rwa [← hu]
  · obtain ⟨xs, hx, h⟩ := bind_eq_ok h
    obtain ⟨ys, hy, h⟩ := bind_eq_ok h
    simp only [Str.Insts.CoreCmpPartialEqStr.eq] at h
    have he : xs = ys := by simpa using h
    rw [← as_str_injective hx hy he]
    exact .str

end Kernel.Proof.Terms
