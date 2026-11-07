import Proof.Reader.JsonParser

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

private theorem byte_prefix {xs ys : List U8} (hb : ys.length ≤ xs.length)
    (h : List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok true) :
    xs.take ys.length = ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    cases xs with
    | nil => simp at hb
    | cons x xs =>
      simp only [List.zip_cons_cons, List.allM] at h
      obtain ⟨equal, he, h⟩ := bind_eq_ok h
      have heq : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl
      change core.cmp.PartialEqU8.eq x y = ok equal at he
      rw [heq] at he
      cases equal with
      | false =>
        change ok false = ok true at h
        cases Result.ok_injective h
      | true =>
        have hxy : x = y := of_decide_eq_true (Result.ok_injective he)
        have ht : List.allM (fun (a, b) => core.cmp.PartialEqU8.eq a b) (xs.zip ys) = ok true := h
        subst y
        exact congrArg (x :: ·) (ih (by simpa using hb) ht)

/-- A successful byte-prefix check matches every byte of its argument. -/
theorem json_starts_with {bytes word : Slice U8}
    (h : core.slice.Slice.starts_with core.cmp.PartialEqU8 bytes word = ok true) :
    word.val.length ≤ bytes.val.length ∧ bytes.val.take word.val.length = word.val := by
  unfold core.slice.Slice.starts_with at h
  split at h
  · rename_i hb
    exact ⟨hb, byte_prefix hb h⟩
  · simp at h

/-- Appending one document item preserves the links and stack and returns its precise arena index. -/
theorem json_push_result {doc out : json.Document} {item : json.Item} {index : U32}
    (hb : doc.items.val.length < U32.max)
    (h : json.Document.push doc item = ok (index, out)) :
    out.items.val = doc.items.val ++ [item] ∧ out.links = doc.links ∧
      out.stack = doc.stack ∧ index.val = doc.items.val.length := by
  unfold json.Document.push at h
  obtain ⟨items, hp, h⟩ := bind_eq_ok h
  have hs := alloc.vec.Vec.push_spec doc.items item (by
    rcases Usize.bounds_eq with hsize | hsize <;> rw [hsize] <;> scalar_tac)
  rw [hp] at hs
  simp only [spec_ok] at hs
  obtain ⟨last, hl, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  have hadd := UScalar.sub_equiv (alloc.vec.Vec.len items) 1#usize
  rw [hl] at hadd
  simp only [Result.match.ok] at hadd
  refine ⟨hs, rfl, rfl, ?_⟩
  have hlen : (alloc.vec.Vec.len items).val = doc.items.val.length + 1 := by simp [hs]
  scalar_tac

/-- A successful generated literal parser consumes exactly the literal and appends its item. -/
theorem json_literal_result {doc out : json.Document} {bytes word : Slice U8}
    {start stop : Usize} {item : json.Item} {index : U32}
    (hb : doc.items.val.length < U32.max)
    (h : json.Document.literal doc bytes start word item = ok (.Ok index, out, stop)) :
    start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      stop.val = start.val + word.val.length ∧
      bytes.val.slice start.val stop.val = word.val ∧
      out.items.val = doc.items.val ++ [item] ∧ out.links = doc.links ∧
      out.stack = doc.stack ∧ index.val = doc.items.val.length := by
  unfold json.Document.literal at h
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rename_i hstart
    simp only [bind_ok] at h
    obtain ⟨matched, hm, h⟩ := bind_eq_ok h
    cases matched with
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | true =>
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      obtain ⟨⟨id, doc'⟩, hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hw, he⟩ := json_starts_with hm
      have hadd := UScalar.add_equiv start (Slice.len word)
      rw [hn] at hadd
      simp only [Result.match.ok] at hadd
      have hs := json_push_result hb hp
      have hdrop : (bytes.drop start).val = bytes.val.drop start.val := by simp
      rw [hdrop, List.length_drop] at hw
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, hs⟩
      have heq : stop.val - start.val = word.val.length := by scalar_tac
      simpa only [hdrop, List.slice, heq] using he
  · simp at h

/-- Literal parsing installs the actual null or Boolean value, together with its exact declarative token. -/
theorem json_literal_reads {doc out : json.Document} {text : Str} {bytes word : Slice U8}
    {start stop : Usize} {item : json.Item} {index : U32} {j : RecordJson}
    (hb : doc.items.val.length < U32.max)
    (hi : (item = .Null ∧ j = .null) ∨ ∃ b, item = .Bool b ∧ j = .bool b)
    (hj : JsonAtom (word.val.map (fun b => Char.ofNat b.val)) j)
    (h : json.Document.literal doc bytes start word item = ok (.Ok index, out, stop)) :
    JsonValueReads ⟨text, out, index⟩ j ∧
      JsonAtom ((bytes.val.slice start.val stop.val).map (fun b => Char.ofNat b.val)) j := by
  obtain ⟨_, _, _, hspan, hitems, _, _, hindex⟩ := json_literal_result hb h
  have hitem : ItemAt ⟨text, out, index⟩ item := by
    simp [ItemAt, hitems, hindex]
  refine ⟨?_, hspan ▸ hj⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · exact .null (item_eq hitem)
  · exact .bool (as_bool_eq hitem)

end

end Kernel.Proof.Reader
