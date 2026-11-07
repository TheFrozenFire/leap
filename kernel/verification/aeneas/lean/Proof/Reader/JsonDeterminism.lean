module

public import Proof.Reader.Json

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A successful Boolean accessor identifies the stored Boolean item. -/
theorem as_bool_item {v : json.Value} {b : Bool}
    (h : json.Value.as_bool v = ok (.Ok b)) : json.Value.item v = ok (.Bool b) := by
  unfold json.Value.as_bool at h
  obtain ⟨item, hi, h⟩ := Shell.bind_eq_ok h
  cases item with
  | Bool value =>
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact h ▸ hi
  | _ =>
    obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
    simp at h

/-- A successful string accessor identifies a stored string span. -/
theorem as_str_item {v : json.Value} {cow : alloc.borrow.Cow Str String}
    (h : json.Value.as_str v = ok (.Ok cow)) :
    ∃ start stop escaped, json.Value.item v = ok (.String start stop escaped) := by
  unfold json.Value.as_str at h
  obtain ⟨item, hi, h⟩ := Shell.bind_eq_ok h
  cases item with
  | String start stop escaped => exact ⟨start, stop, escaped, hi⟩
  | _ =>
    simp only [json.decode] at h
    obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
    simp at h

/-- A borrowed or owned string has at most one decoded reading. -/
theorem cowStringReads_functional {cow a b} (ha : CowStringReads cow a)
    (hb : CowStringReads cow b) : a = b := by
  cases cow with
  | Borrowed bytes => exact StrReads.functional ha hb
  | Owned text => exact ha.symm.trans hb

private def itemKind : json.Item → Nat
  | .Null => 0
  | .Bool _ => 1
  | .Number _ _ => 2
  | .String _ _ _ => 3
  | .Array _ _ => 4
  | .Object _ _ => 5

private def valueKind : RecordJson → Nat
  | .null => 0
  | .bool _ => 1
  | .number _ => 2
  | .string _ => 3
  | .array _ => 4
  | .object _ => 5

private theorem reading_kind {v j} (h : JsonValueReads v j) :
    ∃ item, json.Value.item v = ok item ∧ itemKind item = valueKind j := by
  cases h with
  | null hi => exact ⟨_, hi, rfl⟩
  | bool hb => exact ⟨_, as_bool_item hb, rfl⟩
  | number hi _ _ => exact ⟨_, hi, rfl⟩
  | string hs _ =>
    obtain ⟨start, stop, escaped, hi⟩ := as_str_item hs
    exact ⟨_, hi, rfl⟩
  | array hi _ _ => exact ⟨_, hi, rfl⟩
  | object hi _ _ => exact ⟨_, hi, rfl⟩

private theorem reading_kind_eq {v a b} (ha : JsonValueReads v a)
    (hb : JsonValueReads v b) : valueKind a = valueKind b := by
  obtain ⟨x, hx, hxa⟩ := reading_kind ha
  obtain ⟨y, hy, hyb⟩ := reading_kind hb
  have he : x = y := by simpa [hx] using hy
  exact hxa.symm.trans (he ▸ hyb)

/-- The complete mathematical reading of a generated JSON value is unique, including every array element and object member in document order. -/
theorem jsonValueReads_functional {v a b} (ha : JsonValueReads v a)
    (hb : JsonValueReads v b) : a = b := by
  refine JsonValueReads.rec
    (motive_1 := fun v a _ => ∀ b, JsonValueReads v b → a = b)
    (motive_2 := fun v first js _ => ∀ ys, ys.length = js.length → JsonArrayReads v first ys → js = ys)
    (motive_3 := fun v first fs _ => ∀ gs, gs.length = fs.length → JsonObjectReads v first gs → fs = gs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha b hb
  · intro v hi b hb
    have hk := reading_kind_eq (.null hi) hb
    cases hb <;> simp_all [valueKind]
  · intro v value hi b hb
    have hk := reading_kind_eq (.bool hi) hb
    cases hb <;> simp_all [valueKind]
  · intro v start stop text hi ht hn b hb
    have hk := reading_kind_eq (.number hi ht hn) hb
    cases hb <;> simp_all [valueKind]
  · intro v cow text hi ht b hb
    have hk := reading_kind_eq (.string hi ht) hb
    cases hb <;> simp_all [valueKind]
    exact cowStringReads_functional ht (by assumption)
  · intro v first len js hi hl hr ih b hb
    have hk := reading_kind_eq (.array hi hl hr) hb
    cases hb <;> simp_all [valueKind]
    exact ih _ (by omega) (by assumption)
  · intro v first len fs hi hl hr ih b hb
    have hk := reading_kind_eq (.object hi hl hr) hb
    cases hb <;> simp_all [valueKind]
    exact ih _ (by omega) (by assumption)
  · intro v first ys hl hr
    cases hr <;> simp_all
  · intro v first id j js hlink hv hs ihv ihs ys hl hr
    cases hr <;> simp_all
    exact ⟨ihv _ (by assumption), ihs _ (by omega) (by assumption)⟩
  · intro v first ys hl hr
    cases hr <;> simp_all
  · intro v first key value k j fields hk hv hkey hvalue hs ihk ihv ihs ys hl hr
    cases hr <;> simp_all
    refine ⟨?_, ihv _ (by assumption), ihs _ (by omega) (by assumption)⟩
    have he := ihk _ (by assumption)
    simpa using he

end

end Kernel.Proof.Reader
