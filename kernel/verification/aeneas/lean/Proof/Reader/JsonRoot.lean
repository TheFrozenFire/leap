import Proof.Reader.JsonAssembly

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Root assembly turns a successful value-parser refinement into complete line soundness. -/
theorem json_root_assembly {doc after : json.Document} {text : Str} {line : String} {root : json.Value}
    (htext : StrReads text line) (hnewline : 10#u8 ∉ text.val)
    (hvalue : ∀ (bytes : Slice U8), bytes.val = text.val → bytes.val.length < U32.max →
      JsonValueContract text bytes json.Document.value)
    (h : json.Document.parse doc text = ok (.Ok root,after)) :
    root.text = text ∧ root.doc = after ∧ ∃ j, JsonValueReads root j ∧ JsonText line.toList j := by
  unfold json.Document.parse at h
  simp only [alloc.vec.Vec.clear, bind_ok, core.str.Str.as_bytes, lift] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  · rename_i hsmall
    have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
      have hm : core.num.U32.MAX.val = U32.max := by
        simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits_eq]
      have hb : core.num.U32.MAX.val ≤ Usize.max := by
        rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
      scalar_tac
    have hsize : text.val.length < U32.max := by scalar_tac
    obtain ⟨⟨r,parsed,cursor⟩, hv, h⟩ := bind_eq_ok h
    dsimp! only at h
    cases r with
    | Err e => simp at h
    | Ok id =>
      obtain ⟨stop, hw, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      · rename_i hfinished
        cases Result.ok_injective h
        refine ⟨rfl,rfl,?_⟩
        have hend : stop.val = text.val.length := by scalar_tac
        obtain ⟨_, hc, _, _, _, _, j, hj, cs, hspan, hgrammar⟩ :=
          hvalue text rfl hsize _ 0#usize 0#usize id after cursor hv
            (by simp [JsonBudget]) (by simp)
        obtain ⟨hl, hr, ws, hws, hwgrammar⟩ := json_whitespace_span hw hc hnewline
        refine ⟨j,hj,?_⟩
        have hencoding : text.val = jsonUtf8 (cs ++ ws) := by
          have hspan' : text.val.take cursor.val = jsonUtf8 cs := by
            simpa only [List.slice, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero] using hspan
          have hws' : text.val.drop cursor.val = jsonUtf8 ws := by
            simpa only [List.slice, hend, ← List.length_drop, List.take_length] using hws
          rw [jsonUtf8_append, ← hspan', ← hws', List.take_append_drop]
        have he := jsonUtf8_injective ((strReads_utf8 htext).symm.trans hencoding)
        rw [he]
        exact json_text_append hgrammar hwgrammar

end

end Kernel.Proof.Reader
