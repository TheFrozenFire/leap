import Proof.Reader.JsonClose

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

/-- A successfully parsed array is entered strictly below the generated nesting limit. -/
theorem json_array_depth {doc out : json.Document} {bytes : Slice U8}
    {cursor stop depth : Usize} {index : U32}
    (h : json.Document.array doc bytes cursor depth = ok (.Ok index,out,stop)) :
    depth.val < 128 := by
  conv at h => lhs; rw [json.Document.array.eq_def]
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  · rename_i hn
    have hm : json.MAX_DEPTH = 128#usize := by simp [json.MAX_DEPTH]
    rw [hm] at hn
    scalar_tac

/-- A successfully parsed object is entered strictly below the generated nesting limit. -/
theorem json_object_depth {doc out : json.Document} {bytes : Slice U8}
    {cursor stop depth : Usize} {index : U32}
    (h : json.Document.object doc bytes cursor depth = ok (.Ok index,out,stop)) :
    depth.val < 128 := by
  conv at h => lhs; rw [json.Document.object.eq_def]
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  · rename_i hn
    have hm : json.MAX_DEPTH = 128#usize := by simp [json.MAX_DEPTH]
    rw [hm] at hn
    scalar_tac

end

end Kernel.Proof.Reader
