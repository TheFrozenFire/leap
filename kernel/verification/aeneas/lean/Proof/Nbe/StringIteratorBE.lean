import Proof.Nbe.NeedsBE
import Proof.Reader.NameStrings

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- UTF-8 decoding agrees with the structural byte-slice reading. -/
theorem stringOfStr_of_read {s : Str} {text : String} (h : Spec.StrReads s text) :
    StdModel.stringOfStr s = ok text := by
  unfold StdModel.stringOfStr
  change (match String.fromUTF8? (Spec.strBytes s) with
    | some text => ok text | none => fail .panic) = ok text
  rw [h]

/-- Reverse iteration of a UTF-8 encoding enumerates its scalar characters. -/
theorem revChars_of_read (cs : List Char) : ∀ s : Str, Spec.StrReads s (String.ofList cs) →
    RevCharsRead ⟨⟨⟨s, 0⟩⟩⟩ cs.reverse := by
  induction cs using List.reverseRecOn with
  | nil =>
    intro s hs
    have hsize : s.val.length = 0 := by
      have h := congrArg ByteArray.size (Reader.strReads_iff_bytes.mp hs)
      simpa [Spec.strBytes, ByteArray.size] using h
    apply RevCharsRead.nil (it' := ⟨⟨⟨s, 0⟩⟩⟩)
    simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar.next_back, hsize]
  | append_singleton cs c ih =>
    intro s hs
    have hsize : s.val.length = (String.ofList cs).utf8ByteSize + c.utf8Size := by
      have h := congrArg ByteArray.size (Reader.strReads_iff_bytes.mp hs)
      have hlen : (Spec.strBytes s).size = s.val.length := by simp [Spec.strBytes, ByteArray.size]
      have hsingle : (String.ofList [c]).utf8ByteSize = c.utf8Size := String.utf8ByteSize_singleton
      rwa [hlen, String.size_toByteArray, String.ofList_append, String.utf8ByteSize_append, hsingle] at h
    have hpos : 0 < s.val.length := by have := c.utf8Size_pos; omega
    let prebytes : Str := .from (s.val.take (s.val.length - c.utf8Size)) (by have := s.property; simp; omega)
    have hprebytes : Spec.StrReads prebytes (String.ofList cs) := by
      apply Reader.strReads_iff_bytes.mpr
      have hx := Reader.strBytes_slice s 0 (s.val.length - c.utf8Size) (by omega)
      simp only [List.drop_zero] at hx
      change Spec.strBytes prebytes = _ at hx
      rw [hx, Reader.strReads_iff_bytes.mp hs, String.ofList_append,
        String.toByteArray_append]
      apply ByteArray.extract_append_eq_left
      rw [hsize, Nat.add_sub_cancel, ← String.size_toByteArray, String.toByteArray_ofList]
    have hdecode : StdModel.stringOfStr (.from (s.val.drop 0) (by have := s.property; simp_all)) =
        ok (String.ofList (cs ++ [c])) := by
      apply stringOfStr_of_read
      simpa only [Spec.StrReads, Spec.strBytes, Slice.from_val, List.drop_zero] using hs
    simp only [List.drop_zero] at hdecode
    have hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar ⟨⟨⟨s, 0⟩⟩⟩ =
        ok (some c, ⟨⟨⟨prebytes, 0⟩⟩⟩) := by
      simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
          core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar.next_back,
        hpos, List.drop_zero] 
      rw [hdecode]
      simp [prebytes]
    simpa using RevCharsRead.cons hnext (ih prebytes hprebytes)

/-- The initialized reverse iterator reads the string's Unicode scalar sequence. -/
theorem NeedsBE.stringIterator_spec : NeedsBE.StringIteratorSpec := by
  intro text str string chars iter hstring hstr hchars hrev
  cases Result.ok_injective hstring
  have hread := Reader.str_of_string_reads hstr
  cases Result.ok_injective hchars
  cases Result.ok_injective hrev
  simpa using revChars_of_read (alloc.sync.Arc.deref text).toList str (by simpa using hread)

end Kernel.Proof.Nbe
