import Proof.Reader.CursorEncoding
import Proof.Reader.FastDeclarationReads

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The loop consumes a nonempty ordered JSON array suffix, including its closing bracket, and resolves every source index. -/
theorem name_list_loop_source (before : parse.Input) (tables : RecordTables) :
    ∀ cursor names result out,
      parse.Input.name_list_loop cursor before names = ok (some result, out) →
      RecordTablesRead before tables → ∀ sources,
      List.Forall₂ (CNameReads before.env) names.val sources →
      ∃ chars js tail, CursorEncoding cursor out (chars ++ [']']) ∧
        JsonElements chars js ∧ js ≠ [] ∧
        List.Forall₂ (fun j n => j.nat >>= tables.names = some n) js tail ∧
        List.Forall₂ (CNameReads before.env) result.val (sources ++ tail) := by
  partial_induct parse.Input.name_list_loop
  intro loop ih cursor names result out h ht sources hs
  dsimp only at h
  obtain ⟨⟨number, c1⟩, hn, h⟩ := bind_eq_ok h
  cases number with
  | none => simp at h
  | some index =>
    try simp only [bind_ok] at h
    obtain ⟨found, hf, h⟩ := bind_eq_ok h
    cases found with
    | none => simp at h
    | some id =>
      try simp only [bind_ok] at h
      obtain ⟨names', hp, h⟩ := bind_eq_ok h
      simp only [lift, Array.to_slice, Array.make, bind_ok] at h
      obtain ⟨⟨close, c2⟩, hc, h⟩ := bind_eq_ok h
      obtain ⟨text, he, hj, hv⟩ := natural_encoding hn
      obtain ⟨source, hsource, hr⟩ := name_next_reads ht hf
      have hs' := name_readings_push hs hp hr
      have hresolve : (RecordJson.number text).nat >>= tables.names = some source := by
        rw [hv]
        exact hsource
      cases close with
      | some unit =>
        cases unit
        simp only [core.option.Option.is_some, ↓reduceIte] at h
        have heq := Result.ok_injective h
        obtain ⟨rfl, rfl⟩ := (show result = names' ∧ out = c2 from by simpa using heq.symm)
        refine ⟨text.toList, [.number text], [source], ?_, .one hj, by simp,
          .cons hresolve .nil, hs'⟩
        exact he.trans (literal_encoding (h := hc) (chars := [']']) (by rfl))
      | none =>
        simp only [core.option.Option.is_some, ↓reduceIte, lift, Array.to_slice,
          Array.make, bind_ok] at h
        obtain ⟨⟨comma, c3⟩, hcomma, h⟩ := bind_eq_ok h
        cases comma with
        | none => simp at h
        | some unit =>
          cases unit
          obtain ⟨chars, js, tail, henc, hjson, hne, hres, hread⟩ :=
            ih c3 names' result out h ht (sources ++ [source]) hs'
          have hc2 : c2 = c1 := (literal_result hc).2
          subst c2
          have hsep := literal_encoding (h := hcomma) (chars := [',']) (by rfl)
          refine ⟨text.toList ++ [','] ++ chars, .number text :: js, source :: tail,
            ?_, .cons hj hjson hne, by simp, .cons hresolve hres, ?_⟩
          · simpa only [List.append_assoc] using (he.trans hsep).trans henc
          · simpa only [List.append_assoc, List.singleton_append] using hread

/-- A successful fast name list has an exact JSON array spelling and resolves its complete ordered source list. The opening bracket belongs to its caller. -/
theorem name_list_source {before : parse.Input} {tables : RecordTables} {cursor result out}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.name_list before cursor = ok (some result, out)) :
    ∃ chars js sources, CursorEncoding cursor out (chars ++ [']']) ∧
      JsonElements chars js ∧
      List.Forall₂ (fun j n => j.nat >>= tables.names = some n) js sources ∧
      List.Forall₂ (CNameReads before.env) result.val sources := by
  unfold parse.Input.name_list at h
  simp only [lift, Array.to_slice, Array.make, bind_ok] at h
  obtain ⟨⟨close, next⟩, hc, h⟩ := bind_eq_ok h
  cases close with
  | some unit =>
    cases unit
    simp only [core.option.Option.is_some, ↓reduceIte] at h
    have he := Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := (show result = alloc.vec.Vec.new U32 ∧ out = next from by simpa using he.symm)
    exact ⟨[], [], [], literal_encoding (h := hc) (chars := [']']) (by rfl),
      .nil (by simp [JsonSpace]), .nil, .nil⟩
  | none =>
    simp only [core.option.Option.is_some, ↓reduceIte] at h
    have he : next = cursor := (literal_result hc).2
    subst next
    obtain ⟨chars, js, sources, he, hj, _, hr, hs⟩ :=
      name_list_loop_source before tables cursor (alloc.vec.Vec.new _) result out h ht [] .nil
    exact ⟨chars, js, sources, he, hj, hr, by simpa only [List.nil_append] using hs⟩

end
end Kernel.Proof.Reader
