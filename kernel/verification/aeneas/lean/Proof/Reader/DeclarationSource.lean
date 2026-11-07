import Proof.Reader.NameListSource
import Proof.Reader.FastPaths

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Every exact ASCII literal exposes the source characters of its byte spelling. -/
theorem literal_ascii_encoding {before after : ingest.Exact} {word : Slice U8} {unit : Unit}
    (ha : ∀ b ∈ word.val, b.val < 128)
    (h : ingest.Exact.literal before word = ok (some unit, after)) :
    CursorEncoding before after (word.val.map (fun b => Char.ofNat b.val)) :=
  literal_encoding (jsonUtf8_ascii word.val ha).symm (by cases unit; exact h)

/-- A successful end-of-line check returns the current cursor position. -/
theorem line_end_position {cursor : ingest.Exact} {len : Usize}
    (h : ingest.Exact.line_end cursor = ok (some len)) : len = cursor.at := by
  unfold ingest.Exact.line_end at h
  repeat' dependency_step h
  all_goals simpa using Result.ok_injective h |>.symm

macro "declaration_source_step" h:ident acc:ident : tactic => `(tactic|
  first
  | (guard_cursor_call $h ingest.Exact.literal
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨⟨found, cursor⟩, hr, $h⟩ := step
     cases found <;> first
     | (have he := (literal_result hr).2
        rw [he] at $h:ident)
     | (have henc := literal_ascii_encoding (h := hr) (by decide)
        replace $acc := CursorEncoding.trans $acc henc))
  | (guard_cursor_call $h ingest.Exact.natural
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨⟨found, cursor⟩, hr, $h⟩ := step
     cases found <;> first
     | (obtain ⟨text, henc, hjson, hnat⟩ := natural_encoding hr
        replace $acc := CursorEncoding.trans $acc henc)
     | skip)
  | (guard_cursor_call $h parse.Input.name_list
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨⟨found, cursor⟩, hr, $h⟩ := step
     cases found <;> first
     | (obtain ⟨chars, js, sources, henc, hjson, hresolve, hread⟩ := name_list_source (by assumption) hr
        replace $acc := CursorEncoding.trans $acc henc)
     | skip)
  | split at $h:ident
  | (guard_cursor_bind $h
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨value, hr, $h⟩ := step))

/-- The successful fast declaration cursor consumes a complete UTF-8 source span. -/
theorem fast_declaration_source {before : parse.Input} {tables : RecordTables}
    {rest decl value theoremFlag len}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.fast_declaration before rest = ok (some (decl, value, theoremFlag, len))) :
    ∃ chars, rest.val.take len.val = jsonUtf8 chars := by
  have consumed : CursorEncoding ⟨rest, 0#usize⟩ ⟨rest, 0#usize⟩ [] :=
    .refl _ (by simp)
  unfold parse.Input.fast_declaration at h
  simp only [ingest.Exact.new, bind_ok] at h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | declaration_source_step h consumed)
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective h)
    have hp := line_end_position (by assumption)
    subst len
    have he := consumed.encoding
    change rest.val.slice 0 _ = _ at he
    exact ⟨_, by simpa only [List.slice, Nat.sub_zero, List.drop_zero] using he⟩

end
end Kernel.Proof.Reader
