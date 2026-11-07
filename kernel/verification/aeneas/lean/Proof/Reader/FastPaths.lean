import Proof.Reader.FastCursor

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

universe u

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536

/-- Collect the composite cursor and line-end contracts in generated fast paths. -/
macro "fast_cursor_step" h:ident : tactic => `(tactic|
  first
  | (guard_cursor_call $h parse.Input.name_list
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨values, next⟩, hr, $h⟩ := hsplit
     obtain ⟨hbytes, hcursor⟩ := name_list_beforeNewline (by assumption) hr)
  | (guard_cursor_call $h parse.Input.binder_fields
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨fields, next⟩, hr, $h⟩ := hsplit
     obtain ⟨hbytes, hcursor⟩ := binder_fields_beforeNewline (by assumption) hr)
  | (guard_cursor_call $h parse.Input.fast_line_loop
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨result, hr, $h⟩ := hsplit
     have hbound := fast_line_loop_beforeNewline _ _ _ _ _ _ _ _ _ _ _ _ _ hr (by assumption)
     rcases result with ⟨optional, state⟩ | ⟨next, levels⟩
     all_goals dsimp only [FastLineLoopBound] at hbound
     all_goals first
     | obtain ⟨hbytes, hcursor⟩ := hbound
     | simp only [hbound] at $h:ident)
  | (guard_cursor_call $h ingest.Exact.line_end
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨ending, hr, $h⟩ := hsplit
     cases ending <;> try (have hlength := exact_line_end (by assumption) hr))
  | cursor_step $h)

/-- Every successful generated declaration fast path returns exactly the first line's length. -/
theorem fastDeclarationLength : FastDeclarationLength := by
  intro input rest decl value theoremFlag len h
  have hstart : BeforeNewline ⟨rest, 0#usize⟩ := ⟨by simp, by simp⟩
  unfold parse.Input.fast_declaration at h
  simp only [ingest.Exact.new, bind_ok] at h
  repeat' (first
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h; done)
    | fast_cursor_step h)
  all_goals simp_all only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq]

/-- Every successful generated term or name fast path returns exactly the first line's length. -/
theorem fastLineLength : FastLineLength := by
  intro input rest len output h
  have hstart : BeforeNewline ⟨rest, 0#usize⟩ := ⟨by simp, by simp⟩
  unfold parse.Input.fast_line at h
  simp only [ingest.Exact.new, bind_ok] at h
  repeat' (first
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | fast_cursor_step h)
  all_goals simp_all only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq]

/-- Every successful call of the generated line consumer reports its first input line's length. -/
theorem lineConsumerLength : Spec.LineConsumerLength.{u} :=
  lineConsumerLength_of_fast_paths fastLineLength fastDeclarationLength

end

end Kernel.Proof.Reader
