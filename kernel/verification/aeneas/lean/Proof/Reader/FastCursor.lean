import Proof.Reader.Natural

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536

open Lean Elab Tactic Meta in
/-- Inspect the first call of a generated monadic computation without unfolding it. -/
elab "guard_cursor_call" h:ident fn:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId h))
  let args := ht.getAppArgs
  unless ht.getAppFn.isConstOf ``Eq && args.size == 3 do throwError "expected an equality"
  let lhs := args[1]!
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a bind"
  let args := lhs.getAppArgs
  let call := args[args.size - 2]!
  unless call.getAppFn.isConstOf (← realizeGlobalConstNoOverloadWithInfo fn) do
    throwError "different cursor call"

open Lean Elab Tactic Meta in
/-- Recognize a generated monadic bind without unfolding its computation. -/
elab "guard_cursor_bind" h:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId h))
  let args := ht.getAppArgs
  unless ht.getAppFn.isConstOf ``Eq && args.size == 3 do throwError "expected an equality"
  let lhs := args[1]!
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a bind"

/-- Normalize a generated cursor computation and collect its elementary cursor invariants. -/
macro "cursor_step" h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
  | (guard_cursor_call $h ingest.Exact.literal
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨matched, next⟩, hr, $h⟩ := hsplit
     have hbytes := (literal_result hr).1
     have hcursor := literal_beforeNewline (by assumption) (by decide) hr)
  | (guard_cursor_call $h ingest.Exact.natural
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨number, next⟩, hr, $h⟩ := hsplit
     obtain ⟨hbytes, hcursor⟩ := natural_beforeNewline (by assumption) hr)
  | (guard_cursor_call $h ingest.Exact.plain_string
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨text, next⟩, hr, $h⟩ := hsplit
     obtain ⟨hbytes, hcursor⟩ := plain_string_beforeNewline (by assumption) hr)
  | (guard_cursor_call $h ingest.Exact.binder_info
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨⟨matched, next⟩, hr, $h⟩ := hsplit
     obtain ⟨hbytes, hcursor⟩ := binder_info_beforeNewline (by assumption) hr)
  | split at $h:ident
  | (guard_cursor_bind $h
     have hsplit := bind_eq_ok $h
     clear $h
     obtain ⟨value, hr, $h⟩ := hsplit))

/-- Binder field probes preserve the source bytes and consume no newline. -/
theorem binder_fields_beforeNewline {input : parse.Input} {c : ingest.Exact}
    {fields : Option (U32 × U32)} {out : ingest.Exact}
    (hc : BeforeNewline c) (h : parse.Input.binder_fields input c = ok (fields, out)) :
    out.bytes = c.bytes ∧ BeforeNewline out := by
  unfold parse.Input.binder_fields at h
  repeat' cursor_step h
  all_goals
    cases Result.ok_injective h
    constructor
    · simp_all only
    · assumption

/-- The dense-name list loop preserves source bytes and its newline-free prefix. -/
theorem name_list_loop_beforeNewline (input : parse.Input) :
    ∀ c names values out,
      parse.Input.name_list_loop c input names = ok (values, out) →
      BeforeNewline c → out.bytes = c.bytes ∧ BeforeNewline out := by
  partial_induct parse.Input.name_list_loop
  intro f ih c names values out h hc
  dsimp only at h
  repeat' cursor_step h
  all_goals first
  | (have hr := ih _ _ _ _ h (by assumption)
     exact ⟨hr.1.trans (by simp_all only), hr.2⟩)
  | (cases Result.ok_injective h
     exact ⟨by simp_all only, by assumption⟩)

/-- A dense-name list probe preserves source bytes and consumes no newline. -/
theorem name_list_beforeNewline {input : parse.Input} {c : ingest.Exact}
    {values : Option (alloc.vec.Vec U32)} {out : ingest.Exact}
    (hc : BeforeNewline c) (h : parse.Input.name_list input c = ok (values, out)) :
    out.bytes = c.bytes ∧ BeforeNewline out := by
  unfold parse.Input.name_list at h
  repeat' cursor_step h
  all_goals first
  | (have hr := name_list_loop_beforeNewline input _ _ _ _ h (by assumption)
     exact ⟨hr.1.trans (by simp_all only), hr.2⟩)
  | (cases Result.ok_injective h
     exact ⟨by simp_all only, by assumption⟩)

/-- The universe-list loop either abandons the fast path or returns a bounded newline-free cursor over the same bytes. -/
def FastLineLoopBound (bytes : Slice U8) :
    ((Option Usize × parse.Input) ⊕ (ingest.Exact × alloc.vec.Vec U32)) → Prop
  | .inl result => result.1 = none
  | .inr result => result.1.bytes = bytes ∧ BeforeNewline result.1

/-- The generated constant fast path's universe-list loop consumes no newline. -/
theorem fast_line_loop_beforeNewline :
    ∀ input c tag constant us
      (a : Array U8 17#usize) (a1 : Array U8 7#usize) (a2 : Array U8 1#usize)
      (s s1 s2 s3 : Slice U8) result,
      parse.Input.fast_line_loop input c tag constant us a a1 a2 s s1 s2 s3 = ok result →
      BeforeNewline c → FastLineLoopBound c.bytes result := by
  partial_induct parse.Input.fast_line_loop
  intro f ih input c tag constant us a a1 a2 s s1 s2 s3 result h hc
  dsimp only at h
  repeat' cursor_step h
  all_goals first
  | (have hr := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h (by assumption)
     cases result with
     | inl result => exact hr
     | inr result => exact ⟨hr.1.trans (by simp_all only), hr.2⟩)
  | (cases Result.ok_injective h
     first
     | exact rfl
     | exact ⟨by simp_all only, by assumption⟩)

end

end Kernel.Proof.Reader
