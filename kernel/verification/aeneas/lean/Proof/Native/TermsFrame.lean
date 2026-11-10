import Proof.Native.TermsFrameKinds

open Aeneas Aeneas.Std Result Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Native

set_option maxHeartbeats 500000
set_option maxRecDepth 20000

open Lean Elab Tactic Meta in
/-- Recognize an elementary package operation, leaving generated control flow exposed. -/
elab "guard_native_atomic " h:ident : tactic => withMainContext do
  let lhs := (← inferType (mkFVar (← getFVarId h))).getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do
    throwError "expected a bind"
  let call := lhs.getAppArgs[lhs.getAppArgs.size - 2]!
  unless call.getAppFn.isConst do throwError "expected an operation"
  if call.isAppOf ``ite || call.isAppOf ``dite || (← isMatcherApp call) then
    throwError "control flow"

open Lean Elab Tactic Meta in
/-- Replay one source-readable declaration comparison. -/
elab "frame_comparison " h:ident : tactic => withMainContext do
  let lhs := (← inferType (mkFVar (← getFVarId h))).getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do
    throwError "expected a bind"
  let call := lhs.getAppArgs[lhs.getAppArgs.size - 2]!
  if call.isAppOf ``native.Match.expr then
    evalTactic (← `(tactic|
      (have step := bind_eq_ok $h
       clear $h
       obtain ⟨⟨yes, mid⟩, equation, $h⟩ := step
       obtain ⟨ci, hr⟩ := $(mkIdent `declarationSyntax) _ (by first | rfl | assumption)
       obtain ⟨cv, $(mkIdent `kind)⟩ := hr
       obtain ⟨$(mkIdent `hm), replay⟩ := match_expr_terms $(mkIdent `sourceNodes) $(mkIdent `targetNodes) $(mkIdent `sourceLevels) $(mkIdent `targetLevels) $(mkIdent `nodes) $(mkIdent `levels) cv.type _ _ _ equation rfl
       rw [replay]
       cases yes <;> frame_reduce $h)))
  else if call.isAppOf ``native.Match.kind then
    evalTactic (← `(tactic|
      (have step := bind_eq_ok $h
       clear $h
       obtain ⟨⟨yes, mid⟩, equation, $h⟩ := step
       rw [match_kind_terms $(mkIdent `sourceNodes) $(mkIdent `targetNodes) $(mkIdent `sourceLevels) $(mkIdent `targetLevels) $(mkIdent `nodes) $(mkIdent `levels) $(mkIdent `kind) equation $(mkIdent `hm)]
       cases yes <;> frame_reduce $h)))
  else throwError "expected declaration comparison"

/-- Binding distributes over generated branch computations. -/
private theorem frame_bind_ite {α β} (P : Prop) [Decidable P] (a b : Result α) (f : α → Result β) :
    (if P then a else b) >>= f = if P then a >>= f else b >>= f := by split <;> rfl

private noncomputable def sourceMatchesLoop := native.matches_loop

/-- Package traversal keeps every returning verdict when declaration syntax already exists in the source arena. -/
theorem matches_loop_terms {t t' : term.Terms}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels) :
    ∀ ret r e n root seen out,
      native.matches_loop ret r t' e n root seen = ok out →
      (∃ image, EnvironmentReads t e image) →
      sourceMatchesLoop ret r t e n root seen = ok out := by
  partial_induct native.matches_loop
  intro rec ih ret r e n root seen out call reading
  have sourceRead : ∀ n d, lookupDecl e n = ok (some d) → ∃ ci, DeclReads t e d ci :=
    fun n d found => environment_decl_read reading.choose_spec found
  unfold sourceMatchesLoop
  rw [native.matches_loop]
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, alloc.sync.Arc.deref, native.Match.name, frame_bind_ite] at call ⊢
  | frame_comparison call
  | (guard_cursor_call call alloc.vec.Vec.pop
     have step := bind_eq_ok call
     clear call
     obtain ⟨⟨item, rest⟩, popped, call⟩ := step
     rw [popped]
     simp only [bind_ok]
     cases item)
  | (guard_cursor_call call std.collections.hash.set.HashSet.insert
     have step := bind_eq_ok call
     clear call
     obtain ⟨⟨fresh, seen'⟩, inserted, call⟩ := step
     rw [inserted]
     simp only [bind_ok]
     cases fresh)
  | (guard_native_atomic call
     have step := bind_eq_ok call
     clear call
     obtain ⟨value, equation, call⟩ := step
     rw [equation]
     simp only [bind_ok]
     try (have _ : Bool := value; cases value)
     try
       have lookup : lookupDecl e _ = ok value := equation
       have declarationSyntax : ∀ d, value = some d → ∃ ci, DeclReads t e d ci :=
         fun d hd => sourceRead _ d (hd ▸ lookup)
     try (have _ : Option _ := value; cases value))
  | (split at call <;> simp_all only [↓reduceIte, bind_ok, Bool.false_eq_true])
  all_goals try contradiction
  all_goals first
  | exact ih _ _ _ _ _ _ _ call reading
  | exact call
  | (cases Result.ok_injective call; rfl)
  | (cases Result.ok_injective call; rfl)


/-- Matching an embedded package retains its verdict after appending term syntax. -/
theorem matches_terms {t t' : term.Terms} {r e n out}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (reading : ∃ image, EnvironmentReads t e image)
    (call : native.matches r t' e n = ok out) : native.matches r t e n = ok out := by
  unfold native.matches at call ⊢
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at call ⊢
  | (guard_native_atomic call
     have step := bind_eq_ok call
     clear call
     obtain ⟨value, equation, call⟩ := step
     first
     | (have replay := matches_loop_terms sourceNodes targetNodes sourceLevels targetLevels nodes levels _ _ _ _ _ _ _ equation reading
        unfold sourceMatchesLoop at replay
        rw [replay]
        cases value)
     | (rw [equation]; simp only [bind_ok]; try (have _ : Option _ := value; cases value)))
  | (split at call <;> simp_all only [↓reduceIte, bind_ok, Bool.false_eq_true])
  all_goals frame_reduce call
  all_goals cases Result.ok_injective call; rfl

private noncomputable def sourceAuthorizedLoop := native.authorized_loop

/-- Authorization replays both rejection and acceptance of each embedded reference in the valid source store. -/
theorem authorized_loop_terms {t t' : term.Terms} {e n}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (reading : ∃ image, EnvironmentReads t e image) : ∀ i out,
    native.authorized_loop t' e n i = ok out → sourceAuthorizedLoop t e n i = ok out := by
  partial_induct native.authorized_loop
  intro rec ih i out call
  unfold sourceAuthorizedLoop
  rw [native.authorized_loop]
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at call ⊢
  | (guard_native_atomic call
     have step := bind_eq_ok call
     clear call
     obtain ⟨value, equation, call⟩ := step
     first
     | (rw [matches_terms sourceNodes targetNodes sourceLevels targetLevels nodes levels reading equation]; simp only [bind_ok])
     | (rw [equation]; simp only [bind_ok]))
  | (split at call <;> simp_all only [↓reduceIte, bind_ok, Bool.false_eq_true])
  all_goals try simp_all only [↓reduceIte, Bool.false_eq_true, bind_ok]
  all_goals frame_reduce call
  all_goals first
  | exact ih _ _ call
  | (cases Result.ok_injective call; rfl)

/-- A readable declaration environment makes the native authorization gate stable under appended terms and levels. The unrestricted statement is characterized by `nativeTermsFrame_iff_no_authorization`. -/
theorem nativeTermsFrame : Inductive.Needs.NativeTermsFrame := by
  intro t t' e n reading sourceNodes targetNodes sourceLevels targetLevels nodes levels call
  exact authorized_loop_terms sourceNodes targetNodes sourceLevels targetLevels (arenaExtends_of_prefix nodes) (arenaExtends_of_prefix levels)
    reading 0#usize true call

end Kernel.Proof.Native
