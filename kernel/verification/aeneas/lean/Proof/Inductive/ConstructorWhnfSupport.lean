import Proof.Inductive.ConstructorState
import Proof.Nbe.SemanticLocalSupport
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-! # Local support of constructor-checking reductions

A checker reduction of an expression whose locals lie in `allowed` reads back
to an expression whose locals lie in `allowed`, when those locals are
value-free with types supported in `allowed`. Evaluation, weak-head reduction
and read-back reach only the locals their inputs reach (`Derives.locIn`,
`CodeReadback.localSupport`); installed declaration terms are frozen
(`StructuralWorldMatches.frozen_declaration`, from their `noLocals` readings);
and the frame's local types reach only earlier locals of their telescope
entries. -/

/-- The frame's value-free locals in `allowed`, whose telescope types are supported in `allowed`, carry types reaching only `allowed`. Each local type is evaluated from its telescope entry, which mentions only earlier locals. -/
theorem frameLocIn_of_context {W names Δ engine context} {allowed : List Nat}
    (frozen : DeclarationsFrozen W) (matching : FrameMatches W names Δ engine)
    (telescope : LocalContextReads engine.t engine.env engine.locals.val context)
    (nodes : ∀ (e : Std.U32) n, (arenaData engine.t.scope.nodes)[e.val]? = some n → W.node e = some n)
    (entries : ∀ i ∈ allowed, ∃ type, context[i]? = some ⟨type, none⟩ ∧ LocalSupport allowed type) :
    FrameLocIn W (· ∈ allowed) Δ := by
  have key : ∀ i l, i ∈ allowed → Δ.locals i = some l →
      HeadLocIn W (fun j => j ∈ allowed ∧ j < i) (.loc l.id i l.ty l.value) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro l member present
      obtain ⟨_, term, entry, _, _, _, _, evaluation⟩ := matching.locals i l present
      obtain ⟨type, declared, typeSupport⟩ := entries i member
      obtain ⟨typeRead, typeScoped, valueMatch⟩ := telescope.2 i _ _ entry declared
      have valueNone : l.value = none := by
        cases value : l.value with
        | none => rfl
        | some v => simp [value] at valueMatch
      have frame : FrameLocIn W (fun j => j ∈ allowed ∧ j < i) Δ := by
        intro j l' earlier present' k occurrence
        obtain ⟨inside, below⟩ := ih j earlier.2 l' earlier.1 present' k occurrence
        exact ⟨inside, Nat.lt_trans below earlier.2⟩
      have typeIn := Derives.locIn evaluation frozen _ frame (termLocIn_empty_cells fun j mentions =>
        have free := FreeMentions.reads nodes mentions typeRead
        ⟨LocalSupport.freeIn typeSupport free, Spec.LocallyScoped.freeIn typeScoped free⟩)
      intro k occurrence
      rw [valueNone] at occurrence
      cases occurrence with
      | locTy reached => exact typeIn k reached
  intro i l member present k occurrence
  exact (key i l member present k occurrence).1

/-- **The weak-head results of constructor checking stay within their inputs' locals**: a checker reduction of an expression supported in `allowed`, whose locals carry no values and have types supported in `allowed`, reads back to an expression supported in `allowed`. -/
def ConstructorWhnfSupport (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (before after : check.Checker) term result (state : ConstructorState names before)
    (target : ConstructorState names after) expression resultExpr (allowed : List Nat),
    check.Checker.whnf before term = ok (.Ok result, after) →
    ConstructorStateExtension state target →
    ExprReads before.en.t before.en.env (localTypes state.context) term expression →
    ExprReads after.en.t after.en.env (localTypes target.context) result resultExpr →
    (∀ i ∈ allowed, ∃ type, state.context[i]? = some ⟨type, none⟩ ∧ LocalSupport allowed type) →
    LocalSupport allowed expression → LocalSupport allowed resultExpr

theorem constructorWhnfSupport {names} (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names) : ConstructorWhnfSupport names := by
  intro before after term result state target expression resultExpr allowed call extension reading resultRead
    entries support
  obtain ⟨world, worldExtension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, exposed⟩ :=
    checker_whnf_spec core readback call state.invariant (inv_closed state.invariant) state.ambient state.store.terms
      state.telescope state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading) result rfl
  dsimp only at environment locals nodes levels wf exposed
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  have lift : ∀ {handle x}, ExprReads after.en.t after.en.env (localTypes state.context) handle x →
      ExprReads after.en.t after.en.env (localTypes target.context) handle x :=
    fun read => exprReads_context_prefix read extension.context
  rcases exposed with same | ⟨value, normal, expr, evaluation, reduction, exprRead, reification⟩
  · subst same
    rw [ExprReads.functional resultRead (lift (reading.mono growth))]
    exact support
  · rw [ExprReads.functional resultRead (lift exprRead)]
    have frozen : DeclarationsFrozen world := fun _ _ declared =>
      valid.world.frozen_declaration valid.syntaxStored declared
    have agree : ∀ (e : Std.U32) n, (arenaData after.en.t.scope.nodes)[e.val]? = some n → world.node e = some n := by
      intro e n stored
      rw [valid.syntaxStored, ← valid.world.storage]
      exact stored
    have telescope : LocalContextReads after.en.t after.en.env after.en.locals.val state.context := by
      rw [locals]
      exact localContextReads_mono state.telescope growth
    have frameIn := frameLocIn_of_context frozen valid.frame telescope agree entries
    have types : ∀ (raw : Std.U32) type, raw.val ∈ allowed → localTypes state.context raw = some type →
        LocalSupport allowed type := by
      intro raw type member found
      obtain ⟨declared, entry, declaredSupport⟩ := entries _ member
      simp only [localTypes, entry, Option.map_some, Option.some.injEq] at found
      subst found
      exact declaredSupport
    have inputIn : TermLocIn world (· ∈ allowed) (.mk id []) term := termLocIn_empty_cells fun j mentions =>
      LocalSupport.freeIn support (FreeMentions.reads agree mentions (reading.mono growth))
    have normalIn := Derives.locIn reduction frozen _ frameIn (Derives.locIn evaluation frozen _ frameIn inputIn)
    exact CodeReadback.localSupport frozen agree types reification frameIn normalIn

end Kernel.Proof.Inductive
