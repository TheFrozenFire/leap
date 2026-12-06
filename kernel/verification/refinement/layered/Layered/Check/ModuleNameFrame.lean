import Layered.Check.InternName

/-! # Declaration and saved-mask frames of artifact name relocation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check.ModuleCodec

/-- View state retained by decoder interning and row publication. -/
abbrev moduleViewFields (views : parse.views.ModuleViews) :=
  (views.partial_definitions, views.current, views.artifacts, views.installed_blocks)

/-- Owner and registry cells retained while a decoder prepares the declaration keys. -/
abbrev decodeOwnerFields (views : parse.views.ModuleViews) :=
  (views.next_row, views.identities, views.owners,
    (views.closures, views.modules, views.native_modules, views.native_indices))

/-- Work queued by the host, separate from the cells that replay installs. -/
abbrev queuedWork (input : parse.Input) :=
  (input.jobs, input.pending, input.pending_batch)

def DeclarationFrame (before after : parse.Input) : Prop :=
  DeclsKept before.env after.env ∧
  ((moduleViewFields after.views, decodeOwnerFields after.views) =
    (moduleViewFields before.views, decodeOwnerFields before.views)) ∧
  (NameTablesOK before.env → NameTablesOK after.env) ∧ queuedWork after = queuedWork before

theorem DeclarationFrame.refl (input : parse.Input) : DeclarationFrame input input :=
  ⟨DeclsKept.refl _, rfl, id, rfl⟩

theorem DeclarationFrame.views {before after : parse.Input} (frame : DeclarationFrame before after) :
    moduleViewFields after.views = moduleViewFields before.views := congrArg Prod.fst frame.2.1

theorem DeclarationFrame.owners {before after : parse.Input} (frame : DeclarationFrame before after) :
    decodeOwnerFields after.views = decodeOwnerFields before.views := congrArg Prod.snd frame.2.1

theorem DeclarationFrame.trans {a b c : parse.Input}
    (first : DeclarationFrame a b) (second : DeclarationFrame b c) : DeclarationFrame a c :=
  ⟨first.1.trans second.1, second.2.1.trans first.2.1,
    fun tables => second.2.2.1 (first.2.2.1 tables), second.2.2.2.trans first.2.2.2⟩

theorem str_name_decl_frame {before after : env.Environment} {pre key : U32} {text : Str}
    (call : env.Environment.str_name before pre text = ok (key, after)) :
    DeclsKept before after := by
  unfold env.Environment.str_name at call
  obtain ⟨_, _, interned⟩ := bind_eq_ok call
  exact (Layered.Check.intern_name_kept interned)

theorem num_name_decl_frame {before after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint}
    (call : env.Environment.num_name before pre num = ok (key, after)) :
    DeclsKept before after := by
  unfold env.Environment.num_name at call
  exact (Layered.Check.intern_name_kept call)

theorem DeclarationFrame.str {input : parse.Input} {after : env.Environment} {pre key : U32}
    {text : Str} (call : env.Environment.str_name input.env pre text = ok (key, after)) :
    DeclarationFrame input { input with env := after } :=
  ⟨str_name_decl_frame call, rfl, fun tables => (str_name_tables tables call).1, rfl⟩

theorem DeclarationFrame.num {input : parse.Input} {after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint} (call : env.Environment.num_name input.env pre num = ok (key, after)) :
    DeclarationFrame input { input with env := after } :=
  ⟨num_name_decl_frame call, rfl, fun tables => (intern_name_tables tables call).1, rfl⟩

private theorem relocate_prefix_frame {input : parse.Input} :
    ∀ (key : U32) (out : Option U32 × parse.Input),
      parse.views.Input.relocate_minted_prefix input key = ok out → DeclarationFrame input out.2 ∧ out.2.t = input.t := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih key out call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨nameKey, _, call⟩ := bind_eq_ok call
  cases nameKey with
  | Root => cases Result.ok_injective call; exact ⟨.refl _, rfl⟩
  | Str pre text | Num pre number =>
    obtain ⟨slot, _, call⟩ := bind_eq_ok call
    obtain ⟨branch, selected, call⟩ := bind_eq_ok call
    cases branch with
    | inr found =>
      have frame : DeclarationFrame input found.2 ∧ found.2.t = input.t := by
        cases slot with
        | none => exact nomatch Result.ok_injective selected
        | some slot =>
          obtain ⟨take, _, selected⟩ := bind_eq_ok selected
          cases take with
          | false => exact nomatch Result.ok_injective selected
          | true =>
            simp only [↓reduceIte, lift, bind_ok] at selected
            obtain ⟨⟨_, _⟩, named, selected⟩ := bind_eq_ok selected
            cases Sum.inr.inj (Result.ok_injective selected)
            exact ⟨by first | exact .str named | exact .num named, rfl⟩
      cases Result.ok_injective call
      exact frame
    | inl ignored =>
      obtain ⟨⟨resolved, next⟩, stepped, call⟩ := bind_eq_ok call
      have frame := ih pre (resolved, next) stepped
      cases resolved with
      | none => cases Result.ok_injective call; exact frame
      | some found =>
        try simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, named, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨frame.1.trans (by first | exact .str named | exact .num named), frame.2⟩

private theorem minted_prefix_frame {input after : parse.Input} {key : U32} {result : Option U32}
    (call : parse.views.Input.minted_prefix input key = ok (result, after)) :
    DeclarationFrame input after ∧ after.t = input.t := by
  unfold parse.views.Input.minted_prefix at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _, rfl⟩
  · exact relocate_prefix_frame _ _ call

private theorem mint_copy_frame {marker : U32} :
    ∀ (input : parse.Input) (ordinal : U32) (out : parse.Input × U32),
      parse.views.Input.view_declaration_name_loop input marker ordinal = ok out →
      DeclarationFrame input out.1 ∧ out.1.t = input.t := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih input ordinal out call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨copy, named⟩, nameAt, call⟩ := bind_eq_ok call
  obtain ⟨taken, _, call⟩ := bind_eq_ok call
  obtain ⟨branch, selected, call⟩ := bind_eq_ok call
  cases branch with
  | inl unchanged =>
    have same : unchanged = input.views := by
      cases taken with
      | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
      | false =>
        obtain ⟨reserved, _, selected⟩ := bind_eq_ok selected
        cases reserved with
        | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
        | false => exact nomatch Result.ok_injective selected
    subst unchanged
    simp only [lift, bind_ok] at call
    obtain ⟨frame, terms⟩ := ih _ _ _ call
    exact ⟨(show DeclarationFrame input { input with env := named } from
      DeclarationFrame.num nameAt).trans frame, terms⟩
  | inr found =>
    have same : found = ({ input with env := named }, copy) := by
      cases taken with
      | true => exact nomatch Result.ok_injective selected
      | false =>
        obtain ⟨reserved, _, selected⟩ := bind_eq_ok selected
        cases reserved with
        | true => exact nomatch Result.ok_injective selected
        | false => exact (Sum.inr.inj (Result.ok_injective selected)).symm
    rw [same] at call
    cases Result.ok_injective call
    exact ⟨DeclarationFrame.num nameAt, rfl⟩

/-- Name relocation preserves the effective declaration map and the rows saved
by the active partial-definition mask. -/
theorem replay_name_frame {input output : parse.Input} {requested key : U32}
    (call : parse.views.Input.replay_declaration_name input requested = ok (key, output)) :
    DeclarationFrame input output ∧ output.t = input.t := by
  unfold parse.views.Input.replay_declaration_name parse.views.Input.view_declaration_name at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _, rfl⟩
  · obtain ⟨slot, _, call⟩ := bind_eq_ok call
    cases slot with
    | some _ => cases Result.ok_injective call; exact ⟨.refl _, rfl⟩
    | none =>
      obtain ⟨taken, _, call⟩ := bind_eq_ok call
      obtain ⟨branch, selected, call⟩ := bind_eq_ok call
      cases branch with
      | inr found =>
        have same : found.2 = input := by
          cases taken with
          | false => exact nomatch Result.ok_injective selected
          | true =>
            obtain ⟨visible, _, selected⟩ := bind_eq_ok selected
            cases visible with
            | false => exact nomatch Result.ok_injective selected
            | true => exact (congrArg Prod.snd (Sum.inr.inj (Result.ok_injective selected))).symm
        cases Result.ok_injective call
        change output = input at same
        subst output
        exact ⟨.refl _, rfl⟩
      | inl _ =>
        obtain ⟨hasCopy, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨named, relocated⟩, relocatedAt, call⟩ := bind_eq_ok call
        have prefixFrame : DeclarationFrame input named ∧ named.t = input.t := by
          cases hasCopy with
          | true => cases Result.ok_injective relocatedAt; exact ⟨.refl _, rfl⟩
          | false =>
            obtain ⟨⟨_, next⟩, moved, returned⟩ := bind_eq_ok relocatedAt
            cases Result.ok_injective returned
            exact minted_prefix_frame moved
        obtain ⟨⟨receiver, useExact⟩, receiverAt, call⟩ := bind_eq_ok call
        have receiverEq : receiver = named := by
          split at receiverAt
          · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
            split at receiverAt
            · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
            · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at receiverAt
              exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
        subst receiver
        cases useExact with
        | true => cases Result.ok_injective call; exact prefixFrame
        | false =>
          obtain ⟨branch, selected, call⟩ := bind_eq_ok call
          have selectedFrame : match branch with
              | .inl (next, _) => DeclarationFrame named next ∧ next.t = named.t
              | .inr (_, next) => DeclarationFrame named next ∧ next.t = named.t := by
            cases relocated with
            | none => cases Result.ok_injective selected; exact ⟨.refl _, rfl⟩
            | some _ =>
              obtain ⟨taken, _, selected⟩ := bind_eq_ok selected
              obtain ⟨candidate, candidateAt, selected⟩ := bind_eq_ok selected
              cases candidate with
              | inl views =>
                have same : views = named.views := by
                  cases taken with
                  | true => exact (Sum.inl.inj (Result.ok_injective candidateAt)).symm
                  | false =>
                    obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
                    split at candidateAt
                    · exact (Sum.inl.inj (Result.ok_injective candidateAt)).symm
                    · iterate 3 obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
                      exact nomatch Result.ok_injective candidateAt
                cases Result.ok_injective selected
                change DeclarationFrame named { named with views := views } ∧ named.t = named.t
                subst views
                exact ⟨.refl _, rfl⟩
              | inr value =>
                cases Result.ok_injective selected
                cases taken with
                | true => exact nomatch Result.ok_injective candidateAt
                | false =>
                  obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
                  split at candidateAt
                  · exact nomatch Result.ok_injective candidateAt
                  · iterate 3 obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
                    cases Sum.inr.inj (Result.ok_injective candidateAt)
                    exact ⟨.refl _, rfl⟩
          cases branch with
          | inr found =>
            obtain ⟨_, _⟩ := found
            cases Result.ok_injective call
            exact ⟨prefixFrame.1.trans selectedFrame.1, selectedFrame.2.trans prefixFrame.2⟩
          | inl found =>
            obtain ⟨next, _⟩ := found
            simp only [lift, bind_ok] at call
            obtain ⟨⟨_, interned⟩, nameAt, call⟩ := bind_eq_ok call
            obtain ⟨⟨minted, _⟩, mintAt, call⟩ := bind_eq_ok call
            iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have internFrame : DeclarationFrame next { next with env := interned } :=
              DeclarationFrame.str nameAt
            obtain ⟨mintFrame, mintTerms⟩ := mint_copy_frame _ _ _ mintAt
            exact ⟨prefixFrame.1.trans (selectedFrame.1.trans (internFrame.trans mintFrame)),
              mintTerms.trans (selectedFrame.2.trans prefixFrame.2)⟩

end Layered.Check.ModuleCodec
