import Layered.Check.InternName
import LeapRefinement.Decode

/-! # Declaration and saved-mask frames of artifact name relocation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement


namespace Layered.Check.ModuleCodec

/-- The origin of a string component read by the artifact decoder. -/
inductive DecoderNameText (entry : env.Environment) : Str → Prop where
  | decoded {part : Str} {text : String} : strToUTF8? part = some text → DecoderNameText entry part
  | suffix {key parent : U32} {part : alloc.sync.Arc Str} :
      entry.name_key key = Result.ok (.Str parent part) → DecoderNameText entry (alloc.sync.Arc.deref part)
  | copyMarker : DecoderNameText entry parse.views.COPY

/-- Name writes preserve the structural path of each decoded key. A relocated
suffix reads its component from the entry of the relocation, even if the
prefix is interned before the suffix. -/
inductive DecoderNameSteps : env.Environment → env.Environment → Prop where
  | refl (entry : env.Environment) : DecoderNameSteps entry entry
  | trans {a b c : env.Environment} : DecoderNameSteps a b → DecoderNameSteps b c → DecoderNameSteps a c
  | num {entry after : env.Environment} {parent key : U32} {part : num_bigint.biguint.BigUint} :
      entry.num_name parent part = Result.ok (key, after) → DecoderNameSteps entry after
  | str {entry mid after : env.Environment} {parent key : U32} {part : Str} :
      DecoderNameSteps entry mid → DecoderNameText entry part →
      mid.str_name parent part = Result.ok (key, after) → DecoderNameSteps entry after

/-- View state retained by decoder interning and row publication. -/
abbrev moduleViewFields (views : parse.views.ModuleViews) :=
  (views.partial_definitions, views.current, views.artifacts, views.installed_blocks)

/-- Owner and registry cells retained while a decoder prepares the declaration keys. -/
abbrev decodeOwnerFields (views : parse.views.ModuleViews) :=
  (views.next_row, views.identities, views.owners,
    (views.closures, views.modules, views.native_modules, views.native_indices))

/-- The four name tables retained by row publication. -/
abbrev envNameFields (environment : env.Environment) :=
  (environment.names, environment.name_map, environment.name_keys, environment.name_intern)

/-- Work queued by the host, separate from the cells that replay installs. -/
abbrev queuedWork (input : parse.Input) :=
  input.jobs

def DeclarationFrame (before after : parse.Input) : Prop :=
  DeclsKept before.env after.env ∧
  ((moduleViewFields after.views, decodeOwnerFields after.views) =
    (moduleViewFields before.views, decodeOwnerFields before.views)) ∧
  (NameTablesOK before.env → before.env.compact_name_intern = none →
    NameTablesOK after.env ∧ after.env.compact_name_intern = none) ∧
  queuedWork after = queuedWork before ∧
  DecoderNameSteps before.env after.env

theorem DeclarationFrame.refl (input : parse.Input) : DeclarationFrame input input :=
  ⟨DeclsKept.refl _, rfl, fun hnt hc => ⟨hnt, hc⟩, rfl, .refl _⟩

theorem DeclarationFrame.views {before after : parse.Input} (frame : DeclarationFrame before after) :
    moduleViewFields after.views = moduleViewFields before.views := congrArg Prod.fst frame.2.1

theorem DeclarationFrame.owners {before after : parse.Input} (frame : DeclarationFrame before after) :
    decodeOwnerFields after.views = decodeOwnerFields before.views := congrArg Prod.snd frame.2.1

theorem DeclarationFrame.trans {a b c : parse.Input}
    (first : DeclarationFrame a b) (second : DeclarationFrame b c) : DeclarationFrame a c :=
  ⟨first.1.trans second.1, second.2.1.trans first.2.1,
    fun tables hc => let ⟨t1, c1⟩ := first.2.2.1 tables hc; second.2.2.1 t1 c1,
    second.2.2.2.1.trans first.2.2.2.1, first.2.2.2.2.trans second.2.2.2.2⟩

theorem str_name_decl_frame {before after : env.Environment} {pre key : U32} {text : Str}
    (call : env.Environment.str_name before pre text = Result.ok (key, after)) :
    DeclsKept before after := by
  sorry

theorem num_name_decl_frame {before after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint}
    (call : env.Environment.num_name before pre num = Result.ok (key, after)) :
    DeclsKept before after := by
  sorry

private theorem DeclarationFrame.str_after {input next : parse.Input} {after : env.Environment}
    {pre key : U32} {text : Str} (frame : DeclarationFrame input next)
    (call : env.Environment.str_name next.env pre text = Result.ok (key, after))
    (origin : DecoderNameText input.env text) :
    DeclarationFrame input { next with env := after } :=
  ⟨frame.1.trans (str_name_decl_frame call), frame.2.1, fun tables hc =>
    let ⟨t1, c1⟩ := frame.2.2.1 tables hc
    ⟨(str_name_tables t1 c1 call).1, str_name_compact c1 call⟩,
    frame.2.2.2.1,
    .str frame.2.2.2.2 origin call⟩

theorem DeclarationFrame.str {input : parse.Input} {after : env.Environment} {pre key : U32}
    {text : Str} (call : env.Environment.str_name input.env pre text = Result.ok (key, after))
    (origin : DecoderNameText input.env text) :
    DeclarationFrame input { input with env := after } :=
  (DeclarationFrame.refl _).str_after call origin

theorem DeclarationFrame.num {input : parse.Input} {after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint} (call : env.Environment.num_name input.env pre num = Result.ok (key, after)) :
    DeclarationFrame input { input with env := after } := by
  sorry

private theorem relocate_prefix_frame {input : parse.Input} :
    ∀ (key : U32) (out : Option U32 × parse.Input),
      parse.views.Input.relocate_minted_prefix input key = Result.ok out → DeclarationFrame input out.2 ∧ out.2.t = input.t := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih key out call
  dsimp only at call
  obtain ⟨nameKey, keyAt, call⟩ := bind_eq_ok call
  rw [nameKey_clone nameKey, bind_ok] at call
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
            exact ⟨by first | exact .str named (.suffix keyAt) | exact .num named, rfl⟩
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
        refine ⟨?_, frame.2⟩
        first
        | exact frame.1.str_after named (.suffix keyAt)
        | exact frame.1.trans (.num named)

private theorem minted_prefix_frame {input after : parse.Input} {key : U32} {result : Option U32}
    (call : parse.views.Input.minted_prefix input key = Result.ok (result, after)) :
    DeclarationFrame input after ∧ after.t = input.t := by
  unfold parse.views.Input.minted_prefix at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _, rfl⟩
  · exact relocate_prefix_frame _ _ call

private theorem mint_copy_frame {marker : U32} :
    ∀ (input : parse.Input) (ordinal : U32) (out : parse.Input × U32),
      parse.views.Input.view_declaration_name_loop input marker ordinal = Result.ok out →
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
theorem view_declaration_name_frame {input output : parse.Input} {requested key : U32} {protect : Bool}
    (call : parse.views.Input.view_declaration_name input requested protect = Result.ok (key, output)) :
    DeclarationFrame input output ∧ output.t = input.t := by
  sorry

private theorem display_frame (input : parse.Input) :
    ∀ (key : U32) (out : U32 × parse.Input),
      parse.views.Input.display input key = Result.ok out →
      DeclarationFrame input out.2 ∧ out.2.views = input.views ∧ out.2.t = input.t := by
  partial_induct parse.views.Input.display
  intro loop ih key out call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨copy, _, call⟩ := bind_eq_ok call
  cases copy with
  | some _ =>
    cases Result.ok_injective call
    exact ⟨.refl _, rfl, rfl⟩
  | none =>
    obtain ⟨keyData, read, call⟩ := bind_eq_ok call
    rw [nameKey_clone keyData, bind_ok] at call
    cases keyData with
    | Root =>
      cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl⟩
    | Str parent suffix | Num parent suffix =>
      obtain ⟨⟨display, next⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨frame, views, terms⟩ := ih parent (display, next) step
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      split at call
      · cases Result.ok_injective call
        exact ⟨frame, views, terms⟩
      · try simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, interned, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨by first | exact frame.str_after interned (.suffix read) | exact frame.trans (.num interned),
          views, terms⟩

theorem display_name_frame {input output : parse.Input} {requested key : U32}
    (call : parse.views.Input.display_name input requested = Result.ok (key, output)) :
    DeclarationFrame input output ∧ output.views = input.views ∧ output.t = input.t := by
  unfold parse.views.Input.display_name at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl⟩
    · exact display_frame _ _ _ call
  · exact display_frame _ _ _ call

end Layered.Check.ModuleCodec
