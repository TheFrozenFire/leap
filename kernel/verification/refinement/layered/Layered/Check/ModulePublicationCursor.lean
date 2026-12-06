import Layered.Check.ModuleDirectory

/-! # The cursor across artifact block publication -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check.ModuleCodec

private abbrev Reader := parse.artifact.wire.Reader
private abbrev BlockReader := parse.artifact.decls.BlockReader
private abbrev Group := parse.artifact.decls.Group
private abbrev Directory := parse.artifact.decls.Directory

local macro "open_publication " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

local macro "reject_publication " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h⟩ := bind_eq_ok $h)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

private theorem partial_registration_cursor {block : BlockReader} {number : U32}
    {reader : Reader} {group partialGroup : Group} {size start index : Usize} :
    ∀ iter input result tail,
      block.read_block_loop0_loop0 iter number input reader group size start index partialGroup =
        ok (result, tail) → tail = reader := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input result tail call
  dsimp only at call
  obtain ⟨⟨entry, remaining⟩, _, call⟩ := bind_eq_ok call
  cases entry with
  | none => exact (congrArg Prod.snd (Result.ok_injective call)).symm
  | some member =>
    open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact ih _ _ _ _ call

private abbrev InsertReturn :=
  (parse.Input × Reader) ⊕ (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × Reader)

private def insertCursor : InsertReturn → Reader
  | .inl (_, tail) => tail
  | .inr (_, _, tail) => tail

private theorem insert_registration_cursor {directory : Directory} {reader : Reader} {start : Usize} :
    ∀ declarations input index result,
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        ok result → insertCursor result = reader := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index result call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; rfl
  | some row =>
    open_publication call
    obtain ⟨⟨status, env⟩, _, call⟩ := bind_eq_ok call
    cases status with
    | Err _ => cases Result.ok_injective call; rfl
    | Ok _ =>
      open_publication call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact ih _ _ _ _ call

set_option maxHeartbeats 600000 in
-- Invert the nested results for partial groups, inductives and singleton quotient checks.
theorem block_publication_cursor {block : BlockReader} {number : U32}
    {input output : parse.Input} {group : Group} {size start : Usize} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : Reader}
    (call : block.read_block_loop0 number input reader group size start declarations size =
      ok (.Ok (), output, tail)) : tail = reader := by
  rw [parse.artifact.decls.BlockReader.read_block_loop0.eq_def] at call
  simp only [lt_irrefl, ↓reduceIte] at call
  obtain ⟨isPartial, _, call⟩ := bind_eq_ok call
  obtain ⟨checked, partialAt, call⟩ := bind_eq_ok call
  cases checked with
  | inr accepted =>
    cases Result.ok_injective call
    split at partialAt
    · obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
      split at partialAt
      · obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨⟨status, input'⟩, _, partialAt⟩ := bind_eq_ok partialAt
        cases status with
        | Err _ => cases Result.ok_injective partialAt
        | Ok _ =>
          open_publication partialAt
          obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨⟨_, _⟩, lease, partialAt⟩ := bind_eq_ok partialAt
          cases Result.ok_injective partialAt
          exact partial_registration_cursor _ _ _ _ lease
      · cases Result.ok_injective partialAt
    · cases Result.ok_injective partialAt
  | inl proceed =>
    cases proceed
    open_publication call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨links, linksAt, call⟩ := bind_eq_ok call
    cases links with
    | inr abort =>
      cases Result.ok_injective call
      reject_publication linksAt
    | inl proceed =>
      cases proceed
      open_publication call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bootstrap, bootstrapAt, call⟩ := bind_eq_ok call
      cases bootstrap with
      | inr abort =>
        cases Result.ok_injective call
        reject_publication bootstrapAt
      | inl proceed =>
        cases proceed
        open_publication call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨quotient, quotientAt, call⟩ := bind_eq_ok call
        cases quotient with
        | inr abort =>
          cases Result.ok_injective call
          split at quotientAt
          · obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
            cases selected with
            | inl _ => cases Result.ok_injective quotientAt
            | inr _ =>
              cases Result.ok_injective quotientAt
              split at selectedAt
              · obtain ⟨_, _, selectedAt⟩ := bind_eq_ok selectedAt
                obtain ⟨⟨status, _⟩, _, selectedAt⟩ := bind_eq_ok selectedAt
                cases status <;> cases Result.ok_injective selectedAt
              · cases Result.ok_injective selectedAt
          · cases Result.ok_injective quotientAt
        | inl pair =>
          rcases pair with ⟨directory, checked⟩
          open_publication call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨status, _, call⟩ := bind_eq_ok call
          cases status with
          | Err _ =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
          | Ok _ =>
            open_publication call
            obtain ⟨installed, registered, call⟩ := bind_eq_ok call
            have frame := insert_registration_cursor _ _ _ _ registered
            cases installed with
            | inl record =>
              rcases record with ⟨_, _⟩
              cases Result.ok_injective call
              exact frame
            | inr record =>
              cases Result.ok_injective call
              exact frame

end Layered.Check.ModuleCodec
