import Layered.Check.ModuleDirectory

/-! # Declaration payload reads for module artifacts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check.ModuleCodec

open Lean.Parser.Tactic in
local macro "unpack_replay " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

open Lean.Parser.Tactic in
local macro "reject_replay " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h:ident⟩ := bind_eq_ok $h:ident)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

private theorem declaration_loop_not_ok (block : parse.artifact.decls.BlockReader)
    (row : env.Decl) (tail : parse.artifact.wire.Reader) :
    ∀ i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
      induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10,
      block.declaration_loop i input reader group index unsafeFlag partialFlag params tyRef tag
        ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =
        ok (.inl (.Ok row, tail)) → False := by
  partial_induct parse.artifact.decls.BlockReader.declaration_loop
  intro loop ih i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
    induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 read
  dsimp! only at read
  split at read
  · obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
    cases ref with
    | Err _ =>
      unpack_replay read
      cases Result.ok_injective read
    | Ok _ =>
      unpack_replay read
      obtain ⟨decl, _, read⟩ := bind_eq_ok read
      cases decl with
      | Err _ =>
        unpack_replay read
        cases Result.ok_injective read
      | Ok _ =>
        unpack_replay read
        obtain ⟨⟨count, _⟩, _, read⟩ := bind_eq_ok read
        cases count with
        | Err _ =>
          unpack_replay read
          cases Result.ok_injective read
        | Ok _ =>
          unpack_replay read
          obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
          cases ref with
          | Err _ =>
            unpack_replay read
            cases Result.ok_injective read
          | Ok _ =>
            unpack_replay read
            obtain ⟨term, _, read⟩ := bind_eq_ok read
            cases term with
            | Err _ =>
              unpack_replay read
              cases Result.ok_injective read
            | Ok _ =>
              unpack_replay read
              obtain ⟨_, _, read⟩ := bind_eq_ok read
              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
  · cases Result.ok_injective read

private theorem group_eq_single {g : parse.artifact.decls.Group}
    (h : parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq g .Single = ok true) :
    g = .Single := by
  have agrees := Result.ok_injective h
  cases g <;> simp [parse.artifact.decls.Group.read_discriminant] at agrees ⊢

/-- The artifact reader returns a quotient declaration only in a single group, with both safety
flags clear and no identity. -/
set_option maxHeartbeats 600000 in
-- The extracted declaration reader puts its early returns in nested result sums.
theorem replayed_quotient_row_shape {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl} {tag : String}
    (read : block.declaration input reader group index = ok (.Ok row, tail))
    (kind : row.kind = .Quot tag) :
    group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none := by
  unfold parse.artifact.decls.BlockReader.declaration at read
  obtain ⟨⟨flag, _⟩, _, read⟩ := bind_eq_ok read
  cases flag with
  | Err err => cases Result.ok_injective read
  | Ok unsafeFlag =>
    unpack_replay read
    obtain ⟨⟨flag, _⟩, _, read⟩ := bind_eq_ok read
    cases flag with
    | Err err => cases Result.ok_injective read
    | Ok partialFlag =>
      unpack_replay read
      obtain ⟨safety, safetyAt, read⟩ := bind_eq_ok read
      cases safety with
      | inr stopped =>
        cases Result.ok_injective read
        reject_replay safetyAt
      | inl namesStart =>
        unpack_replay read
        obtain ⟨⟨params, _⟩, _, read⟩ := bind_eq_ok read
        cases params with
        | Err err => cases Result.ok_injective read
        | Ok params =>
          unpack_replay read
          obtain ⟨arity, _, read⟩ := bind_eq_ok read
          split at read
          · reject_replay read
          · obtain ⟨duplicate, _, read⟩ := bind_eq_ok read
            split at read
            · reject_replay read
            · obtain ⟨⟨ty, _⟩, _, read⟩ := bind_eq_ok read
              cases ty with
              | Err err => cases Result.ok_injective read
              | Ok ty =>
                unpack_replay read
                obtain ⟨⟨kindByte, _⟩, _, read⟩ := bind_eq_ok read
                cases kindByte with
                | Err err => cases Result.ok_injective read
                | Ok kindByte =>
                  unpack_replay read
                  obtain ⟨generated, _, read⟩ := bind_eq_ok read
                  split at read
                  · reject_replay read
                  · obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨ty, _, read⟩ := bind_eq_ok read
                    cases ty with
                    | Err err => cases Result.ok_injective read
                    | Ok ty =>
                      unpack_replay read
                      obtain ⟨readKind, readKindAt, read⟩ := bind_eq_ok read
                      cases readKind with
                      | inr stopped =>
                        cases Result.ok_injective read
                        reject_replay readKindAt
                        all_goals
                          cases Result.ok_injective readKindAt
                          exact (declaration_loop_not_ok block row tail _ _ _ _ _ _ _ _ _ _ _
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).elim
                      | inl tagged =>
                        rcases tagged with ⟨_, physicalKind⟩
                        unpack_replay read
                        obtain ⟨⟨identityTag, _⟩, _, read⟩ := bind_eq_ok read
                        cases identityTag with
                        | Err err => cases Result.ok_injective read
                        | Ok identityTag =>
                          unpack_replay read
                          obtain ⟨readId, readIdAt, read⟩ := bind_eq_ok read
                          cases readId with
                          | inr stopped =>
                            cases Result.ok_injective read
                            reject_replay readIdAt
                          | inl found =>
                            rcases found with ⟨_, identity⟩
                            unpack_replay read
                            obtain ⟨idRef, idRefAt, read⟩ := bind_eq_ok read
                            obtain ⟨accepted, acceptedAt, read⟩ := bind_eq_ok read
                            cases accepted with
                            | inl _ => unpack_replay read; reject_replay read
                            | inr approved =>
                              rcases approved with ⟨storedKind, allowed⟩
                              unpack_replay read
                              split at read
                              · rename_i permitted
                                obtain ⟨_, _, read⟩ := bind_eq_ok read
                                split at read
                                · obtain ⟨_, _, read⟩ := bind_eq_ok read
                                  obtain ⟨storedId, storedIdAt, read⟩ := bind_eq_ok read
                                  cases Result.ok_injective read
                                  dsimp only at kind ⊢
                                  rw [kind] at acceptedAt
                                  cases physicalKind
                                  all_goals try (dsimp! only at acceptedAt)
                                  all_goals try (solve | reject_replay acceptedAt)
                                  case Axiom =>
                                    clear readKindAt readIdAt
                                    cases idRef with
                                    | none =>
                                      unpack_replay acceptedAt
                                      obtain ⟨bootstrap, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                      cases bootstrap <;> cases unsafeFlag <;>
                                        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt
                                      all_goals try (solve | cases Result.ok_injective acceptedAt)
                                      all_goals
                                        unpack_replay acceptedAt
                                        obtain ⟨single, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                        cases single <;>
                                          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt <;>
                                          cases Result.ok_injective acceptedAt
                                    | some i =>
                                      cases i <;> unpack_replay acceptedAt
                                      all_goals try (solve | cases Result.ok_injective acceptedAt)
                                      all_goals
                                        split at acceptedAt <;> unpack_replay acceptedAt
                                        all_goals try (solve | cases Result.ok_injective acceptedAt)
                                        obtain ⟨bootstrap, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                        cases bootstrap <;> cases unsafeFlag <;>
                                          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt <;>
                                          cases Result.ok_injective acceptedAt
                                  case Quot text =>
                                    cases idRef with
                                    | some _ => cases Result.ok_injective acceptedAt
                                    | none =>
                                      unpack_replay acceptedAt
                                      obtain ⟨single, singleAt, acceptedAt⟩ := bind_eq_ok acceptedAt
                                      cases single <;> cases partialFlag <;> cases unsafeFlag <;>
                                        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, decide_true, decide_false,
                                          not_true_eq_false, not_false_eq_true] at acceptedAt <;>
                                        try (cases Result.ok_injective acceptedAt; contradiction)
                                      have singleGroup := group_eq_single singleAt
                                      have absent : identity = none := Result.ok_injective idRefAt
                                      subst identity
                                      have outputId : storedId = none := (Result.ok_injective storedIdAt).symm
                                      exact ⟨singleGroup, rfl, rfl, outputId⟩
                                · reject_replay read
                              · reject_replay read

end Layered.Check.ModuleCodec
