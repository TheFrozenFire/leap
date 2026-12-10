import Layered.Session.Install
import Layered.Check.IntoDecl
import Layered.Check.Iter

/-!
# The physical core across a block of mutual definitions

`Input::mutual_definition_block` (`declaration.rs:310-338`) builds every member of an unsafe or partial block with `Signature::into_decl`, at a definition kind and with the block's flag, and passes them to `Input::mutual_definitions` (`parse.rs:1219-1245`). That checks each member uninterpreted, captures the context and validates it, which leaves the terms of a flagged row alone; then it inserts every member. Every returned outcome keeps the physical core.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- The input the insert loop of `mutual_definitions` returns, after all members or at a refused one. -/
def insertOut {R : Type} : _root_.Sum parse.Input (R × parse.Input) → parse.Input
  | .inl s => s
  | .inr p => p.2

/-- The input the check loop of `mutual_definitions` returns, at a refused member or after the inserts. -/
def checkOut {R : Type} : _root_.Sum (R × parse.Input) parse.Input → parse.Input
  | .inl p => p.2
  | .inr s => s

/-- The insert loop keeps the core when every remaining member has a plain kind. -/
theorem mutual_insert_reach (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok out →
      (∀ p ∈ iter.val, plainKind p.1.kind) → CoreReach (insertOut out) self := by
  sorry

set_option maxHeartbeats 1000000 in
-- Unwinding a pass of the check loop takes more than the default budget: the extracted body has many nested binds.
/-- The check loop keeps the core when every remaining member is flagged and every member has a plain kind. -/
theorem mutual_check_reach :
    ∀ (self : parse.Input) (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32)
      (scope : alloc.vec.Vec (U32 × Usize)) (iter : core.slice.iter.Iter (env.Decl × U32)) out,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok out →
      (∀ p ∈ sliceRest iter, p.1.unsafe_ = true ∨ p.1.«partial» = true) →
      (∀ p ∈ decls.val, plainKind p.1.kind) → CoreReach (checkOut out) self := by
  sorry

/-- `mutual_definitions` keeps the core when every member is flagged and has a plain kind. -/
theorem InputCore.mutual_definitions {inp out : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hfl : ∀ p ∈ decls.val, p.1.unsafe_ = true ∨ p.1.«partial» = true)
    (hk : ∀ p ∈ decls.val, plainKind p.1.kind)
    (h : parse.Input.mutual_definitions inp decls = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  unfold parse.Input.mutual_definitions at h
  unwind h
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rows, hc⟩)
    | (have hit : ∀ {it : core.slice.iter.Iter (env.Decl × U32)},
          SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global decls =
            Result.ok it → sliceRest it = decls.val := fun hi => by
          unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hi
          cases Result.ok_injective hi
          simp [sliceRest, alloc.vec.Vec.val]
       obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       exact mutual_check_reach _ _ _ _ _ _ ‹_› (fun p hp => hfl p (by rw [← hit ‹_›]; exact hp)) hk rows k hc)

/-- A member the block loop collects: flagged and of a plain kind. -/
def MemberOK (q : env.Decl × U32) : Prop := (q.1.unsafe_ = true ∨ q.1.«partial» = true) ∧ plainKind q.1.kind

/-- The block loop collects flagged members of definition kind and hands them to `mutual_definitions`, or refuses
without touching the input. -/
theorem mutual_block_reach :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (self : parse.Input)
      (safety : declaration.Safety) (u p : Bool) (decls : alloc.vec.Vec (env.Decl × U32)) out,
      declaration.Input.mutual_definition_block_loop iter self safety u p decls = Result.ok out →
      (u = true ∨ p = true) → (∀ q ∈ decls.val, MemberOK q) →
      ∀ r s, out = .inl (r, s) → CoreReach s self := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter self safety u p decls out h hup hm r s hout rows k hc
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, -⟩ | ⟨m, rfl, -⟩
  · simp only at h
    obtain ⟨⟨r1, s1⟩, hmd, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases hout
    exact InputCore.mutual_definitions hc (fun q hq => (hm q hq).1) (fun q hq => (hm q hq).2) hmd
  · simp only at h
    unwind h
    all_goals first
      | (subst hout; cases Result.ok_injective h)
      | (have hok := signature_into_decl_ok ‹_›
         refine ih _ _ _ _ _ _ _ h hup (fun q hq => ?_) r s hout rows k hc
         rw [vec_push_val ‹_›] at hq
         rcases List.mem_append.mp hq with hq | hq
         · exact hm q hq
         · rw [List.mem_singleton.mp hq]
           exact ⟨by rw [hok.2.2.2.2.1, hok.2.2.2.2.2.1]; exact hup, by rw [hok.2.2.2.1]; trivial⟩)

/-- `mutual_definition_block` keeps the core on every returned outcome. -/
theorem InputCore.mutual_definition_block {inp out : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k)
    (h : declaration.Input.mutual_definition_block inp defs safety = Result.ok (r, out)) :
    ∃ rows', InputCore out rows' k := by
  unfold declaration.Input.mutual_definition_block at h
  unwind h
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rows, hc⟩)
    | (obtain rfl := Result.ok_injective h
       exact mutual_block_reach _ _ _ _ _ _ _ ‹_› (by simp) (fun q hq => by simp [alloc.vec.Vec.with_capacity] at hq)
         _ _ rfl rows k hc)

end Layered.Session
