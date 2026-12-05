import Layered.Check.ModuleDirectory

/-! # Declaration payload reads for module artifacts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire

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

/-- The two flags, level-parameter vector and type reference at the start of
each accepted declaration payload. -/
def readPayloadHeader : Leap.EndStatement.ModuleWire.Field (Bool × Bool × List WireRow × WireRow) := do
  pure (← readFlag, ← readFlag, ← readVec 8 readRow, ← readRow)

set_option maxHeartbeats 600000 in
-- The decoder inverts the nested acceptance, kind and identity results.
theorem declaration_payload_header {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = ok (.Ok row, tail)) :
    ∃ (unsafeFlag partialFlag : Bool) (params : alloc.vec.Vec U32)
      (operands : List (parse.artifact.wire.Row × U32)) (typeRef : parse.artifact.wire.Row)
      (kindStart kindBody : parse.artifact.wire.Reader) (kindTag : U8) (allowOwnBlock : Bool) (ty : U32),
      reads readPayloadHeader (remainingBytes reader)
        (unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef)
        (remainingBytes kindStart) ∧
      kindStart.byte = ok (.Ok kindTag, kindBody) ∧
      (∀ op ∈ operands, PayloadNameAt block false op.1 op.2) ∧
      params.val = operands.map Prod.snd ∧
      block.term input typeRef allowOwnBlock = ok (.Ok ty) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
        ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
      row.«partial» = partialFlag := by
  unfold parse.artifact.decls.BlockReader.declaration at call
  obtain ⟨⟨flag, afterUnsafe⟩, unsafeAt, call⟩ := bind_eq_ok call
  cases flag with
  | Err err => cases Result.ok_injective call
  | Ok unsafeFlag =>
    unpack_replay call
    obtain ⟨⟨flag, afterPartial⟩, partialAt, call⟩ := bind_eq_ok call
    cases flag with
    | Err err => cases Result.ok_injective call
    | Ok partialFlag =>
      unpack_replay call
      obtain ⟨safety, safetyAt, call⟩ := bind_eq_ok call
      cases safety with
      | inr stopped =>
        cases Result.ok_injective call
        reject_replay safetyAt
      | inl namesStart =>
        have same : namesStart = afterPartial := by
          split at safetyAt
          · split at safetyAt
            · obtain ⟨_, _, safetyAt⟩ := bind_eq_ok safetyAt
              cases Result.ok_injective safetyAt
            · cases Result.ok_injective safetyAt
              rfl
          · cases Result.ok_injective safetyAt
            rfl
        subst namesStart
        unpack_replay call
        obtain ⟨⟨params, afterParams⟩, paramsAt, call⟩ := bind_eq_ok call
        cases params with
        | Err err => cases Result.ok_injective call
        | Ok params =>
          unpack_replay call
          obtain ⟨arity, _, call⟩ := bind_eq_ok call
          split at call
          · reject_replay call
          · obtain ⟨dup, _, call⟩ := bind_eq_ok call
            split at call
            · reject_replay call
            · obtain ⟨⟨typeRef, kindStart⟩, typeAt, call⟩ := bind_eq_ok call
              cases typeRef with
              | Err err => cases Result.ok_injective call
              | Ok typeRef =>
                unpack_replay call
                obtain ⟨⟨kindTag, kindBody⟩, kindAt, call⟩ := bind_eq_ok call
                cases kindTag with
                | Err err => cases Result.ok_injective call
                | Ok kindTag =>
                  unpack_replay call
                  obtain ⟨generated, _, call⟩ := bind_eq_ok call
                  split at call
                  · reject_replay call
                  · obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨allowOwnBlock, _, call⟩ := bind_eq_ok call
                    obtain ⟨ty, tyAt, call⟩ := bind_eq_ok call
                    cases ty with
                    | Err err => cases Result.ok_injective call
                    | Ok ty =>
                      obtain ⟨operands, paramsWire, paramReads, handles⟩ := read_payload_names paramsAt
                      have unsafeWire := reader_flag_fields unsafeAt
                      have partialWire := reader_flag_fields partialAt
                      have typeWire := readRow_of_raw (reader_row_fields typeAt)
                      simp only [reads] at unsafeWire partialWire paramsWire typeWire
                      refine ⟨unsafeFlag, partialFlag, params, operands, typeRef, kindStart, kindBody,
                        kindTag, allowOwnBlock, ty, ?_, kindAt, paramReads, handles, tyAt, ?_⟩
                      · simp [reads, readPayloadHeader, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                          unsafeWire, partialWire, paramsWire, typeWire]
                      · unpack_replay call
                        obtain ⟨readKind, readKindAt, call⟩ := bind_eq_ok call
                        cases readKind with
                        | inr stopped =>
                          cases Result.ok_injective call
                          reject_replay readKindAt
                          all_goals
                            cases Result.ok_injective readKindAt
                            exact (declaration_loop_not_ok block row tail _ _ _ _ _ _ _ _ _ _ _
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).elim
                        | inl tagged =>
                          rcases tagged with ⟨_, physicalKind⟩
                          unpack_replay call
                          obtain ⟨⟨identityTag, _⟩, _, call⟩ := bind_eq_ok call
                          cases identityTag with
                          | Err err => cases Result.ok_injective call
                          | Ok identityTag =>
                            unpack_replay call
                            obtain ⟨readId, readIdAt, call⟩ := bind_eq_ok call
                            cases readId with
                            | inr stopped =>
                              cases Result.ok_injective call
                              reject_replay readIdAt
                            | inl found =>
                              rcases found with ⟨_, identity⟩
                              unpack_replay call
                              obtain ⟨_, _, call⟩ := bind_eq_ok call
                              obtain ⟨accepted, _, call⟩ := bind_eq_ok call
                              cases accepted with
                              | inl _ => unpack_replay call; reject_replay call
                              | inr approved =>
                                rcases approved with ⟨storedKind, allowed⟩
                                unpack_replay call
                                split at call
                                · obtain ⟨_, _, call⟩ := bind_eq_ok call
                                  split at call
                                  · obtain ⟨key, keyAt, call⟩ := bind_eq_ok call
                                    obtain ⟨_, _, call⟩ := bind_eq_ok call
                                    cases Result.ok_injective call
                                    exact ⟨keyAt, rfl, rfl, rfl, rfl⟩
                                  · reject_replay call
                                · reject_replay call

set_option maxHeartbeats 600000 in
-- The extracted declaration reader puts its early returns in nested result sums.
/-- The artifact reader returns a quotient declaration only in a single group, with both safety
flags clear and no identity. -/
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

private theorem wrapping_add_zero (n : Usize) : n.wrapping_add 0#usize = n := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq]
  change (n.val + 0) % _ = n.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt n.hSize

private theorem wrapping_zero_add_one : (0#usize : Usize).wrapping_add 1#usize = 1#usize := by
  apply UScalar.eq_of_val_eq
  exact (Usize.wrapping_add_val_eq 0#usize 1#usize).trans (Nat.mod_eq_of_lt (1#usize : Usize).hSize)

private theorem singleton_insert {dir : parse.artifact.decls.Directory}
    {rows : alloc.vec.Vec env.Decl} {row : env.Decl} {before : parse.Input}
    {reader : parse.artifact.wire.Reader} {start : Usize}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)}
    (onlyRow : rows.val = [row])
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 dir rows before reader start
      0#usize = ok out) :
    match out with
    | .inl (after, tail) =>
      tail = reader ∧ ∃ env' display,
        env.Environment.insert before.env row = ok (core.result.Result.Ok (), env') ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) dir.display start = ok display ∧
        parse.views.Input.register_artifact_declaration { before with env := env' }
          row.name display = ok after
    | .inr (.Err _, _, _) => True
    | .inr (.Ok _, _, _) => False := by
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
  obtain ⟨⟨found, remaining⟩, popped, call⟩ := bind_eq_ok call
  have poppedOnly : found = some row ∧ remaining.val = [] := by
    unfold alloc.vec.Vec.pop at popped
    simp only [onlyRow] at popped
    cases Result.ok_injective popped
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, empty⟩ := poppedOnly
  dsimp! only at call
  obtain ⟨⟨status, env'⟩, inserted, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call; trivial
  | Ok _ =>
    dsimp! only at call
    obtain ⟨index, added, call⟩ := bind_eq_ok call
    obtain ⟨display, displayAt, call⟩ := bind_eq_ok call
    obtain ⟨registered, registeredAt, call⟩ := bind_eq_ok call
    obtain ⟨next, _, call⟩ := bind_eq_ok call
    rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
    obtain ⟨⟨found, _⟩, popped, call⟩ := bind_eq_ok call
    have nothing : found = none := by
      unfold alloc.vec.Vec.pop at popped
      simp only [empty] at popped
      exact ((Prod.mk.inj (Result.ok_injective popped)).1).symm
    subst found
    cases Result.ok_injective call
    have indexAt : index = start := by
      simp only [lift, wrapping_add_zero] at added
      exact (Result.ok_injective added).symm
    subst index
    exact ⟨rfl, env', display, inserted, displayAt, registeredAt⟩

set_option maxHeartbeats 600000 in
-- The single-member specialization eliminates the other generated group branches.
/-- Replay reads the member once, validates a quotient with the directory display slot
and inserts and registers that same row. -/
theorem single_block_calls {block : parse.artifact.decls.BlockReader} {before after : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {start : Usize}
    (call : block.read_block before reader .Single 1#usize start = ok (.Ok (), after, tail)) :
    ∃ row checked count env' display,
      block.declaration before reader .Single start = ok (.Ok row, tail) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = ok display ∧
      (∀ tag, row.kind = .Quot tag →
        row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none ∧
        quotient.check_replayed before row display = ok (.Ok (), checked)) ∧
      env.Environment.insert checked.env row = ok (core.result.Result.Ok (), env') ∧
      parse.views.Input.register_artifact_declaration { checked with count, env := env' }
        row.name display = ok after := by
  unfold parse.artifact.decls.BlockReader.read_block at call
  rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
  have one : (0#usize : Usize) < 1#usize := by decide
  simp only [one, ↓reduceIte] at call
  obtain ⟨index, added, call⟩ := bind_eq_ok call
  have sameIndex : index = start := by
    simp only [lift, wrapping_add_zero] at added
    exact (Result.ok_injective added).symm
  subst index
  obtain ⟨⟨status, payloadTail⟩, decoded, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok row =>
    dsimp! only at call
    obtain ⟨rows, pushed, call⟩ := bind_eq_ok call
    obtain ⟨next, nextAt, call⟩ := bind_eq_ok call
    have nextOne : next = 1#usize := by
      have added := (Result.ok_injective nextAt).symm
      exact added.trans wrapping_zero_add_one
    subst next
    rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
    simp only [lt_irrefl, ↓reduceIte] at call
    simp [parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq,
      parse.artifact.decls.Group.read_discriminant, lift, bind_ok] at call
    have singleRow : rows.val = [row] := by
      simp [alloc.vec.Vec.push, alloc.vec.Vec.new] at pushed
      split at pushed
      · cases Result.ok_injective pushed
        rfl
      · simp at pushed
    obtain ⟨first, firstAt, call⟩ := bind_eq_ok call
    have actual : first = row := by
      simp [alloc.vec.Vec.index_usize, singleRow] at firstAt
      exact firstAt.symm
    subst first
    obtain ⟨isQuot, tested, call⟩ := bind_eq_ok call
    obtain ⟨stage, checkedAt, call⟩ := bind_eq_ok call
    have ready : ∃ checked, stage = .inl (block.directory, checked) ∧
        ∀ tag, row.kind = .Quot tag → ∃ display,
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = ok display ∧
          quotient.check_replayed before row display = ok (.Ok (), checked) := by
      cases round : row.kind <;> rw [round] at tested <;> cases Result.ok_injective tested
      all_goals try (solve | exact ⟨before, (Result.ok_injective checkedAt).symm, by simp⟩)
      simp only [↓reduceIte] at checkedAt
      obtain ⟨display, displayAt, checkedAt⟩ := bind_eq_ok checkedAt
      obtain ⟨⟨status, checked⟩, primitive, checkedAt⟩ := bind_eq_ok checkedAt
      cases status with
      | Ok _ =>
        exact ⟨checked, (Result.ok_injective checkedAt).symm, fun _ _ => ⟨display, displayAt, primitive⟩⟩
      | Err _ =>
        cases Result.ok_injective checkedAt
        simp only [bind_ok] at call
        cases Result.ok_injective call
    obtain ⟨checked, rfl, checkQuot⟩ := ready
    simp only [bind_ok] at call
    obtain ⟨status, _, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | Ok count =>
      dsimp! only at call
      obtain ⟨inserted, installedAt, call⟩ := bind_eq_ok call
      have onlyRow :
          ((alloc.vec.Vec.deref_mut rows).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut rows).1)).val =
          [row] := by
        simp only [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse,
          Slice.from_val]
        simpa [alloc.vec.Vec.val] using singleRow
      have installed := singleton_insert onlyRow installedAt
      cases inserted with
      | inr stopped =>
        cases Result.ok_injective call
        exact installed.elim
      | inl success =>
        rcases success with ⟨out, rest⟩
        cases Result.ok_injective call
        obtain ⟨rfl, env', display, inserted, displayAt, registered⟩ := installed
        refine ⟨row, checked, count, env', display, decoded, displayAt, ?_, inserted, registered⟩
        intro tag tagged
        obtain ⟨other, otherAt, checked⟩ := checkQuot tag tagged
        rw [displayAt] at otherAt
        cases Result.ok_injective otherAt
        obtain ⟨_, safe, total, noIdentity⟩ := replayed_quotient_row_shape decoded tagged
        exact ⟨safe, total, noIdentity, checked⟩

end Layered.Check.ModuleCodec
