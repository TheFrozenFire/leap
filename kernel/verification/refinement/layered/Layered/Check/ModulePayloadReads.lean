import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleTermReads

/-! # Declaration payload reads in section order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)

namespace Layered.Check.ModuleCodec

/-- Declaration reads follow the reserving directory's flattened indices. The
whole block is decoded against the input at its predecessor. -/
inductive DeclarationReads
    (block : parse.artifact.decls.BlockReader) (input : parse.Input)
    (group : parse.artifact.decls.Group) (start : Usize) :
    Usize → parse.artifact.wire.Reader → List env.Decl → parse.artifact.wire.Reader → Prop
  | nil {index reader} : DeclarationReads block input group start index reader [] reader
  | cons {index reader middle tail row rows}
      (read : block.declaration input reader group (start.wrapping_add index) = ok (.Ok row, middle))
      (rest : DeclarationReads block input group start (index.wrapping_add 1#usize) middle rows tail) :
    DeclarationReads block input group start index reader (row :: rows) tail

-- Use the same extracted function at the decode boundary to retain all of its
-- group-specific checks, including successful mutual reconsideration.
private theorem block_payload_loop {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {group : parse.artifact.decls.Group} {size start : Usize} {out : parse.Input}
    {tail : parse.artifact.wire.Reader} :
    ∀ index reader declarations,
      index.val ≤ size.val →
      parse.artifact.decls.BlockReader.read_block_loop0 block block.block input reader group size start
        declarations index = ok (.Ok (), out, tail) →
      ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
        decoded.length = size.val - index.val ∧
        DeclarationReads block input group start index reader decoded after ∧
        complete.val = declarations.val ++ decoded ∧
        parse.artifact.decls.BlockReader.read_block_loop0 block block.block input after group size start
          complete size = ok (.Ok (), out, tail) := by
  intro index reader declarations within
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index reader declarations with
  | h remaining ih =>
    intro call
    by_cases more : index.val < size.val
    · have hstep := call
      rw [parse.artifact.decls.BlockReader.read_block_loop0.eq_def] at hstep
      have test : index < size := more
      simp only [test, ↓reduceIte, lift, bind_ok] at hstep
      obtain ⟨⟨status, middle⟩, read, hstep⟩ := bind_eq_ok hstep
      cases status with
      | Err _ => cases Result.ok_injective hstep
      | Ok row =>
        obtain ⟨extended, pushed, hstep⟩ := bind_eq_ok hstep
        let next := index.wrapping_add 1#usize
        have advance : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have smaller : size.val - next.val < remaining := by omega
        obtain ⟨decoded, after, complete, len, readRest, membersAt, finalized⟩ :=
          ih _ smaller next middle extended (by omega) rfl hstep
        refine ⟨row :: decoded, after, complete, by simp only [List.length_cons]; omega,
          .cons read readRest, ?_, finalized⟩
        rw [membersAt, vec_push_val pushed, List.append_assoc, List.singleton_append]
    · have atEnd : index = size := UScalar.eq_of_val_eq (by omega)
      subst index
      exact ⟨[], reader, declarations, (Nat.sub_self _).symm.trans measured, .nil, by simp, call⟩

/-- Successful replay reads a complete block before publishing any member from
that block. The following phase receives the ordered list returned by those reads. -/
theorem read_block_payloads {block : parse.artifact.decls.BlockReader}
    {input output : parse.Input} {group : parse.artifact.decls.Group} {size start : Usize}
    {reader tail : parse.artifact.wire.Reader}
    (call : block.read_block input reader group size start = ok (.Ok (), output, tail)) :
    ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
      decoded.length = size.val ∧ DeclarationReads block input group start 0#usize reader decoded after ∧
      complete.val = decoded ∧
      parse.artifact.decls.BlockReader.read_block_loop0 block block.block input after group size start
        complete size = ok (.Ok (), output, tail) := by
  obtain ⟨decoded, after, complete, len, trace, members, finished⟩ :=
    block_payload_loop 0#usize reader (alloc.vec.Vec.new env.Decl) (by scalar_tac) call
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.new,
    alloc.vec.Vec.from_val, List.nil_append] at len members
  exact ⟨decoded, after, complete, len, trace, members, finished⟩

/-- Per-block declaration traces at the exact input and output of each
successful publication in the receiver. -/
inductive PayloadBlocksRead (imports : Slice parse.artifact.InstalledRows)
    (needs : Slice parse.artifact.arena.Needs) (rows : parse.artifact.arena.Rows)
    (directory : parse.artifact.decls.Directory) :
    Usize → Usize → parse.Input → parse.artifact.wire.Reader → List (List env.Decl) →
    parse.Input → parse.artifact.wire.Reader → Prop
  | nil {index block input reader} :
    PayloadBlocksRead imports needs rows directory index block input reader [] input reader
  | cons {index block input reader group size ordinal decoded after complete
      next middle rest out tail}
      (groupAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice parse.artifact.decls.Group) directory.groups block = ok group)
      (sizeAt : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Usize) directory.sizes block = ok size)
      (numbered : parse.artifact.wire.index32 (block.wrapping_add 1#usize) = ok (.Ok ordinal))
      (memberCount : decoded.length = size.val)
      (read : DeclarationReads ⟨imports, rows, needs, directory, ordinal⟩
        input group index 0#usize reader decoded after)
      (decodedAt : complete.val = decoded)
      (publication : parse.artifact.decls.BlockReader.read_block_loop0
        ⟨imports, rows, needs, directory, ordinal⟩ ordinal input after group size index complete size =
        ok (.Ok (), next, middle))
      (following : PayloadBlocksRead imports needs rows directory (index.wrapping_add size)
        (block.wrapping_add 1#usize) next middle rest out tail) :
    PayloadBlocksRead imports needs rows directory index block input reader (decoded :: rest) out tail

private theorem read_payload_blocks_loop
    (imports : Slice parse.artifact.InstalledRows) (needs : Slice parse.artifact.arena.Needs)
    (rows : parse.artifact.arena.Rows) (directory : parse.artifact.decls.Directory)
    (out : parse.Input) (tail : parse.artifact.wire.Reader) :
    ∀ index block input reader,
      parse.artifact.decls.read_blocks_loop imports needs input reader rows directory index block =
        ok (.Ok (), out, tail) →
      ∃ declarations, declarations.length = directory.groups.val.length - block.val ∧
        PayloadBlocksRead imports needs rows directory index block input reader declarations out tail := by
  intro index block input reader
  generalize measured : directory.groups.val.length - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index block input reader with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.read_blocks_loop] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨group, groupAt, call⟩ := bind_eq_ok call
      obtain ⟨size, sizeAt, call⟩ := bind_eq_ok call
      obtain ⟨number, numbered, call⟩ := bind_eq_ok call
      cases number with
      | Err _ => cases Result.ok_injective call
      | Ok ordinal =>
        obtain ⟨⟨status, next, middle⟩, published, call⟩ := bind_eq_ok call
        cases status with
        | Err _ => cases Result.ok_injective call
        | Ok _ =>
          let nextBlock := block.wrapping_add 1#usize
          have advance : nextBlock.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have within : block.val < directory.groups.val.length := by simpa using more
          have shorter : directory.groups.val.length - nextBlock.val < remaining := by omega
          obtain ⟨rest, len, follows⟩ := ih _ shorter _ nextBlock next middle rfl call
          obtain ⟨decoded, after, complete, count, read, recorded, publication⟩ := read_block_payloads published
          exact ⟨decoded :: rest, by simp only [List.length_cons, len]; omega,
            .cons groupAt sizeAt numbered count read recorded publication follows⟩
    · rename_i done
      cases Result.ok_injective call
      have past : directory.groups.val.length ≤ block.val := by simpa using Nat.le_of_not_gt done
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

/-- An accepted section supplies the ordered payload reads and the exact
publication call for every directory block. -/
theorem read_blocks_payloads {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {rows : parse.artifact.arena.Rows} {directory : parse.artifact.decls.Directory}
    {input output : parse.Input} {reader tail : parse.artifact.wire.Reader}
    (call : parse.artifact.decls.read_blocks input reader imports rows directory needs =
      ok (.Ok (), output, tail)) :
    ∃ declarations, declarations.length = directory.groups.val.length ∧
      PayloadBlocksRead imports needs rows directory 0#usize 0#usize input reader declarations output tail := by
  obtain ⟨declarations, len, trace⟩ :=
    read_payload_blocks_loop imports needs rows directory output tail 0#usize 0#usize input reader call
  exact ⟨declarations, by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using len, trace⟩

/-- The declaration payload loop starts exactly where the successful term
table read leaves the input cursor. -/
theorem ReaderBinds.payload_calls {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ declarations, declarations.length = call.replay.directory.groups.val.length ∧
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
        call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
        declarations call.replayed call.replay.finalTail :=
  read_blocks_payloads call.replay.readBlocks

end Layered.Check.ModuleCodec
