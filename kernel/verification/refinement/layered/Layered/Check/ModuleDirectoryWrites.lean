import Layered.Check.ModuleWriterAssembly
import Layered.Check.ModuleReader

/-! # Declaration members emitted by the section writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev EarlierMembers :=
  std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global

private noncomputable abbrev lookupEarlier (earlier : EarlierMembers) (key : U32) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 earlier key

private noncomputable abbrev rememberEarlier (earlier : EarlierMembers) (key : U32) (index : Usize) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher earlier key index

def MemberParent (input : parse.Input) (earlier : EarlierMembers) (member : U32)
    (kind : env.Kind) (parent : Option Usize) : Prop :=
  match kind with
  | .Recursor .. =>
    ∃ key suffix index, env.Environment.name_key input.env member = ok (.Str key suffix) ∧
      lookupEarlier earlier key = ok (some index) ∧ parent = some index
  | _ => parent = none

private abbrev BlockResult :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
    parse.artifact.wire.Writer × parse.artifact.wire.Writer

private abbrev BlockLoopResult := BlockResult ⊕
  (parse.artifact.arena.Encoder × parse.artifact.wire.Writer × parse.artifact.wire.Writer)

inductive ParentWrite : Option Usize → parse.artifact.wire.Writer → parse.artifact.wire.Writer → Prop
  | none {before after} (flag : before.flag false = ok after) : ParentWrite none before after
  | some {before flagEnd after index word}
      (flag : before.flag true = ok flagEnd)
      (narrowed : parse.artifact.wire.index32 index = ok (.Ok word))
      (written : flagEnd.u32 word = ok after) : ParentWrite (some index) before after

/-- The directory and payload loops use the same fetched declaration for
display, parameter count and serialized fields. -/
inductive MemberWrites (input : parse.Input) : EarlierMembers → Usize →
    parse.artifact.arena.Encoder → parse.artifact.wire.Writer → parse.artifact.wire.Writer →
    List U32 → parse.artifact.arena.Encoder → parse.artifact.wire.Writer → parse.artifact.wire.Writer → Prop
  | nil {earlier index encoder directory payload} :
      MemberWrites input earlier index encoder directory payload [] encoder directory payload
  | cons {earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier}
      (fetched : env.Environment.get input.env member = ok (.Ok row))
      (spelling : parse.views.Input.committed_display_name input member = ok display)
      (relocatable : parse.artifact.decls.check_relocation input display member = ok (.Ok ()))
      (namedAt : encoder.name display = ok (.Ok reference, named))
      (displayAt : directory.row reference = ok displayEnd)
      (parentOf : MemberParent input earlier member row.kind parent)
      (parentAt : ParentWrite parent displayEnd parentEnd)
      (arityAt : parentEnd.count (alloc.vec.Vec.len row.params) = ok (.Ok (), nextDirectory))
      (payloadAt : parse.artifact.decls.write_decl named payload row = ok (.Ok (), nextEncoder, nextPayload))
      (registered : rememberEarlier earlier member index = ok (prior, nextEarlier))
      (rest : MemberWrites input nextEarlier (index.wrapping_add 1#usize) nextEncoder nextDirectory nextPayload
        members final outDir outPayload) :
      MemberWrites input earlier index encoder directory payload (member :: members) final outDir outPayload

private def memberWritesResult (input : parse.Input) (earlier : EarlierMembers) (index : Usize)
    (encoder : parse.artifact.arena.Encoder)
    (directory payload : parse.artifact.wire.Writer) (members : List U32) : BlockLoopResult → Prop
  | .inl (.Ok (), _, _, _) => False
  | .inl (.Err _, _, _, _) => True
  | .inr (final, outDir, outPayload) =>
    MemberWrites input earlier index encoder directory payload members final outDir outPayload

open Lean.Parser.Tactic in
local macro "unpack_member " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

set_option maxHeartbeats 600000 in
-- Invert the nested result and sum cases of the extracted member loop.
private theorem write_block_loop_members (names : Slice U32) :
    ∀ input encoder directory payload row group earlier index first saved result,
      parse.artifact.decls.write_block_loop names input encoder directory payload row group
        earlier index first saved = ok result →
      memberWritesResult input earlier index encoder directory payload (names.val.drop index.val) result := by
  partial_induct parse.artifact.decls.write_block_loop
  intro rec ih input encoder directory payload row group earlier index first saved result call
  dsimp only at call
  split at call
  · obtain ⟨member, selected, call⟩ := bind_eq_ok call
    obtain ⟨found, fetched, call⟩ := bind_eq_ok call
    cases found with
    | Err err =>
      simp only [bind_ok] at call
      cases Result.ok_injective call
      trivial
    | Ok value =>
      unpack_member call
      obtain ⟨display, spelling, call⟩ := bind_eq_ok call
      obtain ⟨valid, relocated, call⟩ := bind_eq_ok call
      cases valid with
      | Err err =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok accepted =>
        cases accepted
        unpack_member call
        obtain ⟨⟨named, nextEncoder⟩, namedAt, call⟩ := bind_eq_ok call
        cases named with
        | Err err =>
          simp only [bind_ok] at call
          cases Result.ok_injective call
          trivial
        | Ok reference =>
          unpack_member call
          obtain ⟨displayEnd, displayAt, call⟩ := bind_eq_ok call
          obtain ⟨⟨kind, needsParent⟩, chosenKind, call⟩ := bind_eq_ok call
          have sameKind : kind = value.kind := by
            cases h : value.kind <;> simp only [h] at chosenKind <;>
              exact (congrArg Prod.fst (Result.ok_injective chosenKind)).symm
          subst kind
          unpack_member call
          obtain ⟨link, linkAt, call⟩ := bind_eq_ok call
          cases link with
          | inr stopped =>
            rcases stopped with ⟨status, _, _, _⟩
            unpack_member call
            cases Result.ok_injective call
            cases status with
            | Err err => trivial
            | Ok done =>
              cases done
              change False
              split at linkAt
              · obtain ⟨key, _, linkAt⟩ := bind_eq_ok linkAt
                cases key
                all_goals unpack_member linkAt
                all_goals try
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  cases Result.ok_injective linkAt
                case Str =>
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  obtain ⟨selected, _, linkAt⟩ := bind_eq_ok linkAt
                  cases selected with
                  | Err err =>
                    unpack_member linkAt
                    obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                    cases Result.ok_injective linkAt
                  | Ok _ => cases Result.ok_injective linkAt
              · cases Result.ok_injective linkAt
          | inl parent =>
            have parentOf : MemberParent input earlier member value.kind parent := by
              cases atKind : value.kind
              all_goals rw [atKind] at chosenKind
              all_goals
                obtain ⟨_, needsParentAt⟩ := Prod.mk.inj (Result.ok_injective chosenKind)
                rw [← needsParentAt] at linkAt
                unpack_member linkAt
              all_goals try
                have noneAt := Sum.inl.inj (Result.ok_injective linkAt)
                cases noneAt
                exact rfl
              case Recursor =>
                obtain ⟨key, keyAt, linkAt⟩ := bind_eq_ok linkAt
                cases key
                all_goals unpack_member linkAt
                all_goals try
                  obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                  cases Result.ok_injective linkAt
                case Str key suffix =>
                  obtain ⟨found, lookup, linkAt⟩ := bind_eq_ok linkAt
                  obtain ⟨selected, required, linkAt⟩ := bind_eq_ok linkAt
                  cases selected with
                  | Err err =>
                    unpack_member linkAt
                    obtain ⟨_, _, linkAt⟩ := bind_eq_ok linkAt
                    cases Result.ok_injective linkAt
                  | Ok index =>
                    have atParent := Sum.inl.inj (Result.ok_injective linkAt)
                    cases found with
                    | none =>
                      unfold core.option.Option.ok_or at required
                      cases Result.ok_injective required
                    | some expected =>
                      unfold core.option.Option.ok_or at required
                      cases core.result.Result.Ok.inj (Result.ok_injective required)
                      exact ⟨key, suffix, index, keyAt, lookup, atParent.symm⟩
            unpack_member call
            obtain ⟨flagEnd, flagAt, call⟩ := bind_eq_ok call
            obtain ⟨parentResult, parentAt, call⟩ := bind_eq_ok call
            have parentWritten : match parentResult with
                | .inl done => ParentWrite parent displayEnd done
                | .inr (.Ok (), _, _, _) => False
                | .inr (.Err _, _, _, _) => True := by
              cases parent with
              | none =>
                cases Result.ok_injective parentAt
                exact .none flagAt
              | some index =>
                dsimp! only at parentAt
                obtain ⟨value, narrowed, parentAt⟩ := bind_eq_ok parentAt
                cases value with
                | Err err => cases Result.ok_injective parentAt; trivial
                | Ok word =>
                  obtain ⟨_, written, parentAt⟩ := bind_eq_ok parentAt
                  cases Result.ok_injective parentAt
                  exact .some flagAt narrowed written
            cases parentResult with
            | inr rejected =>
              rcases rejected with ⟨status, _, _, _⟩
              cases status <;> simp only [bind_ok] at call <;>
                cases Result.ok_injective call <;> exact parentWritten
            | inl parentEnd =>
              unpack_member call
              obtain ⟨⟨status, arityEnd⟩, arityAt, call⟩ := bind_eq_ok call
              cases status with
              | Err err =>
                simp only [bind_ok] at call
                cases Result.ok_injective call
                trivial
              | Ok _ =>
                unpack_member call
                obtain ⟨⟨written, _, _⟩, payloadAt, call⟩ := bind_eq_ok call
                cases written with
                | Err err =>
                  simp only [bind_ok] at call
                  cases Result.ok_injective call
                  trivial
                | Ok _ =>
                  unpack_member call
                  obtain ⟨⟨_, _⟩, registered, call⟩ := bind_eq_ok call
                  simp only [bind_ok] at call
                  let nextIndex := index.wrapping_add 1#usize
                  obtain ⟨within, memberAt⟩ := slice_index_val selected
                  have advanced : nextIndex.val = index.val + 1 :=
                    usize_wrapping_succ_val index within (by scalar_tac)
                  have rest := ih _ _ _ _ _ _ _ _ _ _ _ call
                  cases result with
                  | inl stopped =>
                    rcases stopped with ⟨status, _, _, _⟩
                    cases status <;> exact rest
                  | inr final =>
                    rcases final with ⟨_, _, _⟩
                    change MemberWrites _ _ _ _ _ _ _ _ _ _ at rest ⊢
                    rw [List.drop_eq_getElem_cons within, ← memberAt, ← advanced]
                    exact .cons fetched spelling relocated namedAt displayAt parentOf parentWritten arityAt payloadAt registered rest
  · rename_i done
    cases Result.ok_injective call
    have past : names.val.length ≤ index.val := by
      have bounds := le_of_not_gt done
      change (Slice.len names).val ≤ index.val at bounds
      simpa only [Slice.len_val] using bounds
    change MemberWrites _ _ _ _ _ _ _ _ _ _
    rw [List.drop_eq_nil_of_le past]
    exact .nil

/-- The committed block emits its submitted members in physical directory order. -/
theorem write_block_members {input : parse.Input} {names : Slice U32}
    {address : Array U8 32#usize} {encoder final : parse.artifact.arena.Encoder}
    {directory payload outputDirectory outputPayload : parse.artifact.wire.Writer}
    (call : parse.artifact.decls.write_block input names address encoder directory payload =
      ok (.Ok (), final, outputDirectory, outputPayload)) :
    ∃ header earlier,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
        U32 Usize rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok earlier ∧
      MemberWrites input earlier 0#usize encoder { bytes := header } payload names.val final outputDirectory
        outputPayload := by
  obtain ⟨first, row, kind, group, _, _, _, header, earlier, _, _, _, _, _, _, empty, result, loop, returned⟩ :=
    write_block_header call
  have members := write_block_loop_members names input encoder { bytes := header } payload
    { row with kind } group earlier 0#usize first encoder.input result loop
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact members.elim
  | inr final =>
    rcases final with ⟨_, _, _⟩
    cases Result.ok_injective returned
    exact ⟨header, earlier, empty, by simpa only [memberWritesResult, show (0#usize).val = 0 from rfl, List.drop_zero] using members⟩

private theorem writer_flag_bytes {before after : parse.artifact.wire.Writer} {flag : Bool}
    (written : before.flag flag = ok after) :
    writerBytes after = writerBytes before ++ [if flag then 1 else 0] := by
  cases flag
  · have write : before.byte 0#u8 = ok after := by
      simpa [parse.artifact.wire.Writer.flag, core.convert.num.FromU8Bool.from, lift, bind_ok] using written
    simp [writerBytes, write_byte_bytes write]
  · have write : before.byte 1#u8 = ok after := by
      simpa [parse.artifact.wire.Writer.flag, core.convert.num.FromU8Bool.from, lift, bind_ok] using written
    simp [writerBytes, write_byte_bytes write]

private theorem ParentWrite.decoded {parent : Option Usize} {before after : parse.artifact.wire.Writer}
    (write : ParentWrite parent before after) :
    ∃ bytes,
      writerBytes after = writerBytes before ++ bytes ∧
      ∀ tail, reads (do
        let hasParent ← readFlag
        if hasParent then Option.some <$> readU32 else pure Option.none)
        (bytes ++ tail) (parent.map UScalar.val) tail := by
  cases write with
  | none flag =>
    exact ⟨[0], by simpa using writer_flag_bytes flag, fun _ => rfl⟩
  | @some before flagEnd after index word flag narrowed written =>
    let bytes := ((core.num.U32.to_le_bytes word).val.map fun b => UInt8.ofNat b.val)
    have hbytes : writerBytes after = writerBytes flagEnd ++ bytes := by
      simp only [writerBytes, write_u32_bytes written, List.map_append, bytes]
    have lengthEq := index32_value narrowed
    refine ⟨1 :: bytes, ?_, ?_⟩
    · rw [hbytes, writer_flag_bytes flag, List.append_assoc]
      rfl
    · intro tail
      have readWord := writer_u32_fields written tail
      simp only [hbytes, List.drop_left, reads] at readWord
      simp only [List.cons_append, reads, readFlag, readByte, Bind.bind, StateT.bind,
        Pure.pure, StateT.pure, Functor.map, StateT.map, Option.bind_some, ↓reduceIte,
        Option.map_some, readWord, lengthEq]

/-- Every emitted member is decoded by the independent parser, in the order
of the source member vector and with the exact emitted arity and parent. -/
theorem MemberWrites.decoded {input earlier index encoder directory payload members final outDir outPayload}
    (writes : MemberWrites input earlier index encoder directory payload members final outDir outPayload) :
    ∃ bytes fields,
      writerBytes outDir = writerBytes directory ++ bytes ∧
      ∀ suffix, reads (readMany members.length readDirMember) (bytes ++ suffix) fields suffix := by
  induction writes with
  | nil => exact ⟨[], [], by simp, fun _ => rfl⟩
  | @cons earlier index encoder directory payload nextEncoder nextDirectory nextPayload final outDir outPayload
      member members row display named reference displayEnd parent parentEnd prior nextEarlier
      _ _ _ _ displayAt _ parentAt arityAt _ _ _ ih =>
    obtain ⟨rest, fields, outBytes, parsedRest⟩ := ih
    obtain ⟨parentBytes, parentOutput, parsedParent⟩ := parentAt.decoded
    obtain ⟨arity, ordinal, arityWord⟩ := written_count_word arityAt
    let rowBytes := ((core.num.U32.to_le_bytes reference.slot).val ++
      (core.num.U32.to_le_bytes reference.index).val).map (fun b => UInt8.ofNat b.val)
    let arityBytes := (core.num.U32.to_le_bytes arity).val.map (fun b => UInt8.ofNat b.val)
    have displayOutput : writerBytes displayEnd = writerBytes directory ++ rowBytes := by
      simp only [writerBytes, write_row_bytes displayAt, List.map_append, rowBytes]
    have arityOutput : writerBytes nextDirectory = writerBytes parentEnd ++ arityBytes := by
      simp only [writerBytes, write_u32_bytes arityWord, List.map_append, arityBytes]
    refine ⟨rowBytes ++ parentBytes ++ arityBytes ++ rest,
      ⟨wireRow reference, parent.map UScalar.val, arity.val⟩ :: fields, ?_, ?_⟩
    · rw [outBytes, arityOutput, parentOutput, displayOutput]
      simp only [List.append_assoc]
    · intro suffix
      have displayRead := readRow_of_raw (writer_row_fields displayAt
        (parentBytes ++ (arityBytes ++ (rest ++ suffix))))
      simp only [displayOutput, List.drop_left] at displayRead
      have parentRead := parsedParent (arityBytes ++ (rest ++ suffix))
      have arityRead := writer_u32_fields arityWord (rest ++ suffix)
      simp only [arityOutput, List.drop_left, reads] at arityRead
      have remaining := parsedRest suffix
      simp only [reads] at parentRead remaining
      have memberRead :
          reads readDirMember (rowBytes ++ (parentBytes ++ (arityBytes ++ (rest ++ suffix))))
            ⟨wireRow reference, parent.map UScalar.val, arity.val⟩ (rest ++ suffix) := by
        unfold reads readDirMember
        simp only [Bind.bind, StateT.bind, displayRead, Option.bind_some]
        -- The parent parser is the flag read followed by its optional ordinal.
        simp only [Bind.bind, StateT.bind] at parentRead
        cases hasFlag : readFlag (parentBytes ++ (arityBytes ++ (rest ++ suffix))) with
        | none => simp [hasFlag] at parentRead
        | some flag =>
          obtain ⟨flag, afterFlag⟩ := flag
          simp only [hasFlag, Option.bind_some] at parentRead
          cases flag
          · obtain ⟨parentEq, tailEq⟩ := Prod.mk.inj (Option.some.inj parentRead)
            simp [Bind.bind, StateT.bind, Pure.pure, StateT.pure, tailEq, arityRead, parentEq]
          · simp only [↓reduceIte] at parentRead
            cases found : readU32 afterFlag with
            | none => simp [Functor.map, StateT.map, found] at parentRead
            | some data =>
              obtain ⟨parentIndex, tail⟩ := data
              have returned : (some parentIndex, tail) =
                  (parent.map UScalar.val, arityBytes ++ (rest ++ suffix)) := by
                simpa [Functor.map, StateT.map, found] using parentRead
              have sides := Prod.mk.inj returned
              simp [Bind.bind, StateT.bind, Functor.map, StateT.map, found,
                sides.1, sides.2, arityRead, Pure.pure, StateT.pure]
      simp only [reads] at memberRead
      simp only [reads, List.length_cons, readMany, List.append_assoc, Bind.bind, StateT.bind, memberRead,
        remaining, Option.bind_some, Pure.pure, StateT.pure]

end Layered.Check.ModuleCodec
