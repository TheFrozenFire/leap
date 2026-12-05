import Layered.Check.ModuleBinds
import Layered.Check.ModuleTableDecode

/-! # Directory block headers at their wire cursors -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

def groupView : parse.artifact.decls.Group → BlockGroup
  | .Single => .single
  | .Inductive => .inductive
  | .Unsafe => .unsafe
  | .Partial => .partial
  | .BootstrapInductive => .bootstrapInductive

theorem reader_group_fields {r r' : parse.artifact.wire.Reader}
    {provenance : parse.artifact.manifest.Provenance} {group : parse.artifact.decls.Group}
    (call : parse.artifact.decls.Group.read r provenance = ok (.Ok group, r')) :
    reads readGroup (remainingBytes r) (groupView group) (remainingBytes r') ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) := by
  unfold parse.artifact.decls.Group.read at call
  obtain ⟨⟨field, tail⟩, byteRead, call⟩ := bind_eq_ok call
  cases field with
  | Err _ => cases Result.ok_injective call
  | Ok byte =>
    have read := reader_byte_fields byteRead
    change readByte (remainingBytes r) = some (UInt8.ofNat byte.val, remainingBytes tail) at read
    change (match byte with
      | 0#uscalar => ok (core.result.Result.Ok parse.artifact.decls.Group.Single, tail)
      | 1#uscalar => ok (core.result.Result.Ok parse.artifact.decls.Group.Inductive, tail)
      | 2#uscalar => ok (core.result.Result.Ok parse.artifact.decls.Group.Unsafe, tail)
      | 3#uscalar => ok (core.result.Result.Ok parse.artifact.decls.Group.Partial, tail)
      | 4#uscalar => _
      | _ => _) = _ at call
    split at call
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨bootstrap, test, call⟩ := bind_eq_ok call
      cases bootstrap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      | true =>
        simp only [↓reduceIte] at call
        obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        cases core.result.Result.Ok.inj checked
        refine ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl, ?_⟩
        intro _
        cases provenance <;>
          simp [parse.artifact.manifest.Provenance.Insts.CoreCmpPartialEqProvenance.eq,
            parse.artifact.manifest.Provenance.read_discriminant] at test ⊢
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call

private abbrev ReservedKeys :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev DirectoryBlockReturn :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.decls.Directory ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys

private abbrev DirectoryLoopReturn :=
  DirectoryBlockReturn ⊕ (parse.artifact.decls.Directory × parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys)

private def finishDirectoryBlock : DirectoryLoopReturn → Result DirectoryBlockReturn
  | .inl stopped => ok stopped
  | .inr (directory, input, reader, rows, reserved) => ok (.Ok (), directory, input, reader, rows, reserved)

/-- A successful directory block enters the member loop after the actual group,
count and block digest, with the old declaration length as its base index. -/
theorem directory_block_header {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved block provenance =
      ok (.Ok (), after, input', tail, rows', reserved')) :
    ∃ (group : parse.artifact.decls.Group) (size : Usize) (digest : Digest)
      (wireAddress : Array U8 32#usize) (addressBytes : Slice U8)
      (rGroup rCount rDigest : parse.artifact.wire.Reader)
      (groups : alloc.vec.Vec parse.artifact.decls.Group) (sizes : alloc.vec.Vec Usize)
      (result : DirectoryLoopReturn),
      reads readGroup (remainingBytes r) (groupView group) (remainingBytes rGroup) ∧
      reads (readCount 13) (remainingBytes rGroup) size.val (remainingBytes rCount) ∧
      0 < size.val ∧ (group = .Single → size.val = 1) ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) ∧
      reads readDigest (remainingBytes rCount) digest (remainingBytes rDigest) ∧
      digest.toArray = (addressBytes.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes = ok (.Ok wireAddress) ∧
      groups.val = prior.groups.val ++ [group] ∧ sizes.val = prior.sizes.val ++ [size] ∧
      parse.artifact.decls.Directory.read_block_loop imported { prior with groups := groups, sizes := sizes }
        input rDigest rows reserved block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
        0#usize .Single rGroup.remaining rCount.remaining = ok result ∧
      finishDirectoryBlock result = ok (.Ok (), after, input', tail, rows', reserved') := by
  unfold parse.artifact.decls.Directory.read_block at call
  obtain ⟨⟨groupResult, rGroup⟩, readGroup, call⟩ := bind_eq_ok call
  cases groupResult with
  | Err _ => cases Result.ok_injective call
  | Ok group =>
    obtain ⟨⟨sizeResult, rCount⟩, readSize, call⟩ := bind_eq_ok call
    cases sizeResult with
    | Err _ => cases Result.ok_injective call
    | Ok size =>
      change (if size = 0#usize then _ else _) = _ at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · rename_i nonempty
        obtain ⟨single, isSingle, call⟩ := bind_eq_ok call
        have singleIff : single = true ↔ group = .Single := by
          have same := Result.ok_injective isSingle
          cases group <;> simp [parse.artifact.decls.Group.read_discriminant] at same ⊢ <;> simp [← same]
        obtain ⟨step, sizeCheck, call⟩ := bind_eq_ok call
        have ready : step = .inl rCount ∧ (single = true → size.val = 1) := by
          cases single with
          | false => exact ⟨(Result.ok_injective sizeCheck).symm, by simp⟩
          | true =>
            simp only [↓reduceIte] at sizeCheck
            split at sizeCheck
            · obtain ⟨_, _, failed⟩ := bind_eq_ok sizeCheck
              cases (Result.ok_injective failed).symm
              cases Result.ok_injective call
            · rename_i one
              exact ⟨(Result.ok_injective sizeCheck).symm, fun _ => by simpa using one⟩
        obtain ⟨rfl, singletonSize⟩ := ready
        obtain ⟨⟨addressResult, rDigest⟩, readAddress, call⟩ := bind_eq_ok call
        cases addressResult with
        | Err _ => cases Result.ok_injective call
        | Ok addressBytes =>
          change (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes >>= _) = _ at call
          obtain ⟨address, converted, call⟩ := bind_eq_ok call
          change (core.result.Result.map_err
            parse.artifact.decls.Directory.read_block.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared0Str
            address () >>= _) = _ at call
          obtain ⟨checkedAddress, mapped, call⟩ := bind_eq_ok call
          cases checkedAddress with
          | Err _ =>
            obtain ⟨_, _, failed⟩ := bind_eq_ok call
            cases Result.ok_injective failed
          | Ok wireAddress =>
            cases address with
            | Err _ =>
              unfold core.result.Result.map_err at mapped
              obtain ⟨_, _, failed⟩ := bind_eq_ok mapped
              cases Result.ok_injective failed
            | Ok a =>
              have same : a = wireAddress := core.result.Result.Ok.inj (Result.ok_injective mapped)
              subst a
              simp only [mapped, bind_tc_ok] at call
              change (alloc.vec.Vec.push prior.groups group >>= _) = _ at call
              obtain ⟨groups, pushGroup, call⟩ := bind_eq_ok call
              obtain ⟨sizes, pushSize, call⟩ := bind_eq_ok call
              obtain ⟨result, loop, call⟩ := bind_eq_ok call
              obtain ⟨groupRead, bootstrap⟩ := reader_group_fields readGroup
              obtain ⟨digest, bytesEq, readDigest⟩ := reader_digest_fields readAddress
              have nz : 0 < size.val := Nat.pos_of_ne_zero
                (fun h => nonempty (UScalar.eq_of_val_eq h))
              have finish : finishDirectoryBlock result = ok (.Ok (), after, input', tail, rows', reserved') := by
                cases result with
                | inl stopped => exact call
                | inr value =>
                  rcases value with ⟨d, i, r, rows, reserved⟩
                  exact call
              exact ⟨group, size, digest, wireAddress, addressBytes, rGroup, rCount, rDigest, groups, sizes, result,
                groupRead, reader_count_fields (by decide) readSize, nz,
                (fun h => singletonSize (singleIff.mpr h)),
                bootstrap, readDigest, bytesEq, converted, vec_push_val pushGroup, vec_push_val pushSize, loop, finish⟩

private inductive DirectoryParentFields :
    parse.artifact.wire.Reader → Option Nat → parse.artifact.wire.Reader → Prop
  | none {r tail} (flag : r.flag = ok (.Ok false, tail)) : DirectoryParentFields r none tail
  | some {r mid tail word} (flag : r.flag = ok (.Ok true, mid)) (parent : mid.u32 = ok (.Ok word, tail)) :
      DirectoryParentFields r (some word.val) tail

private theorem directory_member_fields {r r₁ r₂ r₃ : parse.artifact.wire.Reader}
    {ref : parse.artifact.wire.Row} {arity : U32} {parent : Option Nat}
    (row : r.row = ok (.Ok ref, r₁)) (readParent : DirectoryParentFields r₁ parent r₂)
    (readArity : r₂.u32 = ok (.Ok arity, r₃)) :
    reads readDirMember (remainingBytes r)
      ⟨⟨UInt32.ofNat ref.slot.val, UInt32.ofNat ref.index.val⟩, parent, arity.val⟩ (remainingBytes r₃) := by
  have display := reader_row_fields row
  have arity := reader_u32_fields readArity
  cases readParent with
  | none flag =>
    have flag := reader_flag_fields flag
    simp only [reads] at display flag arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Pure.pure, StateT.pure, display, flag, arity]
  | some flag parent =>
    have flag := reader_flag_fields flag
    have parent := reader_u32_fields parent
    simp only [reads] at display flag parent arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure, display, flag, parent, arity]

open Lean Elab Tactic Meta in
elab "directory_next_call" h:ident fn:ident : tactic => withMainContext do
  let type ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := type.eq? | throwError "expected a call equation"
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a monadic bind"
  let args := lhs.getAppArgs
  let called := args[args.size - 2]!
  unless called.getAppFn.isConstOf (← realizeGlobalConstNoOverloadWithInfo fn) do
    throwError "different first call"

open Lean Elab Tactic Meta in
elab "directory_next_bind" h:ident : tactic => withMainContext do
  let type ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := type.eq? | throwError "expected a call equation"
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a monadic bind"

local macro "directory_advance " h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | simp only [lift, bind_ok, bind_tc_ok, Aeneas.Std.bind_assoc] at $h:ident
  | split at $h:ident
  | (directory_next_bind $h
     obtain ⟨stepValue, stepAt, $h⟩ := bind_eq_ok $h))

private theorem flag_if_true {r tail : parse.artifact.wire.Reader} {flag : Bool}
    (read : r.flag = ok (.Ok flag, tail)) (tested : flag = true) :
    r.flag = ok (.Ok true, tail) := by simpa only [tested] using read

private theorem flag_if_false {r tail : parse.artifact.wire.Reader} {flag : Bool}
    (read : r.flag = ok (.Ok flag, tail)) (tested : ¬ flag = true) :
    r.flag = ok (.Ok false, tail) := by
  simpa only [Bool.eq_false_of_not_eq_true tested] using read

private theorem prepend_directory_member {r r₁ r₂ r₃ tail : parse.artifact.wire.Reader}
    {ref : parse.artifact.wire.Row} {arity : U32} {count : Nat} {members : List DirMember}
    {parent : Option Nat}
    (row : r.row = ok (.Ok ref, r₁)) (readArity : r₂.u32 = ok (.Ok arity, r₃))
    (rest : reads (readMany count readDirMember) (remainingBytes r₃) members (remainingBytes tail))
    (readParent : DirectoryParentFields r₁ parent r₂) :
    ∃ members', reads (readMany (count + 1) readDirMember) (remainingBytes r) members'
      (remainingBytes tail) := by
  have member := directory_member_fields row readParent readArity
  simp only [reads] at member rest
  refine ⟨⟨⟨UInt32.ofNat ref.slot.val, UInt32.ofNat ref.index.val⟩, parent, arity.val⟩ :: members, ?_⟩
  simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, member, rest]

private def directoryMemberResult (reader : parse.artifact.wire.Reader) (count : Nat) :
    DirectoryLoopReturn → Prop
  | .inl (.Err _, _, _, _, _, _) => True
  | .inl (.Ok (), _, _, _, _, _) => False
  | .inr (_, _, tail, _, _) =>
    ∃ members, reads (readMany count readDirMember) (remainingBytes reader) members (remainingBytes tail)

set_option maxHeartbeats 350000 in
-- The extracted member loop represents each early return with nested sums.
set_option linter.unusedTactic false in
-- The call guards select a bind without modifying the proof state.
private theorem directory_members_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ directory input reader rows reserved block provenance group size address start index g s s1 returned,
      parse.artifact.decls.Directory.read_block_loop imported directory input reader rows reserved
        block provenance group size address start index g s s1 = ok returned →
      directoryMemberResult reader (size.val - index.val) returned := by
  intro directory input reader rows reserved block provenance group size address start index g s s1 returned
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing directory input reader rows reserved block
      provenance group size address start index g s s1 returned with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.Directory.read_block_loop] at call
    split at call
    · rename_i more
      repeat' first
        | (directory_next_call call parse.artifact.wire.Reader.row
           obtain ⟨⟨status, next⟩, displayAt, call⟩ := bind_eq_ok call
           cases status)
        | (directory_next_call call parse.artifact.wire.Reader.flag
           obtain ⟨⟨status, next⟩, flagAt, call⟩ := bind_eq_ok call
           cases status)
        | (directory_next_call call parse.artifact.wire.Reader.u32
           obtain ⟨⟨status, next⟩, wordAt, call⟩ := bind_eq_ok call
           cases status)
        | directory_advance call
      all_goals try (cases Result.ok_injective call; trivial)
      all_goals
        let next := index.wrapping_add 1#usize
        have more : index.val < size.val := more
        have advanced : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have shorter : size.val - next.val < remaining := by omega
        have following := ih _ shorter _ _ _ _ _ _ _ _ _ _ _ next _ _ _ _ rfl call
        rcases returned with error | ⟨out, final, tail, result, seen⟩
        · rcases error with ⟨status, _, _, _, _, _⟩
          cases status <;> exact following
        · obtain ⟨members, rest⟩ := following
          have count : remaining = (size.val - next.val) + 1 := by omega
          change ∃ members', reads (readMany remaining readDirMember) (remainingBytes reader)
            members' (remainingBytes tail)
          rw [count]
          first
          | exact prepend_directory_member displayAt wordAt rest (.none (flag_if_false flagAt ‹_›))
          | exact prepend_directory_member displayAt wordAt rest (.some (flag_if_true flagAt ‹_›) ‹_›)
    · rename_i done
      cases Result.ok_injective call
      have count : remaining = 0 := by
        have bound : size.val ≤ index.val := Nat.le_of_not_gt done
        omega
      change ∃ members, reads (readMany remaining readDirMember) (remainingBytes reader)
        members (remainingBytes reader)
      rw [count]
      exact ⟨[], rfl⟩

/-- The independent block parser consumes the successful directory block at
the exact cursor returned by the member loop. -/
theorem directory_block_fields {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved block provenance =
      ok (.Ok (), after, input', tail, rows', reserved')) :
    ∃ decoded, reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
      decoded (remainingBytes tail) := by
  obtain ⟨group, size, digest, wireAddress, _, rGroup, rCount, rDigest, groups, sizes, result,
    groupField, sizeField, positive, single, bootstrap, digestField, _, _, _, _, loop, returned⟩ :=
    directory_block_header call
  have observed := directory_members_read imported { prior with groups := groups, sizes := sizes }
    input rDigest rows reserved block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
    0#usize .Single rGroup.remaining rCount.remaining result loop
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact observed.elim
  | inr completed =>
    rcases completed with ⟨directory, out, cursor, table, seen⟩
    cases Result.ok_injective returned
    obtain ⟨members, rest⟩ := observed
    have singleGuard : groupView group = .single → size.val = 1 := by
      intro h
      cases group <;> first | exact single rfl | cases h
    have bootstrapGuard : groupView group = .bootstrapInductive →
        provenanceView provenance = .stockBootstrap := by
      intro h
      have tag : group = .BootstrapInductive := by cases group <;> first | rfl | cases h
      rw [bootstrap tag]
      rfl
    change reads (readMany (size.val - (0#usize).val) readDirMember)
      (remainingBytes rDigest) members (remainingBytes tail) at rest
    have zero : (0#usize).val = 0 := rfl
    simp only [reads, zero, Nat.sub_zero] at rest
    simp only [reads] at groupField sizeField digestField
    refine ⟨⟨groupView group, digest, members⟩, ?_⟩
    simp [reads, readDirBlock, Bind.bind, StateT.bind, Pure.pure, StateT.pure, groupField, sizeField,
      guard, positive, ite_eq_left singleGuard, ite_eq_left bootstrapGuard, digestField, rest]

private abbrev ReadDirectoryResult :=
  core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic) ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows

private abbrev DirectoryReadLoopReturn :=
  ReadDirectoryResult ⊕ (parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows)

private def directoryReadLoopFields (provenance : parse.artifact.manifest.Provenance)
    (reader : parse.artifact.wire.Reader) (count : Nat) : DirectoryReadLoopReturn → Prop
  | .inl (.Err _, _, _, _) => True
  | .inl (.Ok _, _, _, _) => False
  | .inr (_, _, tail, _) =>
    ∃ blocks, reads (readMany count (readDirBlock (provenanceView provenance))) (remainingBytes reader)
      blocks (remainingBytes tail)

private theorem directory_blocks_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ input reader rows provenance count directory reserved block returned,
      parse.artifact.decls.read_directory_loop imported input reader rows provenance count directory reserved
        block = ok returned →
      directoryReadLoopFields provenance reader (count.val - block.val) returned := by
  intro input reader rows provenance count directory reserved block returned
  generalize measured : count.val - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows provenance count
      directory reserved block returned with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.read_directory_loop] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨number, indexed, call⟩ := bind_eq_ok call
      cases number with
      | Err _ =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok number =>
        obtain ⟨step, readStep, call⟩ := bind_eq_ok call
        obtain ⟨⟨status, out, middle, nextReader, nextRows, nextReserved⟩, readBlock, readStep⟩ :=
          bind_eq_ok readStep
        cases status with
        | Err _ =>
          cases Result.ok_injective readStep
          cases Result.ok_injective call
          trivial
        | Ok accepted =>
          cases accepted
          cases Result.ok_injective readStep
          let next := block.wrapping_add 1#usize
          have more : block.val < count.val := more
          have advanced : next.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have shorter : count.val - next.val < remaining := by omega
          have rest := ih _ shorter middle nextReader nextRows provenance count out nextReserved next
            returned rfl call
          cases returned with
          | inl stopped =>
            rcases stopped with ⟨status, _, _, _⟩
            cases status <;> exact rest
          | inr complete =>
            rcases complete with ⟨out, input', tail, rows'⟩
            obtain ⟨blocks, readRest⟩ := rest
            obtain ⟨decoded, fields⟩ := directory_block_fields readBlock
            have len : remaining = (count.val - next.val) + 1 := by omega
            change ∃ blocks', reads (readMany remaining (readDirBlock (provenanceView provenance)))
              (remainingBytes reader) blocks' (remainingBytes tail)
            rw [len]
            simp only [reads] at fields readRest
            exact ⟨decoded :: blocks, by
              simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, fields, readRest]⟩
    · rename_i done
      cases Result.ok_injective call
      have empty : remaining = 0 := by
        have bound : count.val ≤ block.val := Nat.le_of_not_gt done
        omega
      change ∃ blocks, reads (readMany remaining (readDirBlock (provenanceView provenance))) (remainingBytes reader)
        blocks (remainingBytes reader)
      rw [empty]
      exact ⟨[], rfl⟩

/-- A successful directory read parses the same counted block sequence and
leaves the cursor at the first byte of the term table. -/
theorem directory_reads {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = ok (.Ok directory, output, tail, rows')) :
    ∃ blocks, reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
      blocks (remainingBytes tail) := by
  unfold parse.artifact.decls.read_directory at call
  obtain ⟨⟨status, afterCount⟩, countCall, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨reserved, allocated, call⟩ := bind_eq_ok call
    obtain ⟨result, loop, call⟩ := bind_eq_ok call
    have fields := directory_blocks_read imported input afterCount rows provenance count _ reserved 0#usize result loop
    cases result with
    | inl stopped =>
      cases Result.ok_injective call
      exact fields.elim
    | inr completed =>
      rcases completed with ⟨d, output', tail', rows''⟩
      cases Result.ok_injective call
      obtain ⟨blocks, readBlocks⟩ := fields
      have counted : readCount 37 (remainingBytes r) = some (count.val, remainingBytes afterCount) :=
        reader_count_fields (by decide : 0 < (37#usize).val) countCall
      have zero : (0#usize).val = 0 := rfl
      simp only [reads, zero, Nat.sub_zero] at readBlocks
      exact ⟨blocks, by simp [reads, readVec, Bind.bind, StateT.bind, counted, readBlocks]⟩

/-- Through the declaration directory, the independent decoder reads exactly
the prefix consumed by a successful acquisition. -/
theorem ReaderBinds.directory_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (blocks : List DirBlock),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({ hd with sparse }, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, blocks)
        (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, _, manifestRead, _, _, provenance, _⟩ := call.manifest_fields
  obtain ⟨names, levels, _, namesRead, levelsRead⟩ := read_tables_decoded call.replay.readTables
  obtain ⟨blocks, directoryRead⟩ := directory_reads call.replay.readDirectory
  refine ⟨manifest, names, levels, blocks, provenance, ?_⟩
  let input := bytes.val.map fun b => UInt8.ofNat b.val
  have inputAt : bytes.val.map (fun b => UInt8.ofNat b.val) = input := rfl
  simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure, inputAt] at manifestRead ⊢
  cases gotHeader : readManifestPrefix input with
  | none => simp [gotHeader] at manifestRead
  | some data =>
    obtain ⟨header, afterHeader⟩ := data
    cases sparse : readVec 36 readDependency afterHeader with
    | none => simp [gotHeader, sparse] at manifestRead
    | some data =>
      obtain ⟨refs, afterRefs⟩ := data
      have parsed : ({ header with sparse := refs }, afterRefs) =
          (manifest, remainingBytes call.replay.refsTail) := by
        simpa [gotHeader, sparse] using manifestRead
      obtain ⟨manifestEq, refsTail⟩ := Prod.mk.inj parsed
      have tagEq : header.tag = provenanceView tag := by
        exact (congrArg Manifest.tag manifestEq).trans provenance
      simp only [reads] at namesRead levelsRead directoryRead
      simp only [sparse, Option.bind_some, refsTail, namesRead, levelsRead, tagEq, directoryRead]
      have rebuilt : { header with sparse := refs, tag := provenanceView tag } = manifest := by
        rw [← tagEq]
        exact manifestEq
      rw [rebuilt]

end Layered.Check.ModuleCodec
