import Layered.Check.ModuleManifest

/-! # Directory block headers at their wire cursors -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)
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

end Layered.Check.ModuleCodec
