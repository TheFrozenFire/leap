import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleTermReads
import Layered.Check.ModulePacked

/-! # Declaration payload reads in section order -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_add_val usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement.ModuleWire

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

private theorem vector_index_at {α : Type} {entries : alloc.vec.Vec α} {i : Usize} {value : α}
    (call : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) entries i = ok value) :
    entries.val[i.val]? = some value := by
  simp only [alloc.vec.Vec.index, Slice.index_usize, Slice.getElem?_Usize_eq] at call
  cases found : entries.slice.val[i.val]? with
  | none => simp [found] at call
  | some entry => simpa [alloc.vec.Vec.val, found] using call

theorem DeclarationReads.key_at {block input group start index reader decoded tail}
    (trace : DeclarationReads block input group start index reader decoded tail)
    {i : Nat} {row : env.Decl} (atRow : decoded[i]? = some row)
    (bound : start.val + index.val + i < Usize.max) :
    block.rows.declarations.val[start.val + index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index reader middle tail actual rest atCurrent _ ih =>
    cases i with
    | zero =>
      have same : actual = row := by simpa using atRow
      subst actual
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, indexed, _⟩ :=
        declaration_payload_header atCurrent
      have readKey := vector_index_at indexed
      have placed := usize_wrapping_add_val start index (show start.val + index.val ≤ Usize.max by omega)
      simpa only [placed, Nat.add_zero] using readKey
    | succ i =>
      have advance : (index.wrapping_add 1#usize).val = index.val + 1 := by
        apply usize_wrapping_succ_val index (show index.val < Usize.max by omega)
        omega
      have restBound : start.val + (index.wrapping_add 1#usize).val + i < Usize.max := by omega
      have next := ih (i := i) (by simpa using atRow) restBound
      have flat : start.val + (index.wrapping_add 1#usize).val + i = start.val + index.val + (i + 1) := by omega
      rwa [flat] at next

/-- A payload row's key comes from the same directory slot as its flattened ordinal. -/
theorem PayloadBlocksRead.key_at {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader decoded output tail)
    {i : Nat} {row : env.Decl} (atRow : decoded.flatten[i]? = some row)
    (bound : index.val + i < Usize.max) :
    rows.declarations.val[index.val + i]? = some row.name := by
  induction trace generalizing i with
  | nil => simp at atRow
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ _ _ count read _ _ _ ih =>
    simp only [List.flatten_cons] at atRow
    by_cases inBlock : i < decoded.length
    · rw [List.getElem?_append_left inBlock] at atRow
      exact read.key_at atRow (by simpa using bound)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inBlock)] at atRow
      have sum : index.val + size.val ≤ Usize.max := by omega
      have advance := usize_wrapping_add_val index size sum
      have laterBound : (index.wrapping_add size).val + (i - decoded.length) < Usize.max := by omega
      have nextKey := ih atRow laterBound
      have flat : (index.wrapping_add size).val + (i - decoded.length) = index.val + i := by omega
      rwa [flat] at nextKey

private theorem PayloadBlocksRead.sizes {imports needs rows directory index block input reader decoded output tail}
    (trace : PayloadBlocksRead imports needs rows directory index block input reader decoded output tail)
    (len : decoded.length = directory.groups.val.length - block.val)
    (sizes : directory.sizes.val.length = directory.groups.val.length) :
    decoded.map List.length = (directory.sizes.val.drop block.val).map UScalar.val := by
  induction trace with
  | @nil index block input reader =>
    have past : directory.sizes.val.length ≤ block.val := by simp only [List.length_nil] at len; omega
    rw [List.drop_eq_nil_of_le past]
    rfl
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ sizeAt _ count _ _ _ _ ih =>
    have hit := vector_index_at sizeAt
    obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp hit
    have advance := usize_wrapping_succ_val block within directory.sizes.slice.property
    have restLen : rest.length = directory.groups.val.length - (block.wrapping_add 1#usize).val := by
      simp only [List.length_cons] at len
      omega
    have following := ih restLen
    rw [advance] at following
    rw [List.drop_eq_getElem_cons within, entry, List.map_cons, List.map_cons, count, following]

private theorem DirectoryMembersAligned.key_count {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) :
    (blocks.flatMap (fun b => b.placed.map (·.key))).length =
      (blocks.map (fun b => b.size.val)).sum := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨_, indices, _⟩ := aligned block (by simp)
    have count : block.placed.length = block.size.val := by
      simpa using congrArg List.length indices
    have tail := ih (fun b inTail => aligned b (List.mem_cons_of_mem _ inTail))
    simp [count, tail]

private theorem NameRowReads.declarations_unchanged {imported input reader rows names final tail result}
    (trace : NameRowReads imported input reader rows names final tail result) :
    result.declarations = rows.declarations := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

private theorem LevelRowReads.declarations_unchanged {imported input reader rows levels final tail result}
    (trace : LevelRowReads imported input reader rows levels final tail result) :
    result.declarations = rows.declarations := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

private theorem TermRowsRead.declarations_unchanged {imports input reader rows needs literals records
    output tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records output tail outRows outNeeds outLiterals) :
    outRows.declarations = rows.declarations := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

/-- The section part of a qualified address is built from the producing or
acquiring module's actual name, toolchain and section digest. -/
def physicalSectionId (arg : parse.artifact.Module) (hash : Array U8 32#usize) : Option SectionId :=
  (Leap.EndStatement.strToUTF8? arg.name).map fun text =>
    ⟨text, ⟨(arg.toolchain.val.map fun b => UInt8.ofNat b.val).toArray, by simp [arg.toolchain.property]⟩,
      ⟨(hash.val.map fun b => UInt8.ofNat b.val).toArray, by simp [hash.property]⟩⟩

/-- The declarations reserved by the directory are the declaration array at
the actual payload reads and the array passed to registration. -/
theorem ReaderBinds.reserved_payload_keys {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (sectionId : SectionId) (blocks : List DirectoryBlockRead) (declarations : List (List env.Decl)),
      physicalSectionId arg expected = some sectionId ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (blocks.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
      DirectoryMembersAligned blocks ∧
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows
        call.replay.directory 0#usize 0#usize call.replay.afterTerms call.replay.termsTail
        declarations call.replayed call.replay.finalTail ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      ∀ address ordinal member,
        localDirectoryMember sectionId blocks address = some (ordinal, member) →
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member ∧
        call.rows.declarations.val[address.index]? = some member.key ∧
        call.replay.directory.display.val[address.index]? = some member.display ∧
        call.replay.directory.generated.val[address.index]? = some member.generated ∧
        call.replay.directory.arities.val[address.index]? = some member.arity ∧
        call.replay.directory.blocks.val[address.index]? = some ordinal ∧
        call.addresses.val[address.index]? = some (member.digest, member.member) ∧
        (∃ row : env.Decl, declarations.flatten[address.index]? = some row ∧ row.name = member.key) ∧
        ∃ index : Usize, index.val = address.index ∧
          call.publish.packed.get .Declarations index = ok (some member.key) ∧
          call.publish.packed.address index = ok (some (member.digest, member.member)) := by
  obtain ⟨manifest, _, _, nameAt, _⟩ := call.manifest_fields
  have identified : ∃ sectionId, physicalSectionId arg expected = some sectionId := by
    unfold physicalSectionId
    rw [nameAt]
    exact ⟨_, rfl⟩
  obtain ⟨sectionId, sectionAt⟩ := identified
  obtain ⟨blocks, read, _, aligned, columns, fresh, fields, addresses⟩ := call.directory_members
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.replay.readTables
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.replay.readTerms
  have initialized := call.replay.init
  have initialEmpty : call.replay.initialRows.declarations.val = [] := by
    simp only [parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initialized
    rw [← Result.ok_injective initialized]
    rfl
  have tableEmpty : call.replay.tables.declarations.val = [] := by
    rw [levels.declarations_unchanged, names.declarations_unchanged]
    exact initialEmpty
  obtain ⟨declarations, length, trace⟩ := call.payload_calls
  have groups : call.replay.directory.groups.val = blocks.map (·.group) := columns.1
  have sizes : call.replay.directory.sizes.val = blocks.map (·.size) := columns.2.1
  have sizesLength : call.replay.directory.sizes.val.length = call.replay.directory.groups.val.length := by
    rw [sizes, groups, List.length_map, List.length_map]
  have decodedSizes := trace.sizes (by simpa using length) sizesLength
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, sizes, List.map_map, Function.comp_def] at decodedSizes
  have keyColumn : call.rows.declarations.val = blocks.flatMap (fun b => b.placed.map (·.key)) := by
    rw [terms.declarations_unchanged, columns.2.2.1, tableEmpty, List.nil_append]
  have flatCount : declarations.flatten.length = call.rows.declarations.val.length := by
    rw [List.length_flatten, decodedSizes, keyColumn, aligned.key_count]
  refine ⟨sectionId, blocks, declarations, sectionAt, read, aligned, trace, fresh, ?_⟩
  intro address ordinal member memberAt
  obtain ⟨key, display, generated, arity, block, _⟩ := columns.localMember memberAt
  rw [tableEmpty, List.length_nil, Nat.zero_add] at key
  have key : call.rows.declarations.val[address.index]? = some member.key := by
    rw [terms.declarations_unchanged]
    exact key
  have within := (List.getElem?_eq_some_iff.mp key).1
  have indexBound : address.index < Usize.max := within.trans_le call.rows.declarations.slice.property
  have flatWithin : address.index < declarations.flatten.length := flatCount.symm ▸ within
  let row := declarations.flatten[address.index]
  have fetched : declarations.flatten[address.index]? = some row := List.getElem?_eq_getElem flatWithin
  have readKey := trace.key_at fetched (by simpa using indexBound)
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at readKey
  have equality : row.name = member.key := Option.some.inj (readKey.symm.trans key)
  have addressAt := addresses sectionId address ordinal member memberAt
  have fits : address.index < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at indexBound ⊢
    omega
  let index : Usize := UScalar.ofNatCore address.index fits
  have packed := call.publish.packed_member_at (index := index) key addressAt
  exact ⟨localDirectoryMember.fields fields memberAt, key, display, generated, arity, block, addressAt,
    ⟨row, fetched, equality⟩, index, rfl, packed.1, packed.2.1⟩

end Layered.Check.ModuleCodec
