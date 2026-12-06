import Layered.Check.ModuleBinds

/-! # Packing the published section tables at their actual arena bounds -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_index_val vec_push_val)

namespace Layered.Check.ModuleCodec

private theorem committed_displays (input : parse.Input) (rows : parse.artifact.arena.Rows) :
    ∀ (i : Usize) (before after : alloc.vec.Vec U32),
      parse.artifact.InstalledRows.from_owned_loop input rows before i = ok after →
      ∃ displays, after.val = before.val ++ displays ∧
        List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = ok display)
          (rows.declarations.val.drop i.val) displays := by
  intro i before after
  generalize length : rows.declarations.val.length - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing i before after with
  | h remaining ih =>
    intro h
    rw [parse.artifact.InstalledRows.from_owned_loop] at h
    split at h
    · rename_i hMore
      obtain ⟨key, indexed, h⟩ := bind_eq_ok h
      obtain ⟨display, lookup, h⟩ := bind_eq_ok h
      obtain ⟨appended, pushed, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      have more : i.val < rows.declarations.val.length := by
        change i.val < (alloc.vec.Vec.len rows.declarations).val at hMore
        simpa only [alloc.vec.Vec.len_val] using hMore
      let next := i.wrapping_add 1#usize
      have advanced : next.val = i.val + 1 := usize_wrapping_succ_val i more (by scalar_tac)
      have shorter : rows.declarations.val.length - next.val < remaining := by omega
      obtain ⟨displays, afterEq, paired⟩ := ih _ shorter next appended after rfl h
      rw [alloc.vec.Vec.index_slice_index] at indexed
      obtain ⟨within, hKey⟩ := vec_index_val indexed
      refine ⟨display :: displays, ?_, ?_⟩
      · rw [afterEq, vec_push_val pushed, List.append_assoc]
        rfl
      · rw [List.drop_eq_getElem_cons within, ← hKey, ← advanced]
        exact .cons lookup paired
    · rename_i hDone
      cases Result.ok_injective h
      have done := Nat.le_of_not_gt hDone
      change rows.declarations.val.length ≤ i.val at done
      rw [List.drop_eq_nil_of_le done]
      exact ⟨[], by simp, .nil⟩

/-- The wrapper writes all four tables in order. Declaration displays come
from the committed input, and pool IDs are checked against that input's arena extents. -/
theorem installed_rows_pack {input : parse.Input} {rows : parse.artifact.arena.Rows}
    {addresses : Slice (Array U8 32#usize × U32)} {installed : parse.artifact.InstalledRows}
    (call : parse.artifact.InstalledRows.from_owned input rows addresses = ok installed) :
    ∃ (displays : alloc.vec.Vec U32) (nameBound levelBound termBound : Usize),
      List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = ok display)
        rows.declarations.val displays.val ∧
      verified_arena.Arena.len input.env.names = ok nameBound ∧
      verified_arena.Arena.len input.t.u.levels = ok levelBound ∧
      verified_arena.Arena.len input.t.scope.nodes = ok termBound ∧
      storage.packed.MappedArtifactRows.from_owned rows.names.deref rows.levels.deref
        rows.level_parameters.deref rows.terms.deref rows.declarations.deref displays.deref
        addresses nameBound levelBound termBound = ok installed := by
  unfold parse.artifact.InstalledRows.from_owned at call
  obtain ⟨displays, readDisplays, call⟩ := bind_eq_ok call
  obtain ⟨listed, displayList, displayed⟩ := committed_displays input rows 0#usize _ displays readDisplays
  change displays.val = listed at displayList
  simp only [env.Environment.impl.names, bind_ok] at call
  obtain ⟨names, nameBound, call⟩ := bind_eq_ok call
  obtain ⟨levels, levelBound, call⟩ := bind_eq_ok call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨terms, termBound, call⟩ := bind_eq_ok call
  obtain ⟨value, packed, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨displays, names, levels, terms, ?_, nameBound, levelBound, termBound, packed⟩
  have zero : (0#usize).val = 0 := rfl
  simpa only [displayList, zero, List.drop_zero] using displayed

open storage.packed
open storage.packed.MappedArtifactRows (encodedRows_length)

/-- Selecting a row of a fixed-width table reads its encoding from the
backing at the actual byte offset, including rows unused by declarations. -/
private theorem packed_row {α : Type} (out : storage.packed.MappedArtifactRows)
    (prefixBytes suffixBytes : List U8) (entries : List α) (encode : α → List U8)
    {width : Nat} (positive : 0 < width) (size : ∀ entry, (encode entry).length = width)
    (backing : out.bytes = prefixBytes ++ entries.flatMap encode ++ suffixBytes)
    (offset : Nat) (start : prefixBytes.length = offset) (i : Usize) (within : i.val < entries.length) :
    out.row (offset, offset + width * entries.length) width i = ok (some (encode entries[i.val])) := by
  let before := (entries.take i.val).flatMap encode
  let after := (entries.drop (i.val + 1)).flatMap encode
  have splitEntries : entries = entries.take i.val ++ entries[i.val] :: entries.drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val entries]
    rw [List.drop_eq_getElem_cons within]
  have entryBytes : out.bytes = (prefixBytes ++ before) ++ encode entries[i.val] ++ (after ++ suffixBytes) := by
    have splitBytes := congrArg (fun xs => xs.flatMap encode) splitEntries
    simp only [List.flatMap_append, List.flatMap_cons] at splitBytes
    rw [backing, splitBytes]
    simp only [before, after, List.append_assoc]
  have offsetEq : (prefixBytes ++ before).length = offset + i.val * width := by
    rw [List.length_append, start, encodedRows_length _ _ width size, List.length_take,
      Nat.min_eq_left within.le, Nat.mul_comm]
  unfold storage.packed.MappedArtifactRows.row
  have indexed : ¬ i.val ≥ (offset + width * entries.length - offset) / width := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_div_cancel _ positive]
    exact Nat.not_le_of_lt within
  rw [ite_eq_right indexed]
  have available : ¬ offset + i.val * width + width > out.bytes.length := by
    rw [entryBytes]
    simp only [List.length_append, offsetEq, size]
    omega
  rw [ite_eq_right available, entryBytes, ← offsetEq, List.append_assoc, List.drop_left,
    List.take_append_of_le_length (size _).ge, List.take_of_length_le (size _).le]

private def packedLevel (entry : U32 × Bool) : List U8 :=
  wordBytes entry.1.val ++ [if entry.2 then 1#u8 else 0#u8]

private def packedDeclaration (entry : (U32 × U32) × (Array U8 32#usize × U32)) : List U8 :=
  wordBytes entry.1.1.val ++ wordBytes entry.1.2.val ++ entry.2.1.val ++ wordBytes entry.2.2.val

private theorem packedLevel_length (entry : U32 × Bool) : (packedLevel entry).length = 5 := rfl

private theorem packedDeclaration_length (entry : (U32 × U32) × (Array U8 32#usize × U32)) :
    (packedDeclaration entry).length = 44 := by
  simp [packedDeclaration, wordBytes, entry.2.1.property]

/-- The four packed ranges retain each argument row and all arena bounds.
The declaration range includes the display and the full qualified address. -/
theorem packed_rows {names levels terms declarations displays : Slice U32} {params : Slice Bool}
    {addresses : Slice (Array U8 32#usize × U32)} {nb lb tb : Usize}
    {out : storage.packed.MappedArtifactRows}
    (call : storage.packed.MappedArtifactRows.from_owned names levels params terms declarations
      displays addresses nb lb tb = ok out) :
    out.nameBound = nb ∧ out.levelBound = lb ∧ out.termBound = tb ∧
    (∀ i : Usize, ∀ h : i.val < names.val.length,
      out.row out.names 4 i = ok (some (wordBytes names.val[i.val].val))) ∧
    (∀ i : Usize, ∀ h : i.val < (levels.val.zip params.val).length,
      out.row out.levels 5 i = ok (some (packedLevel (levels.val.zip params.val)[i.val]))) ∧
    (∀ i : Usize, ∀ h : i.val < terms.val.length,
      out.row out.terms 4 i = ok (some (wordBytes terms.val[i.val].val))) ∧
    (∀ i : Usize, ∀ h : i.val < ((declarations.val.zip displays.val).zip addresses.val).length,
      out.row out.declarations 44 i =
        ok (some (packedDeclaration ((declarations.val.zip displays.val).zip addresses.val)[i.val]))) := by
  unfold storage.packed.MappedArtifactRows.from_owned at call
  dsimp only at call
  split at call
  · simp at call
  · rename_i hLengths
    split at call
    · have dataEq := Result.ok_injective call
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hLengths
      have levelCount : (levels.val.zip params.val).length = levels.val.length := by
        simp [List.length_zip, hLengths.1.1.1]
      have declCount : ((declarations.val.zip displays.val).zip addresses.val).length =
          declarations.val.length := by
        simp only [List.length_zip, ← hLengths.1.1.2, ← hLengths.1.2, Nat.min_self]
      let n := names.val.length
      let l := levels.val.length
      let t := terms.val.length
      let d := declarations.val.length
      let nData := names.val.flatMap (fun x => wordBytes x.val)
      let lData := (levels.val.zip params.val).flatMap packedLevel
      let tData := terms.val.flatMap (fun x => wordBytes x.val)
      let dData := ((declarations.val.zip displays.val).zip addresses.val).flatMap packedDeclaration
      have nSize : nData.length = 4 * n := encodedRows_length _ _ 4 (fun _ => rfl)
      have lSize : lData.length = 5 * l := (encodedRows_length _ _ 5 packedLevel_length).trans
        (congrArg (5 * ·) levelCount)
      have tSize : tData.length = 4 * t := encodedRows_length _ _ 4 (fun _ => rfl)
      have bytes : out.bytes = wordBytes n ++ nData ++ wordBytes l ++ lData ++
          wordBytes t ++ tData ++ wordBytes d ++ dData :=
        (congrArg storage.packed.MappedArtifactRows.bytes dataEq).symm
      have nRange : out.names = (4, 4 + 4 * n) :=
        (congrArg storage.packed.MappedArtifactRows.names dataEq).symm
      have lRange : out.levels = (4 + 4 * n + 4, 4 + 4 * n + 4 + 5 * l) :=
        (congrArg storage.packed.MappedArtifactRows.levels dataEq).symm
      have tRange : out.terms = (4 + 4 * n + 4 + 5 * l + 4, 4 + 4 * n + 4 + 5 * l + 4 + 4 * t) :=
        (congrArg storage.packed.MappedArtifactRows.terms dataEq).symm
      have dRange : out.declarations = (4 + 4 * n + 4 + 5 * l + 4 + 4 * t + 4,
          4 + 4 * n + 4 + 5 * l + 4 + 4 * t + 4 + 44 * d) :=
        (congrArg storage.packed.MappedArtifactRows.declarations dataEq).symm
      have wordLength (v : Nat) : (wordBytes v).length = 4 := rfl
      refine ⟨(congrArg storage.packed.MappedArtifactRows.nameBound dataEq).symm,
        (congrArg storage.packed.MappedArtifactRows.levelBound dataEq).symm,
        (congrArg storage.packed.MappedArtifactRows.termBound dataEq).symm, ?_, ?_, ?_, ?_⟩
      · intro i within
        rw [nRange]
        exact packed_row out (wordBytes n) (wordBytes l ++ lData ++ wordBytes t ++ tData ++ wordBytes d ++ dData)
          names.val (fun x => wordBytes x.val) (by decide) (fun x => wordLength x.val)
          (by simp only [bytes, List.append_assoc]; rfl) 4 rfl i within
      · intro i within
        rw [lRange]
        simpa only [levelCount] using packed_row out (wordBytes n ++ nData ++ wordBytes l)
          (wordBytes t ++ tData ++ wordBytes d ++ dData)
          (levels.val.zip params.val) packedLevel (by decide) packedLevel_length
          (by simp only [bytes, List.append_assoc]; rfl)
          (4 + 4 * n + 4) (by simp only [List.length_append, nSize, wordLength]) i within
      · intro i within
        rw [tRange]
        exact packed_row out (wordBytes n ++ nData ++ wordBytes l ++ lData ++ wordBytes t)
          (wordBytes d ++ dData) terms.val (fun x => wordBytes x.val) (by decide) (fun x => wordLength x.val)
          (by simp only [bytes, List.append_assoc]; rfl)
          (4 + 4 * n + 4 + 5 * l + 4) (by simp only [List.length_append, nSize, lSize, wordLength]) i within
      · intro i within
        rw [dRange]
        simpa only [declCount] using packed_row out
          (wordBytes n ++ nData ++ wordBytes l ++ lData ++ wordBytes t ++ tData ++ wordBytes d) []
          ((declarations.val.zip displays.val).zip addresses.val)
          packedDeclaration (by decide) packedDeclaration_length
          (by simp only [bytes, List.append_nil]; rfl)
          (4 + 4 * n + 4 + 5 * l + 4 + 4 * t + 4)
          (by simp only [List.length_append, nSize, lSize, tSize, wordLength]) i within
    · simp at call

private theorem readWord_append (word : U32) (rest : List U8) :
    readWord (wordBytes word.val ++ rest) = word := by
  apply UScalar.eq_of_val_eq
  simp only [readWord, U32.ofNatCore_val_eq]
  rw [List.take_left' (show (wordBytes word.val).length = 4 from rfl)]
  simp only [wordBytes, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, U8.ofNatCore_val_eq]
  have bound := word.hBounds
  simp only [UScalarTy.U32_numBits_eq] at bound
  omega

/-- A packed name projection checks the actual slot bound. -/
theorem packed_name_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32}
    (read : out.row out.names 4 i = ok (some (wordBytes key.val))) :
    out.name i = ok (storage.packed.MappedArtifactRows.boundedId key out.nameBound) := by
  unfold storage.packed.MappedArtifactRows.name
  rw [read, bind_ok]
  change ok (storage.packed.MappedArtifactRows.boundedId (readWord (wordBytes key.val)) out.nameBound) = _
  rw [← List.append_nil (wordBytes key.val), readWord_append]

/-- A packed level projection returns its recorded parameter bit if the ID
falls within its bound. -/
theorem packed_level_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32} {param : Bool}
    (read : out.row out.levels 5 i = ok (some (packedLevel (key, param)))) :
    out.level i = ok ((storage.packed.MappedArtifactRows.boundedId key out.levelBound).map
      (fun id => (id, param))) := by
  unfold storage.packed.MappedArtifactRows.level
  rw [read, bind_ok]
  have wordLength : (wordBytes key.val).length = 4 := rfl
  have bitAt : (packedLevel (key, param))[4]? = some (if param then 1#u8 else 0#u8) := by
    unfold packedLevel
    rw [List.getElem?_append_right (by rw [wordLength]), wordLength]
    rfl
  have wordAt : readWord (packedLevel (key, param)) = key := readWord_append _ _
  simp only [Bind.bind, Option.bind, wordAt, bitAt]
  cases storage.packed.MappedArtifactRows.boundedId key out.levelBound <;> cases param <;> rfl

/-- A packed term projection checks the actual slot bound. -/
theorem packed_term_of_row {out : storage.packed.MappedArtifactRows} {i : Usize} {key : U32}
    (read : out.row out.terms 4 i = ok (some (wordBytes key.val))) :
    out.term i = ok (storage.packed.MappedArtifactRows.boundedId key out.termBound) := by
  unfold storage.packed.MappedArtifactRows.term
  rw [read, bind_ok]
  change ok (storage.packed.MappedArtifactRows.boundedId (readWord (wordBytes key.val)) out.termBound) = _
  rw [← List.append_nil (wordBytes key.val), readWord_append]

/-- The packed declaration and address projections recover the actual row key
and the stored address, and the intervening word recovers its display. -/
theorem packed_decl_of_row {out : storage.packed.MappedArtifactRows} {i : Usize}
    {key display member : U32} {digest : Array U8 32#usize}
    (read : out.row out.declarations 44 i = ok (some (packedDeclaration ((key, display), (digest, member))))) :
    out.declaration i = ok (some key) ∧ out.address i = ok (some (digest, member)) ∧
      readWord ((packedDeclaration ((key, display), (digest, member))).drop 4) = display := by
  let fields := packedDeclaration ((key, display), (digest, member))
  let names := wordBytes key.val ++ wordBytes display.val
  have namesLength : names.length = 8 := rfl
  have prefixLength : (names ++ digest.val).length = 40 := by
    rw [List.length_append, namesLength, digest.property]
    rfl
  have digestAt : (fields.drop 8).take 32 = digest.val := by
    change (((names ++ digest.val) ++ wordBytes member.val).drop 8).take 32 = _
    rw [List.append_assoc, ← namesLength, List.drop_left]
    exact List.take_left' digest.property
  have memberAt : readWord (fields.drop 40) = member := by
    change readWord (((names ++ digest.val) ++ wordBytes member.val).drop 40) = _
    rw [← prefixLength, List.drop_left, ← List.append_nil (wordBytes member.val), readWord_append]
  have keyAt : readWord fields = key := by
    simp only [fields, packedDeclaration, List.append_assoc]
    exact readWord_append _ _
  have displayAt : readWord (fields.drop 4) = display := by
    simp only [fields, packedDeclaration, List.append_assoc]
    rw [← show (wordBytes key.val).length = 4 from rfl, List.drop_left, readWord_append]
  refine ⟨?_, ?_, displayAt⟩
  · unfold storage.packed.MappedArtifactRows.declaration
    rw [read, bind_ok, Option.map_some, keyAt]
  · unfold storage.packed.MappedArtifactRows.address
    rw [read, bind_ok]
    change (if h : ((fields.drop 8).take 32).length = (32#usize).val then
      ok (some (Array.from ((fields.drop 8).take 32) h, readWord (fields.drop 40)))
      else fail .panic) = _
    rw [memberAt]
    split
    · rename_i length
      have same : Array.from _ length = digest := Aeneas.Std.Array.ext _ _ (by simpa only [Aeneas.Std.Array.from_val] using digestAt)
      rw [same]
    · rename_i invalid
      exact (invalid ((congrArg List.length digestAt).trans digest.property)).elim

/-- The key and member-address getters read the same packed declaration
record. A successful key lookup supplies a complete address. -/
theorem packed_address_of_declaration {table : parse.artifact.InstalledRows} {index : Usize} {key : U32}
    (call : table.get .Declarations index = ok (some key)) :
    ∃ address, table.address index = ok (some address) := by
  change table.declaration index = _ at call
  unfold storage.packed.MappedArtifactRows.declaration at call
  obtain ⟨read, readAt, call⟩ := bind_eq_ok call
  cases read with
  | none => cases Result.ok_injective call
  | some raw =>
    change ∃ address, storage.packed.MappedArtifactRows.address table index = ok (some address)
    unfold storage.packed.MappedArtifactRows.address
    rw [readAt, bind_ok]
    have width := storage.packed.MappedArtifactRows.row_length readAt
    have digestWidth : ((raw.drop 8).take 32).length = (32#usize).val := by
      simp [List.length_take, List.length_drop, width]
    refine ⟨(Array.from _ digestWidth, readWord (raw.drop 40)), ?_⟩
    change (if h : ((raw.drop 8).take 32).length = (32#usize).val then
      ok (some (Array.from ((raw.drop 8).take 32) h, readWord (raw.drop 40)))
      else fail .panic) = _
    rw [dite_eq_left digestWidth]

private theorem displays_at {input : parse.Input} {keys displays : List U32}
    (ordered : List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = ok display)
      keys displays)
    {i : Nat} {key : U32} (keyAt : keys[i]? = some key) :
    ∃ display, displays[i]? = some display ∧ parse.views.Input.committed_display_name input key = ok display := by
  induction ordered generalizing i with
  | nil => simp at keyAt
  | cons displayAt _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at keyAt
      cases keyAt
      exact ⟨_, rfl, displayAt⟩
    | succ i => exact ih keyAt

/-- The entry packed for publication retains the same key and supplied member
address at each flattened declaration index. Its display comes from the
committed input at that key. -/
theorem RegistryBinds.packed_member_at {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {hash : Array U8 32#usize} {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (binds : RegistryBinds before after cp arg tag hash imports rows addresses)
    {index : Usize} {key : U32} {address : Array U8 32#usize × U32}
    (keyAt : rows.declarations.val[index.val]? = some key)
    (addressAt : addresses.val[index.val]? = some address) :
    binds.packed.get .Declarations index = ok (some key) ∧
    binds.packed.address index = ok (some address) ∧
    ∃ display, parse.views.Input.committed_display_name before key = ok display ∧
      ∃ raw, binds.packed.row binds.packed.declarations 44 index = ok (some raw) ∧
        readWord (raw.drop 4) = display := by
  obtain ⟨displays, _, _, _, ordered, _, _, _, packed⟩ := installed_rows_pack binds.pack
  obtain ⟨display, displayAt, committed⟩ := displays_at ordered keyAt
  have entryAt : ((rows.declarations.val.zip displays.val).zip addresses.val)[index.val]? =
      some ((key, display), address) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr ⟨keyAt, displayAt⟩, addressAt⟩
  obtain ⟨bound, entry⟩ := List.getElem?_eq_some_iff.mp entryAt
  have read := (packed_rows packed).2.2.2.2.2.2 index (by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using bound)
  have read : binds.packed.row binds.packed.declarations 44 index =
      ok (some (packedDeclaration ((key, display), address))) := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, entry] using read
  have recovered := packed_decl_of_row read
  exact ⟨recovered.1, recovered.2.1, display, committed, _, read, recovered.2.2⟩

end Layered.Check.ModuleCodec
