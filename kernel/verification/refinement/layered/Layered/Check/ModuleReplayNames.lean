import Layered.Check.ModuleReturns
import Layered.Check.QuotientCalls
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.Unwind

/-! # Name keys through artifact acquisition -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Session (NameKeysOK)
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check.ModuleCodec

private theorem display_parent_live {environment : env.Environment} {parent : U32}
    {part text : alloc.sync.Arc Str} (tables : NameTablesOK environment)
    (read : joinDisplay environment parent part = Result.ok text) :
    parent.val < arenaLen environment.name_keys := by
  unfold joinDisplay at read
  split at read
  · subst parent
    exact arenaCell_some_lt tables.2.1 tables.2.2.2.1
  · simp only [lift, bind_ok] at read
    obtain ⟨_, indexed, _⟩ := bind_eq_ok read
    have cell := arena_index_cell tables.1 indexed
    have index : (UScalar.cast .Usize parent).val = parent.val := by scalar_tac
    rw [index] at cell
    rw [← tables.2.2.1]
    exact arenaCell_some_lt tables.1 cell

/-- A returned string interning call either finds a live key or reads the
prefix while building its display. Only the text validity is inherited. -/
private theorem name_keys_str {before after : env.Environment} {parent n : U32} {part : Str}
    (names : NameKeysOK before) (utf8 : ∃ text, strToUTF8? part = some text)
    (call : before.str_name parent part = Result.ok (n, after)) :
    NameKeysOK after := by
  unfold env.Environment.str_name at call
  simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at call
  apply names.intern _ call
  refine ⟨?_, utf8⟩
  rcases intern_name_old_or_display names.tables call with old | ⟨_, read⟩
  · exact (names.strParent _ _ _ old).trans (arenaCell_some_lt names.tables.2.1 old)
  · unfold keyDisplay at read
    iterate 3 obtain ⟨_, _, read⟩ := bind_eq_ok read
    obtain ⟨_, displayed, _⟩ := bind_eq_ok read
    exact display_parent_live names.tables displayed

/-- Numeric interning obtains prefix liveness from its returned call. -/
private theorem name_keys_num {before after : env.Environment} {parent n : U32}
    {part : num_bigint.biguint.BigUint} (names : NameKeysOK before)
    (call : before.num_name parent part = Result.ok (n, after)) :
    NameKeysOK after := by
  unfold env.Environment.num_name at call
  apply names.intern _ call
  rcases intern_name_old_or_display names.tables call with old | ⟨_, read⟩
  · exact (names.numParent _ _ _ old).trans (arenaCell_some_lt names.tables.2.1 old)
  · unfold keyDisplay at read
    iterate 3 obtain ⟨_, _, read⟩ := bind_eq_ok read
    obtain ⟨_, displayed, _⟩ := bind_eq_ok read
    exact display_parent_live names.tables displayed

/-- A structural string suffix read from the receiver's keys is UTF-8. -/
private theorem name_key_suffix_utf8 {environment : env.Environment} {n parent : U32}
    {part : alloc.sync.Arc Str} (names : NameKeysOK environment)
    (read : environment.name_key n = Result.ok (.Str parent part)) :
    ∃ text, strToUTF8? (alloc.sync.Arc.deref part) = some text := by
  unfold env.Environment.name_key at read
  simp only [lift, bind_ok] at read
  have cell := arena_index_cell names.tables.2.1 read
  have index : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  rw [index] at cell
  exact names.utf8 _ _ _ cell

private theorem copy_marker_utf8 : strToUTF8? parse.views.COPY = some "_leap_copy" := by
  apply Layered.Session.strToUTF8_of_bytes
  have checked : "_leap_copy".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have ascii c (member : c ∈ "_leap_copy".toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp checked c member)
  rw [parse.views.COPY, Layered.Session.bv, toStr_ascii (lit_fits _ (by decide)) ascii,
    Layered.Session.sbv_ascii ascii]

private theorem ascii_text_decodes {text : Str} (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∃ spelling, strToUTF8? text = some spelling := by
  let chars := text.val.map (fun b => Char.ofUInt8 b.val.toUInt8)
  have fromByte (b : U8) (small : b.val < 128) : (Char.ofUInt8 b.val.toUInt8).toNat = b.val := by
    change b.val.toUInt8.toUInt32.toNat = b.val
    rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)]
  have charsAscii : ∀ c ∈ chars, c.toNat < 128 := by
    intro c member
    obtain ⟨byte, inText, rfl⟩ := List.mem_map.mp member
    rw [fromByte byte (ascii byte inText)]
    exact ascii byte inText
  refine ⟨String.ofList chars, Layered.Session.strToUTF8_of_bytes ?_⟩
  rw [Layered.Session.sbv_ascii (by simpa only [String.toList_ofList] using charsAscii),
    String.toList_ofList]
  simp only [Layered.Session.bv, chars, List.map_map]
  apply List.map_congr_left
  intro b mem
  exact (fromByte b (ascii b mem)).symm

private theorem ascii_component {text part : Str} {range : core.ops.range.Range Usize}
    (ascii : ∀ b ∈ text.val, b.val < 128)
    (read : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text
      range = Result.ok part) : ∃ spelling, strToUTF8? part = some spelling := by
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at read
  split at read
  · simp only [bind_ok] at read
    cases Result.ok_injective read
    apply ascii_text_decodes
    intro b mem
    simp only [Slice.from_val] at mem
    exact ascii b (List.mem_of_mem_take (List.mem_of_mem_drop mem))
  · simp at read

private theorem ascii_name_loop {text : Str} {bytes : Slice U8}
    (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∀ (input : env.Environment) (n : U32) (s i : Usize) (out : U32 × env.Environment),
      env.Environment.name_loop text input bytes n s i = Result.ok out →
      NameKeysOK input → NameKeysOK out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih input n s i out call keys
  unwind call
  all_goals first
    | exact ih _ _ _ _ _ call (name_keys_str keys (ascii_component ascii (by assumption)) (by assumption))
    | exact ih _ _ _ _ _ call keys
    | cases Result.ok_injective call; exact keys

private theorem name_quot_ctor_keys {input output : env.Environment} {n : U32}
    (keys : NameKeysOK input) (call : input.name (toStr "Quot.mk") = Result.ok (n, output)) :
    NameKeysOK output := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  obtain ⟨result, _, call⟩ := bind_eq_ok call
  cases result with
  | none =>
    obtain ⟨bytes, _, call⟩ := bind_eq_ok call
    refine ascii_name_loop (text := toStr "Quot.mk") (bytes := bytes) ?_ _ _ _ _ _ call keys
    have checked : "Quot.mk".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
    have ascii c (mem : c ∈ "Quot.mk".toList) : c.toNat < 128 :=
      of_decide_eq_true (List.all_eq_true.mp checked c mem)
    intro byte inText
    have values := toStr_ascii (lit_fits "Quot.mk" (by decide)) ascii
    have member : byte.val ∈ "Quot.mk".toList.map Char.toNat :=
      values ▸ List.mem_map_of_mem inText
    obtain ⟨c, inName, value⟩ := List.mem_map.mp member
    exact value ▸ ascii c inName
  | some _ =>
    cases Result.ok_injective call
    exact keys

/-- Only the optional constructor spelling can change the name keys
before the primitive sort check. -/
theorem quotient_replay_name_keys {input output : parse.Input} {row : env.Decl} {display : U32}
    (keys : NameKeysOK input.env)
    (replayed : quotient.check_replayed input row display = Result.ok (.Ok (), output)) :
    NameKeysOK output.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, atCtor, _, primitive, _⟩ := quotient_replayed_calls replayed
  rw [quotient_primitive_frame primitive]
  rcases atCtor with ⟨_, _, named, _⟩ | ⟨_, _, rfl, _⟩
  · exact name_quot_ctor_keys keys named
  · exact keys

private theorem DecoderNameText.utf8 {entry : env.Environment} {part : Str}
    (read : DecoderNameText entry part) (keys : NameKeysOK entry) :
    ∃ spelling, strToUTF8? part = some spelling := by
  cases read with
  | decoded utf8 => exact ⟨_, utf8⟩
  | suffix read => exact name_key_suffix_utf8 keys read
  | copyMarker => exact ⟨_, copy_marker_utf8⟩

private theorem DecoderNameSteps.name_keys {entry after : env.Environment}
    (steps : DecoderNameSteps entry after) (keys : NameKeysOK entry) : NameKeysOK after := by
  induction steps with
  | refl => exact keys
  | num call => exact name_keys_num keys call
  | trans _ _ first second => exact second (first keys)
  | str _ read call ih => exact name_keys_str (ih keys) (read.utf8 keys) call

private theorem name_keys_frame {entry after : env.Environment} (keys : NameKeysOK entry)
    (same : envNameFields after = envNameFields entry) : NameKeysOK after :=
  keys.congr_names (congrArg Prod.fst same) (congrArg (fun f => f.2.1) same)
    (congrArg (fun f => f.2.2.1) same) (congrArg (fun f => f.2.2.2) same)

/-- Publication retains the decoder's name interning, including the
optional quotient constructor spelling. -/
theorem PayloadBlocksRead.preserves_name_keys {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (keys : NameKeysOK input.env)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup) : NameKeysOK output.env := by
  induction trace generalizing prior with
  | nil => exact keys
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest _ _ _ _ _ _ _ decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have nextRows := (published.rows_frame table (by simpa only [decodedAt] using headKeys)).1
    obtain ⟨checked, fields, rfl | ⟨row, display, replayed⟩⟩ := published.name_fields table
    · exact ih nextRows (name_keys_frame keys fields) restKeys
    · exact ih nextRows (name_keys_frame (quotient_replay_name_keys keys replayed) fields) restKeys

/-- The actual opening checkpoints, structural decoder, and block publication
preserve the name-key invariant throughout a successful acquisition. -/
theorem ReaderBinds.replayed_name_keys {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior) :
    NameKeysOK call.replayed.env := by
  obtain ⟨entry⟩ := open_module_binds call.openModule
  obtain ⟨store, levels, memo, names, _, _⟩ :=
    checkpoint_physical entry.publication arc mapErr mapErrOk ready.store ready.levels ready.inst ready.names
  obtain ⟨_, _, _, markedNames, _, _⟩ := checkpoint_physical entry.moduleMark arc mapErr mapErrOk store levels memo names
  obtain ⟨pubRows, pubMask, _, _, _⟩ := checkpoint_rows arc mapErrOk table entry.publication
  obtain ⟨markedRows, markedMask, _, _, _⟩ := checkpoint_rows arc mapErrOk pubRows entry.moduleMark
  have empty : entry.marked.views.partial_definitions.val = [] := by rw [markedMask, pubMask, unmasked]
  obtain ⟨_, openedRows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fields, _⟩ :=
    enter_module_mask_frame arc markedRows empty entry.enter
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨_, trace, order, _, _⟩ := call.replayed_rows openedRows
  have openedNames := name_keys_frame markedNames fields
  have preparedNames := prepared.1.2.2.2.2.name_keys openedNames
  exact trace.preserves_name_keys (openedRows.kept prepared.1.1) preparedNames (order.symm ▸ distinct)

end Layered.Check.ModuleCodec
