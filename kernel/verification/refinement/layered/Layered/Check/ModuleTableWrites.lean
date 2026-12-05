import Layered.Check.ModuleTermFields
import Layered.Check.ModuleEncoder

/-! # Independent readings of the writer's name, level and term buffers -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

/-- Each row consumes at least one byte, as required by the table count guard. -/
def TableOutput {α : Type} (read : Leap.EndStatement.ModuleWire.Field α)
    (count : Nat) (before after : Writer) : Prop :=
  ∃ (bytes : WireBytes) (rows : List α),
    writerBytes after = writerBytes before ++ bytes ∧ count ≤ bytes.length ∧
    ∀ tail, reads (readMany count read) (bytes ++ tail) rows tail

theorem TableOutput.empty {α : Type} (read : Leap.EndStatement.ModuleWire.Field α) (writer : Writer) :
    TableOutput read 0 writer writer :=
  ⟨[], [], by simp, Nat.zero_le _, fun _ => rfl⟩

theorem TableOutput.cons {α : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {count : Nat} {before middle after : Writer} {row : α} (emptyInput : read [] = none)
    (head : FieldOutput before middle read row) (rest : TableOutput read count middle after) :
    TableOutput read (count + 1) before after := by
  obtain ⟨first, firstAt, firstRead⟩ := head
  obtain ⟨body, rows, bodyAt, width, bodyRead⟩ := rest
  have positive : 0 < first.length := by
    cases first with
    | nil =>
      have impossible := firstRead []
      simp only [reads, List.nil_append, emptyInput] at impossible
      cases impossible
    | cons => simp
  refine ⟨first ++ body, row :: rows, by rw [bodyAt, firstAt, List.append_assoc], ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro tail
    have readHead := firstRead (body ++ tail)
    have readRest := bodyRead tail
    simp only [reads] at readHead readRest
    simp only [reads, readMany, Bind.bind, StateT.bind, List.append_assoc, readHead, readRest,
      Option.bind_some, Pure.pure, StateT.pure]

theorem TableOutput.append {α : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {m n : Nat} {before middle after : Writer}
    (first : TableOutput read m before middle) (rest : TableOutput read n middle after) :
    TableOutput read (m + n) before after := by
  obtain ⟨prefixBytes, values, start, prefixWidth, readPrefix⟩ := first
  obtain ⟨suffix, restValues, finish, suffixWidth, readSuffix⟩ := rest
  refine ⟨prefixBytes ++ suffix, values ++ restValues, by rw [finish, start, List.append_assoc], ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro tail
    simpa only [List.append_assoc] using readMany_append_of_reads (readPrefix (suffix ++ tail)) (readSuffix tail)

def NameTextsDecode (env : env.Environment) : Prop :=
  ∀ source parent component, env.name_key source = ok (.Str parent component) →
    ∃ spelling, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.deref component) = some spelling

theorem NameFieldWrites.decoded {encoder : Encoder} {key : env.NameKey} {output : Writer}
    (fields : NameFieldWrites encoder key output)
    (text : ∀ parent component, key = .Str parent component →
      ∃ spelling, Leap.EndStatement.strToUTF8? (alloc.sync.Arc.deref component) = some spelling) :
    ∃ row, FieldOutput encoder.names output readName row := by
  cases fields with
  | root tag =>
    refine ⟨.root, ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tag)
    exact FieldOutput.pure _
  | @str parent part id tag ref bytes output tagAt _ written partAt blob =>
    obtain ⟨spelling, unicode⟩ := text parent part rfl
    simp only [core.str.Str.as_bytes] at partAt
    cases Result.ok_injective partAt
    refine ⟨.str (wireRow (ownRow id)) spelling, ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output written)
    apply FieldOutput.bind (text_output blob unicode)
    exact FieldOutput.pure _
  | @num parent value id tag ref output tagAt _ written number =>
    obtain ⟨words, _, wordOutput⟩ := write_nat_decoded number
    refine ⟨.num (wireRow (ownRow id)) (words.map UScalar.val), ?_⟩
    unfold readName
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output written)
    apply FieldOutput.bind wordOutput
    exact FieldOutput.pure _

/-- The suffix of the name table reads back in source-handle order. -/
theorem NameWriteSteps.decoded {before after : Encoder} (writes : NameWriteSteps before after)
    (text : NameTextsDecode before.input.env) :
    ∃ sources : List U32, after.rows.names.val = before.rows.names.val ++ sources ∧
      TableOutput readName sources.length before.names after.names := by
  induction writes with
  | nil => exact ⟨[], by simp, .empty _ _⟩
  | @cons before final source key names id handles previous memo sourceAt field _ appended _ _ ih =>
    obtain ⟨row, decoded⟩ := field.decoded fun _ _ same => text _ _ _ (same ▸ sourceAt)
    obtain ⟨sources, order, rest⟩ := ih text
    refine ⟨source :: sources, ?_, TableOutput.cons rfl decoded rest⟩
    rw [order, appended, List.append_assoc, List.singleton_append]

theorem LevelFieldWrites.decoded {before after : Encoder} {node : Universe}
    (fields : LevelFieldWrites before node after) :
    ∃ row, FieldOutput before.levels after.levels readLevel row := by
  cases fields with
  | zero tag =>
    refine ⟨.zero, ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tag)
    exact FieldOutput.pure _
  | @param parameter row named tag out call tagAt refAt =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    refine ⟨.param (wireRow row), ?_⟩
    rw [← show named.levels = before.levels from names.term_frame.2.2.2.2.2.1]
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @succ child id tag out tagAt _ refAt =>
    refine ⟨.succ (wireRow (ownRow id)), ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @max left right idLeft idRight tag middle out tagAt _ leftRef _ rightRef =>
    refine ⟨.max (wireRow (ownRow idLeft)) (wireRow (ownRow idRight)), ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftRef)
    apply FieldOutput.bind (row_output rightRef)
    exact FieldOutput.pure _
  | @imax left right idLeft idRight tag middle out tagAt _ leftRef _ rightRef =>
    refine ⟨.imax (wireRow (ownRow idLeft)) (wireRow (ownRow idRight)), ?_⟩
    unfold readLevel
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftRef)
    apply FieldOutput.bind (row_output rightRef)
    exact FieldOutput.pure _

private theorem LevelFieldWrites.level_rows {before after : Encoder} {u : Universe}
    (fields : LevelFieldWrites before u after) : after.rows.levels = before.rows.levels := by
  cases fields with
  | param call _ _ =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    exact names.level_frame.1
  | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ => rfl

/-- The writer decodes the level suffix in the same order as its level vector. -/
theorem LevelWriteSteps.decoded {before after : Encoder} (writes : LevelWriteSteps before after) :
    ∃ sources : List U32, after.rows.levels.val = before.rows.levels.val ++ sources ∧
      TableOutput readLevel sources.length before.levels after.levels := by
  induction writes with
  | nil => exact ⟨[], by simp, .empty _ _⟩
  | @cons before written final source node id flag levels parameters previous memo
    _ _ fields _ appended _ _ _ _ ih =>
    obtain ⟨row, decoded⟩ := fields.decoded
    obtain ⟨sources, order, rest⟩ := ih
    refine ⟨source :: sources, ?_, TableOutput.cons rfl decoded rest⟩
    rw [order, appended, fields.level_rows, List.append_assoc, List.singleton_append]

private theorem ArgumentWrites.decoded {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) :
    ∃ bytes : WireBytes,
      writerBytes after.terms = writerBytes before.terms ++ bytes ∧ bytes.length = 8 * args.length ∧
      ∀ tail, reads (readMany args.length readRow) (bytes ++ tail) (refs.map wireRow) tail := by
  induction writes with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl⟩
  | @cons before source rest encoded row wrote refs final level reference _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    obtain ⟨first, firstAt, firstRead⟩ := row_output reference
    obtain ⟨suffix, appended, width, readRest⟩ := ih
    have firstWidth : first.length = 8 := by
      have eq := congrArg List.length firstAt
      simp [writerBytes, write_row_bytes reference] at eq
      omega
    refine ⟨first ++ suffix, ?_, ?_, ?_⟩
    · rw [appended]
      change writerBytes wrote ++ suffix = _
      rw [firstAt, levels.term_frame.2.1, List.append_assoc]
    · simp only [List.length_append, List.length_cons, firstWidth]
      omega
    · intro tail
      have head := firstRead (suffix ++ tail)
      have rest := readRest tail
      simp only [reads] at head rest
      simp only [reads, readMany, List.length_cons, List.map_cons, Bind.bind, StateT.bind, List.append_assoc,
        head, rest, Option.bind_some, Pure.pure, StateT.pure]

private theorem ArgumentWrites.frame {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) :
    after.input = before.input ∧ after.rows.terms = before.rows.terms ∧ after.addresses = before.addresses := by
  induction writes with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons level _ _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    have frame := levels.term_frame
    exact ⟨ih.1.trans frame.1, ih.2.1.trans frame.2.2.1, ih.2.2.trans frame.2.2.2⟩

private theorem literal_support_section {before after : Encoder} {isString : Bool}
    (mode : before.addresses = none)
    (call : before.address_literal_support isString = ok (.Ok (), after)) : after = before := by
  unfold parse.artifact.arena.Encoder.address_literal_support at call
  simp only [mode, core.option.Option.is_none] at call
  exact (congrArg Prod.snd (Result.ok_injective call)).symm

/-- The emitted term record retains the exact key fields and the row indices
assigned by the writer at the corresponding operand calls. -/
def TermRecordWritten (before after : Encoder) : Node → TermRec → Prop
  | .Bound index, .bound value => value = index.val
  | .Sort level, .sort operand => ∃ row encoded,
      wireRow row = operand ∧ before.level level = ok (.Ok row, encoded)
  | .Const head levels, .const operand operands => ∃ row encoded tag headEnd countEnd args refs,
      wireRow row = operand ∧ refs.map wireRow = operands ∧
      before.declaration head = ok (.Ok row, encoded) ∧
      encoded.terms.byte 2#u8 = ok tag ∧ tag.row row = ok headEnd ∧
      expr_ast.universe_args.UniverseArgs.as_slice levels = ok args ∧
      headEnd.count (Slice.len args) = ok (.Ok (), countEnd) ∧
      ArgumentWrites { encoded with terms := countEnd } args.val refs after
  | .App left right, .app a b | .Lam left right, .lam a b | .Pi left right, .pi a b =>
      a = wireRow (ownRow left) ∧ b = wireRow (ownRow right)
  | .Let ty value body, .letE t v b =>
      t = wireRow (ownRow ty) ∧ v = wireRow (ownRow value) ∧ b = wireRow (ownRow body)
  | .Proj parent field child, .proj owner i subject => ∃ row encoded,
      wireRow row = owner ∧ i = field.val ∧ subject = wireRow (ownRow child) ∧
      before.declaration parent = ok (.Ok row, encoded)
  | .Nat value, .natLit words =>
      words = (num_bigint.biguint.BigUint.digits value.val).map UScalar.val
  | .Str value, .strLit text => ∃ string,
      alloc.string.String.as_str (alloc.sync.Arc.deref value) = ok string ∧
      Leap.EndStatement.strToUTF8? string = some text
  | _, _ => False

theorem TermFieldWrites.decoded {before after : Encoder} {node : Node}
    (fields : TermFieldWrites before node after) (mode : before.addresses = none)
    (utf8 : ∀ value string, node = .Str value →
      alloc.string.String.as_str (alloc.sync.Arc.deref value) = ok string →
      ∃ s, Leap.EndStatement.strToUTF8? string = some s) :
    ∃ row : TermRec, TermRecordWritten before after node row ∧ FieldOutput before.terms after.terms readTerm row := by
  cases fields with
  | @bound index tag final tagAt indexAt =>
    refine ⟨.bound index.val, rfl, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (word_output indexAt)
    exact FieldOutput.pure _
  | @sort level encoded row tag final levelAt tagAt refAt =>
    obtain ⟨levels, _, _⟩ := level_write_steps levelAt
    refine ⟨.sort (wireRow row), ⟨row, encoded, rfl, levelAt⟩, ?_⟩
    rw [← levels.term_frame.2.1]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    exact FieldOutput.pure _
  | @const head levels encoded row tag headEnd countStart countEnd args refs final
    source tagAt refAt countSource countAt arguments wrote =>
    have frame := encoder_section_declaration_frame mode source
    have terms : encoded.terms = before.terms := congrArg (·.terms) frame
    have same : countStart = args := by
      change expr_ast.universe_args.UniverseArgs.as_slice levels = ok countStart at countSource
      exact Result.ok_injective (countSource.symm.trans arguments)
    subst countStart
    obtain ⟨bytes, appended, width, readArgs⟩ := wrote.decoded
    have argsOutput : FieldOutput headEnd after.terms (readVec 8 readRow) (refs.map wireRow) :=
      counted_output (field := fun n => readMany n readRow) (emitted := bytes) (by decide) countAt
        (by simp only [Slice.len_val, Slice.length, width, Nat.mul_comm, Nat.le_refl]) appended
        (by simpa only [Slice.len_val] using readArgs)
    refine ⟨.const (wireRow row) (refs.map wireRow),
      ⟨row, encoded, tag, headEnd, countEnd, args, refs, rfl, rfl, source, tagAt, refAt,
        arguments, countAt, wrote⟩, ?_⟩
    rw [← terms]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output refAt)
    apply FieldOutput.bind argsOutput
    exact FieldOutput.pure _
  | @app left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.app (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @lam left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.lam (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @pi left right tag middle final tagAt leftAt rightAt =>
    refine ⟨.pi (wireRow (ownRow left)) (wireRow (ownRow right)), ⟨rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output leftAt)
    apply FieldOutput.bind (row_output rightAt)
    exact FieldOutput.pure _
  | @letE ty val body tag typeEnd valueEnd final tagAt typeAt valueAt bodyAt =>
    refine ⟨.letE (wireRow (ownRow ty)) (wireRow (ownRow val)) (wireRow (ownRow body)), ⟨rfl, rfl, rfl⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output typeAt)
    apply FieldOutput.bind (row_output valueAt)
    apply FieldOutput.bind (row_output bodyAt)
    exact FieldOutput.pure _
  | @proj parent field child row encoded tag parentEnd fieldEnd final source tagAt parentAt fieldAt childAt =>
    have terms : encoded.terms = before.terms :=
      congrArg (·.terms) (encoder_section_declaration_frame mode source)
    refine ⟨.proj (wireRow row) field.val (wireRow (ownRow child)),
      ⟨row, encoded, rfl, rfl, rfl, source⟩, ?_⟩
    rw [← terms]
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (row_output parentAt)
    apply FieldOutput.bind (word_output fieldAt)
    apply FieldOutput.bind (row_output childAt)
    exact FieldOutput.pure _
  | @nat value supported tag final support tagAt number =>
    obtain ⟨words, wordsAt, wordOutput⟩ := write_nat_decoded number
    cases literal_support_section mode support
    refine ⟨.natLit (words.map UScalar.val), congrArg (List.map UScalar.val) wordsAt, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind wordOutput
    exact FieldOutput.pure _
  | @str value supported tag string bytes final support tagAt textAt bytesAt written =>
    obtain ⟨text, encoding⟩ := utf8 value string rfl textAt
    simp only [core.str.Str.as_bytes] at bytesAt
    cases Result.ok_injective bytesAt
    cases literal_support_section mode support
    refine ⟨.strLit text, ⟨string, textAt, encoding⟩, ?_⟩
    unfold readTerm
    apply FieldOutput.bind (byte_output tagAt)
    apply FieldOutput.bind (text_output written encoding)
    exact FieldOutput.pure _

private theorem TermFieldWrites.frame {before after : Encoder} {node : Node}
    (fields : TermFieldWrites before node after) (mode : before.addresses = none) :
    after.input = before.input ∧ after.rows.terms = before.rows.terms ∧ after.addresses = none := by
  cases fields with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ => exact ⟨rfl, rfl, mode⟩
  | sort source _ _ =>
    obtain ⟨levels, _, _⟩ := level_write_steps source
    exact ⟨levels.term_frame.1, levels.term_frame.2.2.1, levels.term_frame.2.2.2.trans mode⟩
  | const source _ _ _ _ _ written =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨written.frame.1.trans (congrArg (·.input) frame),
      written.frame.2.1.trans (congrArg (·.rows.terms) frame),
      (written.frame.2.2.trans (congrArg (·.addresses) frame)).trans mode⟩
  | proj source _ _ _ _ =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨congrArg (·.input) frame, congrArg (·.rows.terms) frame, (congrArg (·.addresses) frame).trans mode⟩
  | nat source _ _ =>
    cases literal_support_section mode source
    exact ⟨rfl, rfl, mode⟩
  | str source _ _ _ _ =>
    cases literal_support_section mode source
    exact ⟨rfl, rfl, mode⟩

/-- String bytes of terms in the actual emitter's source arena. -/
def TermTextsDecode (e : Encoder) : Prop :=
  ∀ source value string, termNode e source = ok (.Str value) →
    alloc.string.String.as_str (alloc.sync.Arc.deref value) = ok string →
    ∃ text, Leap.EndStatement.strToUTF8? string = some text

private theorem TermTextsDecode.of_input {before after : Encoder}
    (same : after.input = before.input) (utf8 : TermTextsDecode before) : TermTextsDecode after := by
  intro source value string node read
  apply utf8 source value string _ read
  simpa only [termNode, same] using node

private theorem term_text_at {before : Encoder} {source : U32} {node key : Node}
    (actual : termNode before source = ok node) (keyed : TermKeyFields before node key)
    (utf8 : TermTextsDecode before) :
    ∀ value string, key = .Str value → alloc.string.String.as_str (alloc.sync.Arc.deref value) = ok string →
      ∃ s, Leap.EndStatement.strToUTF8? string = some s := by
  intro value string isString textAt
  subst key
  cases node <;> simp only [TermKeyFields] at keyed
  all_goals first | contradiction | exact utf8 source value string (keyed ▸ actual) textAt

/-- The selected source cell and its memoized term key at the encoder bind
for one independently decoded term record. -/
def TermSourceAt (input : parse.Input) (source : U32) (record : TermRec) : Prop :=
  ∃ (before written : Encoder) (node key : Node),
    before.input = input ∧ termNode before source = ok node ∧
    TermKeyFields before node key ∧ TermRecordWritten before written key record

/-- An emitted suffix keeps its source handles and the corresponding term
records in the same order. -/
def TermTableGrowth (before after : Encoder) : Prop :=
  ∃ (sources : List U32) (records : List TermRec) (bytes : WireBytes),
    after.rows.terms.val = before.rows.terms.val ++ sources ∧
    writerBytes after.terms = writerBytes before.terms ++ bytes ∧ sources.length ≤ bytes.length ∧
    List.Forall₂ (TermSourceAt before.input) sources records ∧
    ∀ tail, reads (readMany sources.length readTerm) (bytes ++ tail) records tail

private theorem TermTableGrowth.of_eq {before after : Encoder}
    (rows : after.rows.terms.val = before.rows.terms.val) (bytes : after.terms = before.terms) :
    TermTableGrowth before after :=
  ⟨[], [], [], by simp [rows], by simp [bytes], Nat.zero_le _, .nil, fun _ => rfl⟩

private theorem TermTableGrowth.trans {before middle after : Encoder}
    (first : TermTableGrowth before middle) (rest : TermTableGrowth middle after)
    (same : middle.input = before.input) : TermTableGrowth before after := by
  obtain ⟨prefixRows, prefixTerms, prefixBytes, rowAt, byteAt, prefWidth, prefFields, readPrefix⟩ := first
  obtain ⟨suffixRows, suffixTerms, suffixBytes, rows, bytes, suffWidth, suffix, readSuffix⟩ := rest
  rw [same] at suffix
  have matched : List.Forall₂ (TermSourceAt before.input) (prefixRows ++ suffixRows)
      (prefixTerms ++ suffixTerms) := by
    clear rowAt prefWidth readPrefix
    induction prefFields with
    | nil => exact suffix
    | cons goes _ ih => exact .cons goes ih
  refine ⟨prefixRows ++ suffixRows, prefixTerms ++ suffixTerms, prefixBytes ++ suffixBytes,
    by rw [rows, rowAt, List.append_assoc], by rw [bytes, byteAt, List.append_assoc], ?_,
    matched, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add prefWidth suffWidth
  · intro tail
    simpa only [List.length_append, List.append_assoc] using
      readMany_append_of_reads (readPrefix (suffixBytes ++ tail)) (readSuffix tail)

/-- Key reuse leaves the emitted term records alone. A new key adds the
record at the selected index with its actual source cell and key computation. -/
theorem TermKeySteps.decoded {before after : Encoder} (writes : TermKeySteps before after)
    (mode : before.addresses = none) (utf8 : TermTextsDecode before) : TermTableGrowth before after := by
  induction writes with
  | nil => exact .of_eq rfl rfl
  | @cons before written final source node key id previous memo _ actual keyed recorded _ _ ih =>
    cases recorded with
    | reused _ => exact ih mode utf8
    | added _ _ written appended _ =>
      have fields := write_term_fields written
      have frame := fields.frame mode
      obtain ⟨record, emittedAt, emitted⟩ := fields.decoded mode (term_text_at actual keyed utf8)
      obtain ⟨first, firstAt, firstRead⟩ := emitted
      obtain ⟨sources, records, suffixBytes, order, bytes, width, matching, readRest⟩ :=
        ih frame.2.2 (utf8.of_input frame.1)
      have positive : 0 < first.length := by
        cases first with
        | nil =>
          have impossible := firstRead []
          simp only [reads, List.nil_append, show readTerm [] = none by rfl] at impossible
          cases impossible
        | cons => simp
      refine ⟨source :: sources, record :: records, first ++ suffixBytes, ?_, ?_, ?_, ?_, ?_⟩
      · rw [order, appended, frame.2.1, List.append_assoc, List.singleton_append]
      · rw [bytes, firstAt, List.append_assoc]
      · simp only [List.length_cons, List.length_append]
        omega
      · exact .cons ⟨before, _, node, key, rfl, actual, keyed, emittedAt⟩
          (by simpa only [frame.1] using matching)
      · intro tail
        have head := firstRead (suffixBytes ++ tail)
        have rest := readRest tail
        simp only [reads] at head rest
        simp only [reads, readMany, List.length_cons, Bind.bind, StateT.bind, List.append_assoc,
          head, rest, Option.bind_some, Pure.pure, StateT.pure]

/-- A table extension appends the source vector and the corresponding decoded records. -/
def TableGrowth {α : Type} (read : Leap.EndStatement.ModuleWire.Field α)
    (beforeRows afterRows : List U32) (before after : Writer) : Prop :=
  ∃ sources : List U32, afterRows = beforeRows ++ sources ∧ TableOutput read sources.length before after

private theorem TableGrowth.of_eq {α : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {beforeRows afterRows : List U32} {before after : Writer}
    (rows : afterRows = beforeRows) (bytes : after = before) :
    TableGrowth read beforeRows afterRows before after := by
  subst afterRows after
  exact ⟨[], by simp, .empty _ _⟩

private theorem TableGrowth.trans {α : Type} {read : Leap.EndStatement.ModuleWire.Field α}
    {xs ys zs : List U32} {before middle after : Writer}
    (first : TableGrowth read xs ys before middle) (second : TableGrowth read ys zs middle after) :
    TableGrowth read xs zs before after := by
  obtain ⟨more, added, emitted⟩ := first
  obtain ⟨rest, finished, remaining⟩ := second
  exact ⟨more ++ rest, by rw [finished, added, List.append_assoc],
    by simpa only [List.length_append] using emitted.append remaining⟩

private def NameGrowth (before after : Encoder) : Prop :=
  TableGrowth readName before.rows.names.val after.rows.names.val before.names after.names

private def LevelGrowth (before after : Encoder) : Prop :=
  TableGrowth readLevel before.rows.levels.val after.rows.levels.val before.levels after.levels

private theorem LevelFieldWrites.name_growth {before after : Encoder} {node : Universe}
    (fields : LevelFieldWrites before node after) (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ after.input = before.input := by
  cases fields with
  | param call _ _ =>
    obtain ⟨names, _, _⟩ := name_write_steps call
    exact ⟨names.decoded utf8, names.term_frame.1⟩
  | zero _ | succ _ _ | max _ _ _ _ _ | imax _ _ _ _ _ =>
    exact ⟨TableGrowth.of_eq rfl rfl, rfl⟩

private theorem LevelWriteSteps.name_growth {before after : Encoder} (writes : LevelWriteSteps before after)
    (utf8 : NameTextsDecode before.input.env) : NameGrowth before after := by
  induction writes with
  | nil => exact TableGrowth.of_eq rfl rfl
  | cons _ _ field _ _ _ _ _ _ ih =>
    obtain ⟨first, input⟩ := field.name_growth utf8
    exact TableGrowth.trans first (ih (by rwa [input]))

private theorem ArgumentWrites.name_level_growth {before after : Encoder} {args : List U32} {refs : List Row}
    (writes : ArgumentWrites before args refs after) (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ LevelGrowth before after := by
  induction writes with
  | nil => exact ⟨TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl⟩
  | cons level _ _ ih =>
    obtain ⟨levels, _, _⟩ := level_write_steps level
    obtain ⟨restNames, restLevels⟩ := ih (by rwa [levels.term_frame.1])
    exact ⟨TableGrowth.trans (levels.name_growth utf8) restNames,
      TableGrowth.trans levels.decoded restLevels⟩

private theorem TermFieldWrites.name_level_growth {before after : Encoder} {node : Node}
    (writes : TermFieldWrites before node after) (mode : before.addresses = none)
    (utf8 : NameTextsDecode before.input.env) : NameGrowth before after ∧ LevelGrowth before after := by
  cases writes with
  | bound _ _ | app _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
    exact ⟨TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl⟩
  | sort called _ _ =>
    obtain ⟨levels, _, _⟩ := level_write_steps called
    exact ⟨levels.name_growth utf8, levels.decoded⟩
  | @const head levels encoded row tag headEnd countStart countEnd args refs final
    called _ _ _ _ _ wrote =>
    have frame := encoder_section_declaration_frame mode called
    have same := congrArg (·.input) frame
    obtain ⟨names, levels⟩ := wrote.name_level_growth (by rwa [same])
    exact ⟨TableGrowth.trans (TableGrowth.of_eq (congrArg (·.rows.names.val) frame)
      (congrArg (·.names) frame)) names,
      TableGrowth.trans (TableGrowth.of_eq (congrArg (·.rows.levels.val) frame)
        (congrArg (·.levels) frame)) levels⟩
  | proj source _ _ _ _ =>
    have frame := encoder_section_declaration_frame mode source
    exact ⟨TableGrowth.of_eq (congrArg (·.rows.names.val) frame) (congrArg (·.names) frame),
      TableGrowth.of_eq (congrArg (·.rows.levels.val) frame) (congrArg (·.levels) frame)⟩
  | nat source _ _ =>
    cases literal_support_section mode source
    exact ⟨TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl⟩
  | str source _ _ _ _ =>
    cases literal_support_section mode source
    exact ⟨TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl⟩

private theorem TermKeySteps.name_level_growth {before after : Encoder}
    (writes : TermKeySteps before after) (mode : before.addresses = none)
    (utf8 : NameTextsDecode before.input.env) :
    NameGrowth before after ∧ LevelGrowth before after ∧ after.input = before.input ∧ after.addresses = none := by
  induction writes with
  | nil => exact ⟨TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl, rfl, mode⟩
  | cons _ _ _ recorded _ _ ih =>
    cases recorded with
    | reused _ => exact ih mode utf8
    | added _ _ emitted _ _ =>
      have fields := write_term_fields emitted
      have frame := fields.frame mode
      obtain ⟨names, levels⟩ := fields.name_level_growth mode utf8
      obtain ⟨restNames, restLevels, input, address⟩ := ih frame.2.2 (by rwa [frame.1])
      exact ⟨TableGrowth.trans names restNames, TableGrowth.trans levels restLevels, input.trans frame.1, address⟩

/-- All three syntax buffers extend in row-vector order during section encoding. -/
def EncoderTableGrowth (before after : Encoder) : Prop :=
  after.input = before.input ∧ after.addresses = none ∧
  NameGrowth before after ∧ LevelGrowth before after ∧
  TermTableGrowth before after

theorem EncoderTableGrowth.refl {encoder : Encoder} (mode : encoder.addresses = none) :
    EncoderTableGrowth encoder encoder :=
  ⟨rfl, mode, TableGrowth.of_eq rfl rfl, TableGrowth.of_eq rfl rfl, TermTableGrowth.of_eq rfl rfl⟩

theorem EncoderTableGrowth.trans {before middle after : Encoder}
    (first : EncoderTableGrowth before middle) (rest : EncoderTableGrowth middle after) :
    EncoderTableGrowth before after :=
  ⟨rest.1.trans first.1, rest.2.1, first.2.2.1.trans rest.2.2.1,
    first.2.2.2.1.trans rest.2.2.2.1, first.2.2.2.2.trans rest.2.2.2.2 first.1⟩

def EncoderTextsDecode (encoder : Encoder) : Prop :=
  NameTextsDecode encoder.input.env ∧ TermTextsDecode encoder

theorem EncoderTextsDecode.of_growth {before after : Encoder}
    (growth : EncoderTableGrowth before after) (utf8 : EncoderTextsDecode before) :
    EncoderTextsDecode after :=
  ⟨by rw [growth.1]; exact utf8.1, utf8.2.of_input growth.1⟩

theorem name_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.name source = ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := name_write_steps call
  obtain ⟨input, terms, termRows, _, _, levels, address⟩ := steps.term_frame
  exact ⟨input, address.trans mode, steps.decoded utf8.1,
    TableGrowth.of_eq (congrArg alloc.vec.Vec.val steps.level_frame.1) levels,
    TermTableGrowth.of_eq (congrArg alloc.vec.Vec.val termRows) terms⟩

theorem level_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.level source = ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := level_write_steps call
  obtain ⟨input, terms, termRows, address⟩ := steps.term_frame
  exact ⟨input, address.trans mode, steps.name_growth utf8.1, steps.decoded,
    TermTableGrowth.of_eq (congrArg alloc.vec.Vec.val termRows) terms⟩

theorem term_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none) (utf8 : EncoderTextsDecode before)
    (call : before.term source = ok (.Ok row, after)) : EncoderTableGrowth before after := by
  obtain ⟨steps, _, _⟩ := term_write_steps call
  obtain ⟨names, levels, input, address⟩ := steps.name_level_growth mode utf8.1
  exact ⟨input, address, names, levels, steps.decoded mode utf8.2⟩

theorem declaration_table_growth {before after : Encoder} {source : U32} {row : Row}
    (mode : before.addresses = none)
    (call : before.declaration source = ok (.Ok row, after)) : EncoderTableGrowth before after := by
  have frame := encoder_section_declaration_frame mode call
  exact ⟨congrArg (·.input) frame, (congrArg (·.addresses) frame).trans mode,
    TableGrowth.of_eq (congrArg (·.rows.names.val) frame) (congrArg (·.names) frame),
    TableGrowth.of_eq (congrArg (·.rows.levels.val) frame) (congrArg (·.levels) frame),
    TermTableGrowth.of_eq (congrArg (·.rows.terms.val) frame) (congrArg (·.terms) frame)⟩

end Layered.Check.ModuleCodec
