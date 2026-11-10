module

public import Proof.Spec.Read

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- Mathematical JSON values; numbers retain their JSON spelling and objects retain all members. -/
inductive RecordJson where
  | null
  | bool : Bool → RecordJson
  | number : String → RecordJson
  | string : String → RecordJson
  | array : List RecordJson → RecordJson
  | object : List (String × RecordJson) → RecordJson
  deriving Inhabited

/-- JSON whitespace on one NDJSON line. -/
def JsonSpace (cs : List Char) : Prop := ∀ c ∈ cs, c = ' ' ∨ c = '\t' ∨ c = '\r'

/-- ASCII decimal digits. -/
def DecimalDigits (cs : List Char) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9'

/-- A JSON integer part, with no redundant leading zero. -/
def JsonInteger (cs : List Char) : Prop :=
  cs = ['0'] ∨ ∃ c tail, cs = c :: tail ∧ '1' ≤ c ∧ c ≤ '9' ∧ ∀ d ∈ tail, '0' ≤ d ∧ d ≤ '9'

/-- The JSON number grammar, including fractions and exponents in ignored metadata. -/
def JsonNumber (cs : List Char) : Prop :=
  ∃ sign int frac exp, cs = sign ++ int ++ frac ++ exp ∧ (sign = [] ∨ sign = ['-']) ∧
    JsonInteger int ∧ (frac = [] ∨ ∃ ds, frac = '.' :: ds ∧ DecimalDigits ds) ∧
    (exp = [] ∨ ∃ e s ds, exp = e :: (s ++ ds) ∧ (e = 'e' ∨ e = 'E') ∧
      (s = [] ∨ s = ['+'] ∨ s = ['-']) ∧ DecimalDigits ds)

/-- A hexadecimal digit and its numeric value. -/
def HexDigit (c : Char) (n : Nat) : Prop :=
  ('0' ≤ c ∧ c ≤ '9' ∧ n = c.toNat - '0'.toNat) ∨
  ('a' ≤ c ∧ c ≤ 'f' ∧ n = c.toNat - 'a'.toNat + 10) ∨
  ('A' ≤ c ∧ c ≤ 'F' ∧ n = c.toNat - 'A'.toNat + 10)

/-- Four hexadecimal digits of a JSON Unicode escape. -/
def HexQuad (cs : List Char) (n : Nat) : Prop :=
  ∃ a b c d x y z w, cs = [a,b,c,d] ∧ HexDigit a x ∧ HexDigit b y ∧ HexDigit c z ∧
    HexDigit d w ∧ n = 4096*x + 256*y + 16*z + w

/-- One decoded JSON string character, including scalar escapes and paired UTF-16 surrogates. -/
inductive JsonChar : List Char → Char → Prop
  | plain {c} : 32 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → JsonChar [c] c
  | escape {c d} : (c,d) ∈ [('"','"'), ('\\','\\'), ('/','/'), ('b','\x08'),
      ('f','\x0c'), ('n','\n'), ('r','\r'), ('t','\t')] → JsonChar ['\\',c] d
  | unicode {cs n c} : HexQuad cs n → n < 65536 → (n < 55296 ∨ 57344 ≤ n) →
      c.toNat = n → JsonChar (['\\','u'] ++ cs) c
  | surrogate {hi lo h l c} : HexQuad hi h → HexQuad lo l →
      55296 ≤ h → h < 56320 → 56320 ≤ l → l < 57344 →
      c.toNat = 65536 + (h - 55296)*1024 + (l - 56320) →
      JsonChar (['\\','u'] ++ hi ++ ['\\','u'] ++ lo) c

/-- A decoded string's sequence of JSON character encodings, without surrounding quotes. -/
inductive JsonString : List Char → List Char → Prop
  | nil : JsonString [] []
  | cons {chunk rest c cs} : JsonChar chunk c → JsonString rest cs → JsonString (chunk ++ rest) (c :: cs)

mutual
/-- A complete JSON value, with whitespace admitted around every value. -/
inductive JsonText : List Char → RecordJson → Prop
  | space {l text r j} : JsonSpace l → JsonAtom text j → JsonSpace r → JsonText (l ++ text ++ r) j
/-- The JSON value grammar; object members and array elements are interpreted completely. -/
inductive JsonAtom : List Char → RecordJson → Prop
  | null : JsonAtom "null".toList .null
  | bool (b : Bool) : JsonAtom (if b then "true".toList else "false".toList) (.bool b)
  | number {cs} : JsonNumber cs → JsonAtom cs (.number (String.ofList cs))
  | string {cs decoded} : JsonString cs decoded →
      JsonAtom (['"'] ++ cs ++ ['"']) (.string (String.ofList decoded))
  | array {cs js} : JsonElements cs js → JsonAtom (['['] ++ cs ++ [']']) (.array js)
  | object {cs fields} : JsonMembers cs fields → JsonAtom (['{'] ++ cs ++ ['}']) (.object fields)
/-- JSON array contents, including empty arrays. -/
inductive JsonElements : List Char → List RecordJson → Prop
  | nil {ws} : JsonSpace ws → JsonElements ws []
  | one {cs j} : JsonText cs j → JsonElements cs [j]
  | cons {cs rest j js} : JsonText cs j → JsonElements rest js → js ≠ [] →
      JsonElements (cs ++ [','] ++ rest) (j :: js)
/-- JSON object contents, with complete member coverage and no discarded suffix. -/
inductive JsonMembers : List Char → List (String × RecordJson) → Prop
  | nil {ws} : JsonSpace ws → JsonMembers ws []
  | one {key val k v} : JsonText key (.string k) → JsonText val v →
      JsonMembers (key ++ [':'] ++ val) [(k,v)]
  | cons {key val rest k v fields} : JsonText key (.string k) → JsonText val v →
      JsonMembers rest fields → fields ≠ [] →
      JsonMembers (key ++ [':'] ++ val ++ [','] ++ rest) ((k,v) :: fields)
end

/-- UTF-8 bytes of an input line interpreted by the declarative JSON grammar. -/
def RecordLine (bytes : List Std.U8) (j : RecordJson) : Prop :=
  ∃ text, String.fromUTF8? ((⟨(bytes.map fun b => UInt8.ofNat b.val).toArray⟩ : ByteArray)) = some text ∧ JsonText text.toList j

namespace RecordJson
/-- Read an object field without consulting any kernel index map. -/
def field : RecordJson → String → Option RecordJson
  | .object fs, key => (fs.find? (fun p => p.1 == key)).map Prod.snd
  | _, _ => none
/-- Require exactly the specified object members, with no duplicates. -/
def exact (j : RecordJson) (keys : List String) : Option Unit := do
  let .object fs := j | none
  if fs.length = keys.length ∧ (fs.map Prod.fst).Nodup ∧ ∀ k ∈ keys, k ∈ fs.map Prod.fst then some () else none
/-- Read a nonnegative integer written as decimal JSON digits. -/
def nat : RecordJson → Option Nat
  | .number s => if s.toList.all (fun c => '0' ≤ c && c ≤ '9') then s.toNat? else none
  | _ => none
/-- Read a JSON string. -/
def str : RecordJson → Option String | .string s => some s | _ => none
/-- Read a JSON Boolean. -/
def boolean : RecordJson → Option Bool | .bool b => some b | _ => none
/-- Read a JSON array, retaining every element. -/
def elements : RecordJson → Option (List RecordJson) | .array xs => some xs | _ => none
/-- Read a natural-valued field. -/
def num (j : RecordJson) (k : String) : Option Nat := j.field k >>= nat
/-- Read a Boolean-valued field. -/
def flag (j : RecordJson) (k : String) : Option Bool := j.field k >>= boolean
/-- Read a string-valued field. -/
def text (j : RecordJson) (k : String) : Option String := j.field k >>= str
end RecordJson

/-- An original recursor rule with mathematical names and expressions. -/
structure SourceRule where
  ctor : ConLeche.Name
  nfields : Nat
  rhs : ConLeche.Expr

/-- Declaration kinds and all original package metadata needed by dependency closure and installation. -/
inductive SourceKind where
  | axiomK
  | definition : ConLeche.ReducibilityHint → String → SourceKind
  | opaqueK
  | theoremK
  | inductiveK : Nat → Nat → List ConLeche.Name → Nat → Bool → Bool → SourceKind
  | constructorK : ConLeche.Name → Nat → Nat → Nat → SourceKind
  | recursorK : Nat → Nat → Nat → Nat → List SourceRule → Bool → Option ConLeche.Name → SourceKind
  | quotient : String → SourceKind

/-- An original declaration signature, body and metadata, independent of rewindable handles. -/
structure SourceDecl where
  «name» : ConLeche.Name
  kind : SourceKind
  params : List ConLeche.Name
  type : ConLeche.Expr
  value : Option ConLeche.Expr
  all : List ConLeche.Name
  isUnsafe : Bool

/-- Unsafe status retained by a source record, including a definition's safety tag. -/
def SourceDecl.unsafeFlag (d : SourceDecl) : Bool :=
  d.isUnsafe || match d.kind with | .definition _ safety => safety == "unsafe" | _ => false

/-- Partial status is the definition's explicit safety tag. -/
def SourceDecl.partialFlag (d : SourceDecl) : Bool :=
  match d.kind with | .definition _ safety => safety == "partial" | _ => false

/-- Flagged declarations are installed without a typing certificate. -/
def SourceDecl.Flagged (d : SourceDecl) : Prop :=
  d.unsafeFlag = true ∨ d.partialFlag = true

/-- Safe, total source declarations have neither uninterpreted-entry flag. -/
def SourceDecl.Safe (d : SourceDecl) : Prop :=
  d.unsafeFlag = false ∧ d.partialFlag = false

/-- Every source record is either safe and total or flagged. -/
theorem SourceDecl.safe_or_flagged (d : SourceDecl) : d.Safe ∨ d.Flagged := by
  unfold Safe Flagged
  cases d.unsafeFlag <;> cases d.partialFlag <;> simp

/-- A safe, total source cannot also be flagged. -/
theorem SourceDecl.Safe.not_flagged {d : SourceDecl} (h : d.Safe) : ¬ d.Flagged := by
  rcases h with ⟨hu, hp⟩
  simp [Flagged, hu, hp]

/-- A source declaration record preserves the entire original mutual package as one event. -/
inductive SourceEvent where
  | constant : SourceDecl → SourceEvent
  | inductiveK : List SourceDecl → List SourceDecl → List SourceDecl → SourceEvent

/-- All declarations in a source event, ordered by the package's three original arrays. -/
def SourceEvent.declarations : SourceEvent → List SourceDecl
  | .constant d => [d]
  | .inductiveK types ctors recs => types ++ ctors ++ recs

/-- Export-index tables built in record order, with distinguished anonymous name and zero universe. -/
structure RecordTables where
  names : Nat → Option ConLeche.Name
  levels : Nat → Option ConLeche.Level
  exprs : Nat → Option ConLeche.Expr

/-- The export tables before the first record. -/
def RecordTables.empty : RecordTables :=
  ⟨fun i => if i = 0 then some (ConLeche.Name.ofLeanName .anonymous) else none,
   fun i => if i = 0 then some .zero else none, fun _ => none⟩

/-- Resolve a name-valued field against the preceding records. -/
def RecordTables.name (s : RecordTables) (j : RecordJson) (k : String) : Option ConLeche.Name :=
  j.num k >>= s.names
/-- Resolve an expression-valued field against the preceding records. -/
def RecordTables.expr (s : RecordTables) (j : RecordJson) (k : String) : Option ConLeche.Expr :=
  j.num k >>= s.exprs
/-- Resolve every name in an array-valued field against the preceding records. -/
def RecordTables.nameList (s : RecordTables) (j : RecordJson) (k : String) : Option (List ConLeche.Name) := do
  let xs ← j.field k >>= RecordJson.elements
  xs.mapM (fun x => x.nat >>= s.names)

/-- Resolve an original signature; universe parameter order and unsafe flags are retained. -/
def readSignature (s : RecordTables) (j : RecordJson) (kind : SourceKind)
    (value : Option ConLeche.Expr) (all : List ConLeche.Name) : Option SourceDecl := do
  let n ← s.name j "name"
  let ps ← s.nameList j "levelParams"
  let ty ← s.expr j "type"
  let isUnsafe ← match j.field "isUnsafe" with | none => some false | some b => b.boolean
  pure ⟨n, kind, ps, ty, value, all, isUnsafe⟩

/-- Resolve all fields of an original recursor rule. -/
def readSourceRule (s : RecordTables) (j : RecordJson) : Option SourceRule := do
  j.exact ["ctor", "nfields", "rhs"]
  pure ⟨← s.name j "ctor", ← j.num "nfields", ← s.expr j "rhs"⟩

/-- Resolve all fields of an original inductive type, constructor or recursor record. -/
def readPackageDecl (s : RecordTables) (tag : String) (j : RecordJson) : Option SourceDecl := do
  let _ ← j.flag "isUnsafe"
  if tag = "type" then
    j.exact ["name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested", "isRec", "isUnsafe", "isReflexive"]
    let kind := SourceKind.inductiveK (← j.num "numParams") (← j.num "numIndices")
      (← s.nameList j "ctors") (← j.num "numNested") (← j.flag "isRec") (← j.flag "isReflexive")
    readSignature s j kind none (← s.nameList j "all")
  else if tag = "ctor" then
    j.exact ["name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe"]
    readSignature s j (.constructorK (← s.name j "induct") (← j.num "cidx")
      (← j.num "numParams") (← j.num "numFields")) none []
  else if tag = "rec" then
    j.exact ["name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"]
    let rules ← (← j.field "rules" >>= RecordJson.elements).mapM (readSourceRule s)
    readSignature s j (.recursorK (← j.num "numParams") (← j.num "numIndices")
      (← j.num "numMotives") (← j.num "numMinors") rules (← j.flag "k") none) none (← s.nameList j "all")
  else none

/-- Resolve a declaration record completely, including erased proof bodies and original package arrays. Unknown declaration tags have no interpretation. -/
def readSourceEvent (s : RecordTables) (tag : String) (j : RecordJson) : Option SourceEvent := do
  if tag = "inductive" then
    j.exact ["types", "ctors", "recs"]
    pure (.inductiveK (← (← j.field "types" >>= RecordJson.elements).mapM (readPackageDecl s "type"))
      (← (← j.field "ctors" >>= RecordJson.elements).mapM (readPackageDecl s "ctor"))
      (← (← j.field "recs" >>= RecordJson.elements).mapM (readPackageDecl s "rec")))
  else if tag = "quot" then
    j.exact ["name", "levelParams", "type", "kind"]
    let k ← j.text "kind"
    if k ∈ ["type", "ctor", "lift", "ind"] then
      return .constant (← readSignature s j (.quotient k) none [])
    else none
  else
    let keys ← if tag = "axiom" then some ["name", "levelParams", "type", "isUnsafe"]
      else if tag = "def" then some ["name", "levelParams", "type", "value", "hints", "safety", "all"]
      else if tag = "opaque" then some ["name", "levelParams", "type", "value", "isUnsafe", "all"]
      else if tag = "thm" then some ["name", "levelParams", "type", "value", "all"] else none
    j.exact keys
    let value ← if tag = "axiom" then some none else some <$> s.expr j "value"
    let all ← if tag = "axiom" then some [] else s.nameList j "all"
    let kind ← if tag = "axiom" then some .axiomK else if tag = "opaque" then some .opaqueK
      else if tag = "thm" then some .theoremK else do
        let h ← j.field "hints"
        let hint ← match h.str with
          | some "abbrev" => some .abbrev
          | some "opaque" => some .opaque
          | _ => do h.exact ["regular"]; pure (.regular (← h.num "regular"))
        let safety ← j.text "safety"
        if safety ∈ ["safe", "unsafe", "partial"] then pure (.definition hint safety) else none
    pure (.constant (← readSignature s j kind value all))

/-- Resolve an expression constructor from earlier export indices. Binder names and all universe arguments are resolved even when erased from the mathematical syntax. -/
def readRecordExpr (s : RecordTables) (tag : String) (j : RecordJson) : Option ConLeche.Expr := do
  if tag = "bvar" then pure (.bvar (← j.nat))
  else if tag = "sort" then pure (.sort (← j.nat >>= s.levels))
  else if tag = "const" then
    j.exact ["name", "us"]
    pure (.const (← s.name j "name") (← (← j.field "us" >>= RecordJson.elements).mapM (fun x => x.nat >>= s.levels)))
  else if tag = "app" then
    j.exact ["fn", "arg"]
    pure (.app (← s.expr j "fn") (← s.expr j "arg"))
  else if tag = "lam" ∨ tag = "forallE" then
    j.exact ["name", "type", "body", "binderInfo"]
    let _ ← s.name j "name"
    let info ← j.text "binderInfo"
    if info ∈ ["default", "implicit", "strictImplicit", "instImplicit"] then
      let a ← s.expr j "type"
      let b ← s.expr j "body"
      pure (if tag = "lam" then .lam a b else .forallE a b)
    else none
  else if tag = "letE" then
    j.exact ["name", "type", "value", "body", "nondep"]
    let _ ← s.name j "name"
    let _ ← j.flag "nondep"
    pure (.letE (← s.expr j "type") (← s.expr j "value") (← s.expr j "body"))
  else if tag = "proj" then
    j.exact ["typeName", "idx", "struct"]
    pure (.proj (← s.name j "typeName") (← j.num "idx") (← s.expr j "struct"))
  else if tag = "natVal" then
    let text ← j.str
    if text.toList.all (fun c => '0' ≤ c && c ≤ '9') then pure (.lit (.natVal (← text.toNat?))) else none
  else if tag = "strVal" then pure (.lit (.strVal (← j.str)))
  else if tag = "mdata" then
    j.exact ["expr", "data"]
    s.expr j "expr"
  else none

/-- Resolve a universe constructor against earlier name and universe records, without assuming syntactic normalization by the kernel. -/
def readRecordLevel (s : RecordTables) (tag : String) (j : RecordJson) : Option ConLeche.Level := do
  if tag = "succ" then pure (.succ (← j.nat >>= s.levels))
  else if tag = "param" then pure (.param (← j.nat >>= s.names))
  else if tag = "max" ∨ tag = "imax" then
    let [a,b] ← j.elements | none
    let u ← a.nat >>= s.levels
    let v ← b.nat >>= s.levels
    pure (if tag = "max" then .max u v else .imax u v)
  else none

/-- Interpret one whole non-metadata record. The next tables differ at precisely its new index; declaration records preserve the tables. -/
inductive RecordStep : RecordTables → RecordJson → RecordTables → Option SourceEvent → Prop
  | name {s j id tag part pre n} : j.exact ["in", tag] = some () → j.num "in" = some id →
      j.field tag = some part → s.names id = none →
      ((tag = "str" ∧ part.exact ["pre", "str"] = some () ∧ s.name part "pre" = some pre ∧
          ∃ text, part.text "str" = some text ∧ n = .str pre text) ∨
       (tag = "num" ∧ part.exact ["pre", "i"] = some () ∧ s.name part "pre" = some pre ∧
          ∃ k, part.num "i" = some k ∧ n = .num pre k)) →
      RecordStep s j { s with names := fun k => if k = id then some n else s.names k } none
  | level {s j id tag part u} : j.exact ["il", tag] = some () → j.num "il" = some id →
      j.field tag = some part → s.levels id = none → readRecordLevel s tag part = some u →
      RecordStep s j { s with levels := fun k => if k = id then some u else s.levels k } none
  | expr {s j id tag part e} : j.exact ["ie", tag] = some () → j.num "ie" = some id →
      j.field tag = some part → s.exprs id = none → readRecordExpr s tag part = some e →
      RecordStep s j { s with exprs := fun k => if k = id then some e else s.exprs k } none
  | declaration {s j tag part event} : j.exact [tag] = some () → j.field tag = some part →
      readSourceEvent s tag part = some event → RecordStep s j s (some event)

/-- A source event's one-based NDJSON line number. -/
structure LocatedEvent where
  position : Nat
  event : SourceEvent

/-- Interpret every remaining line in order; no unrecognized line can be skipped. -/
inductive RecordStream : List Std.U8 → Nat → RecordTables → List LocatedEvent → RecordTables → Prop
  | nil {line s} : RecordStream [] line s [] s
  | next {bytes line s j s' event rest final} : bytes ≠ [] → RecordLine (Shell.firstLine bytes) j →
      RecordStep s j s' event → RecordStream (bytes.drop ((Shell.firstLine bytes).length + 1)) (line + 1) s' rest final →
      RecordStream bytes line s (match event with | none => rest | some e => ⟨line,e⟩ :: rest) final

/-- Complete NDJSON interpretation: the first line is supported 3.1 metadata, and every following line has a record interpretation using only preceding indices. -/
def RecordsRead (bytes : List Std.U8) (events : List LocatedEvent) : Prop :=
  ∃ header version final, bytes ≠ [] ∧ RecordLine (Shell.firstLine bytes) header ∧
    header.exact ["meta"] = some () ∧
    (header.field "meta" >>= fun m => m.field "format" >>= fun f => f.text "version") = some version ∧
    version.toList.take 4 = "3.1.".toList ∧ DecimalDigits (version.toList.drop 4) ∧
    RecordStream (bytes.drop ((Shell.firstLine bytes).length + 1)) 2 RecordTables.empty events final

/-- An atom is a JSON text with empty surrounding whitespace. -/
theorem JsonText.atom {cs j} (h : JsonAtom cs j) : JsonText cs j := by
  simpa using JsonText.space (l := []) (r := []) (by simp [JsonSpace]) h (by simp [JsonSpace])

/-- A sequence of printable non-quote, non-backslash characters encodes itself in JSON strings. -/
theorem JsonString.plain {cs : List Char}
    (h : ∀ c ∈ cs, 32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\') : JsonString cs cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨hc, hq, hb⟩ := h c (by simp)
    exact .cons (.plain hc hq hb) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

/-- A plain string's quoted spelling has its actual decoded value. -/
theorem JsonText.plainString (text : String)
    (h : ∀ c ∈ text.toList, 32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\') :
    JsonText (['"'] ++ text.toList ++ ['"']) (.string text) := by
  simpa using JsonText.atom (JsonAtom.string (JsonString.plain h))

/-- A singleton object retains both its key and its complete value. -/
theorem JsonText.singletonObject {key value k v} (hk : JsonText key (.string k)) (hv : JsonText value v) :
    JsonText (['{'] ++ (key ++ [':'] ++ value) ++ ['}']) (.object [(k,v)]) :=
  .atom (.object (.one hk hv))

/-- The declarative NDJSON relation admits a complete supported metadata-only export. -/
theorem recordsRead_satisfiable : ∃ bytes, RecordsRead bytes [] := by
  let bytes : List Std.U8 := [123#u8, 34#u8, 109#u8, 101#u8, 116#u8, 97#u8, 34#u8, 58#u8, 123#u8, 34#u8, 102#u8, 111#u8, 114#u8, 109#u8, 97#u8, 116#u8, 34#u8, 58#u8, 123#u8, 34#u8, 118#u8, 101#u8, 114#u8, 115#u8, 105#u8, 111#u8, 110#u8, 34#u8, 58#u8, 34#u8, 51#u8, 46#u8, 49#u8, 46#u8, 48#u8, 34#u8, 125#u8, 125#u8, 125#u8]
  let header : RecordJson := .object [("meta", .object [("format", .object [("version", .string "3.1.0")])])]
  have first : Shell.firstLine bytes = bytes := by decide
  refine ⟨bytes, header, "3.1.0", RecordTables.empty, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [first]
    refine ⟨"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}", by decide, ?_⟩
    exact JsonText.singletonObject (JsonText.plainString "meta" (by decide))
      (JsonText.singletonObject (JsonText.plainString "format" (by decide))
        (JsonText.singletonObject (JsonText.plainString "version" (by decide))
          (JsonText.plainString "3.1.0" (by decide))))
  · decide
  · decide
  · decide
  · simp [DecimalDigits]
  · rw [first]
    change RecordStream [] 2 RecordTables.empty [] RecordTables.empty
    exact .nil

/-- Every interpreted declaration event retains its source decoder call. -/
theorem RecordStream.event_read {bytes line tables events final}
    (stream : RecordStream bytes line tables events final) {located}
    (member : located ∈ events) :
    ∃ tables tag part, readSourceEvent tables tag part = some located.event := by
  induction stream with
  | nil => cases member
  | @next bytes line tables json nextTables event rest final nonempty lineRead step tail ih =>
    cases event with
    | none => exact ih member
    | some event =>
      rcases List.mem_cons.mp member with rfl | member
      · cases step with
        | declaration exact field read => exact ⟨_, _, _, read⟩
      · exact ih member

/-- Whole-record interpretation retains the decoder of each declaration event. -/
theorem RecordsRead.event_read {bytes events} (reading : RecordsRead bytes events)
    {located} (member : located ∈ events) :
    ∃ tables tag part, readSourceEvent tables tag part = some located.event := by
  obtain ⟨_, _, _, _, _, _, _, _, _, stream⟩ := reading
  exact stream.event_read member

/-- Exact source objects have no fields outside their duplicate-free key list. -/
theorem RecordJson.exact_absent {json : RecordJson} {keys : List String} {key : String}
    (shape : json.exact keys = some ()) (unique : keys.Nodup) (absent : key ∉ keys) :
    json.field key = none := by
  cases json <;> simp only [RecordJson.exact, reduceCtorEq] at shape
  rename_i fields
  split at shape
  · rename_i valid
    have outside : key ∉ fields.map Prod.fst := by
      intro member
      have subset : key :: keys ⊆ fields.map Prod.fst := by
        intro candidate member'
        rcases List.mem_cons.mp member' with rfl | member'
        · exact member
        · exact valid.2.2 candidate member'
      have bound := (List.nodup_cons.mpr ⟨absent, unique⟩).length_le_of_subset subset
      simp only [List.length_cons, List.length_map] at bound
      omega
    unfold RecordJson.field
    have none : fields.find? (fun p => p.1 == key) = none := by
      apply List.find?_eq_none.mpr
      intro pair member
      simp only [beq_iff_eq]
      intro equal
      exact outside (List.mem_map.mpr ⟨pair, member, equal⟩)
    simp [none]
  · cases shape

open Lean Elab Tactic Meta in
/-- Inspect an Option computation before exposing its next source-decoding step. -/
elab "guard_source_bind" h:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId h))
  let args := ht.getAppArgs
  unless ht.getAppFn.isConstOf ``Eq && args.size == 3 do throwError "expected an equality"
  let lhs := args[1]!
  unless lhs.getAppFn.isConstOf ``Option.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected an Option bind"

open Lean Elab Tactic Meta in
/-- Split the outer source-decoding conditional before reducing either branch. -/
elab "source_split_if" h:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId h))
  let lhs := ht.getAppArgs[1]!
  unless lhs.isAppOfArity ``ite 5 do throwError "expected an outer conditional"
  let proposition ← Term.exprToSyntax lhs.getAppArgs[1]!
  evalTactic (← `(tactic| by_cases sourceCondition : ($proposition:term)))
  evalTactic (← `(tactic| all_goals first
    | (rw [if_pos sourceCondition] at $h:ident)
    | (rw [if_neg sourceCondition] at $h:ident)))

open Lean Elab Tactic Meta in
/-- Split a source-decoding match at the head of the remaining computation. -/
elab "source_split_match" h:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId h))
  unless ← isMatcherApp ht.getAppArgs[1]! do throwError "expected an outer match"
  evalTactic (← `(tactic| split at $h:ident))

/-- A resolved signature retains its specified source kind. -/
theorem readSignature_kind {tables json kind value all source}
    (read : readSignature tables json kind value all = some source) : source.kind = kind := by
  unfold readSignature at read
  simp only [Option.bind_eq_bind, Option.pure_def] at read
  repeat' (first
    | contradiction
    | (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
    | split at read
    | simp only [Option.bind_some] at read)
  all_goals cases Option.some.inj read; rfl

/-- A theorem signature without an unsafe field is safe and total. -/
theorem readSignature_theorem_safe {tables json value all source}
    (absent : json.field "isUnsafe" = none)
    (read : readSignature tables json .theoremK value all = some source) : source.Safe := by
  unfold readSignature at read
  simp only [absent, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at read
  repeat' (rw [Option.bind_eq_some_iff] at read; obtain ⟨_, _, read⟩ := read)
  cases Option.some.inj read
  simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag]

/-- Source package records never introduce theorem declarations. -/
theorem readPackageDecl_not_theorem {tables tag json source}
    (read : readPackageDecl tables tag json = some source) : source.kind ≠ .theoremK := by
  unfold readPackageDecl at read
  simp only [Option.bind_eq_bind, Option.pure_def] at read
  obtain ⟨flag, flagRead, read⟩ := Option.bind_eq_some_iff.mp read
  source_split_if read
  · repeat' (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
    have actual := readSignature_kind read
    simp [actual]
  · source_split_if read
    · repeat' (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
      have actual := readSignature_kind read
      simp [actual]
    · source_split_if read
      · repeat' (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
        have actual := readSignature_kind read
        simp [actual]
      · cases read

/-- Successful list decoding supplies the decoder call for every output element. -/
theorem option_mapM_member {α β} {f : α → Option β} {inputs : List α} {outputs : List β}
    (read : inputs.mapM f = some outputs) {output} (member : output ∈ outputs) :
    ∃ input ∈ inputs, f input = some output := by
  induction inputs generalizing outputs with
  | nil => simp at read; subst outputs; cases member
  | cons head tail ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at read
    obtain ⟨first, firstRead, rest, restRead, equal⟩ := read
    cases equal
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨head, by simp, firstRead⟩
    · obtain ⟨input, inputMember, inputRead⟩ := ih restRead member
      exact ⟨input, by simp [inputMember], inputRead⟩

/-- The source theorem record has no uninterpreted-entry flags. -/
theorem readSourceEvent_theorem_safe {tables tag json event source}
    (read : readSourceEvent tables tag json = some event)
    (member : source ∈ event.declarations) (kind : source.kind = .theoremK) : source.Safe := by
  by_cases inductiveTag : tag = "inductive"
  · simp only [readSourceEvent, inductiveTag, ↓reduceIte, Option.bind_eq_bind,
      Option.pure_def] at read
    repeat' (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
    cases Option.some.inj read
    simp only [SourceEvent.declarations, List.mem_append] at member
    rcases member with (member | member) | member
    all_goals
      obtain ⟨input, _, called⟩ := option_mapM_member (by assumption) member
      exact (readPackageDecl_not_theorem called kind).elim
  · by_cases quotientTag : tag = "quot"
    · simp only [readSourceEvent, inductiveTag, quotientTag, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def] at read
      repeat' (first
        | (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
        | source_split_if read)
      all_goals try contradiction
      all_goals cases Option.some.inj read
      all_goals simp only [SourceEvent.declarations, List.mem_singleton] at member
      all_goals subst source
      all_goals have actual := readSignature_kind (by assumption)
      all_goals rw [actual] at kind
      all_goals cases kind
    · by_cases axiomTag : tag = "axiom" <;>
        by_cases definitionTag : tag = "def" <;>
        by_cases opaqueTag : tag = "opaque" <;>
        by_cases theoremTag : tag = "thm"
      all_goals try (solve | exfalso; simp_all)
      all_goals simp only [readSourceEvent, inductiveTag, quotientTag, axiomTag,
        definitionTag, opaqueTag, theoremTag, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_none] at read
      all_goals repeat' (first
        | contradiction
        | (guard_source_bind read; obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read)
        | source_split_if read
        | source_split_match read
        | simp only [Option.bind_some, Option.bind_none] at read)
      all_goals try contradiction
      all_goals cases Option.some.inj read
      all_goals simp only [SourceEvent.declarations, List.mem_singleton] at member
      all_goals subst source
      all_goals have actual := readSignature_kind (by assumption)
      all_goals rw [actual] at kind
      all_goals try cases kind
      all_goals
        have shape : json.exact ["name", "levelParams", "type", "value", "all"] = some () := by assumption
        have absent := RecordJson.exact_absent shape (by decide) (key := "isUnsafe") (by decide)
        apply readSignature_theorem_safe absent
        assumption

/-- Every theorem in a complete source interpretation is safe and total. -/
theorem theorem_record_safe {bytes events located source} (reading : RecordsRead bytes events)
    (eventMember : located ∈ events) (member : source ∈ located.event.declarations)
    (kind : source.kind = .theoremK) : source.Safe := by
  obtain ⟨tables, tag, part, read⟩ := reading.event_read eventMember
  exact readSourceEvent_theorem_safe read member kind

end
end Kernel.Proof.Spec
