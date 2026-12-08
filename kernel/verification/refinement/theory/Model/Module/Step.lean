module

public import Model.Module.Section

/-!
# Module-layer transition system (`KM.Step`) and invariant (`KM.Inv`) (milestone 6a §2.3)

Helper predicates (`freshNative`, `NoUnowned`, `ImportsInstalled`, `ValidMask`, `maskOf`,
`ImportsEntered`, `AllChecked`, `SectionsMatch`, `IsCopyOf`, `MarksPaired`, `ArtifactsClosed`,
`ViewOK`, `FixedNamesUnrelocated`, `QuotUnique`), module calls and outcomes (`MCall`, `MOutcome`),
the transition relation `KM.Step`, snapshot/freeze state constructors (`FrozenK`,
`KM.loadBootstrap`, `KM.thaw`), the invariant `KM.Inv`, and preservation theorems
(`KM.inv_init`, `KM.inv_step`, `KM.inv_loadBootstrap`, `KM.inv_thaw`, `KM.sound_of_inv`).
-/

@[expose] public section

namespace Model

/-! ### Helper predicates for `KM.Step` and `KM.Inv` (§2.3) -/

/-- `n` is a kernel-minted copy of `base` (`views.rs:744-747`). -/
def IsCopyOf (base n : Name) : Prop :=
  ∃ k : Nat, n = .num (.str base "_leap_copy") k

/-- Native module identity `(i, s)` is non-empty and fresh in `k` (`views.rs:533-540`). -/
def freshNative (i : ModIdx) (s : String) (k : KM) : Prop :=
  s ≠ "" ∧
  (∀ p ∈ k.natives, p.1 ≠ i ∧ p.2 ≠ s) ∧
  (∀ a ∈ k.artifacts, a.1 ≠ i ∧ a.2.2.name ≠ s) ∧
  (∀ v, k.view = some v → v.module ≠ i)

/-- Every entry installed in `k` is owned by some module (`artifact/mod.rs:210`). -/
def NoUnowned (k : KM) : Prop :=
  ∀ e ∈ k.entries, e.owner.isSome

/-- Every entry installed in `k` has been checked (`snapshot.rs`, `snapshot/thaw.rs`). -/
def AllChecked (k : KM) : Prop :=
  ∀ e ∈ k.entries, e.checked = true

/-- All direct imports of `M` are installed in `k` with matching hash and toolchain, and `M`
itself is registered under `M.name` and not yet installed (`artifact/mod.rs:40-42, 178-188, 207`). -/
def ImportsInstalled (k : KM) (M : ModuleArg) : Prop :=
  k.nativeNameOf M.index = some M.name ∧
  k.artifactOf M.index = none ∧
  ∀ p ∈ M.imports,
    ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = M.toolchain

/-- Root view entry precondition (`views.rs:627-638, 181-198`): `i` is not a registered native
module and not already installed, `s` is non-empty and fresh among installed artifact names, and
every direct import in `imports` is installed. -/
def ImportsEntered (k : KM) (i : ModIdx) (s : String) (imports : List ModIdx) : Prop :=
  s ≠ "" ∧
  k.nativeNameOf i = none ∧
  k.artifactOf i = none ∧
  (∀ a ∈ k.artifacts, a.2.2.name ≠ s) ∧
  ∀ imp ∈ imports, (k.artifactOf imp).isSome

/-- Partial-axiom mask precondition (`views.rs:222-257, 649`): every `(modIdx, actualName)` names
an installed partial (non-unsafe) row owned by a module in `allowedMods`, and non-empty masks
require all earlier entries to be checked. -/
def ValidMask (k : KM) (allowedMods : List ModIdx) (axioms : List (ModIdx × Name)) : Prop :=
  (axioms ≠ [] → AllChecked k) ∧
  ∀ p ∈ axioms,
    p.1 ∈ allowedMods ∧
    k.ownerOf p.2 = some p.1 ∧
    ∃ r, findRow k.toK.entries p.2 = some r ∧ r.partialFlag = true ∧ r.unsafeFlag = false

/-- Build the `MaskedDef` list for `axioms` from `k`'s installed rows (`views.rs:253`). -/
def maskOf (k : KM) (axioms : List (ModIdx × Name)) : List MaskedDef :=
  axioms.filterMap fun (_, n) =>
    (findRow k.toK.entries n).map fun r => ⟨n, r⟩

/-- `secs` matches `k.artifacts` one-to-one with matching hashes and toolchain `tc`
(`snapshot.rs:103-112`, `artifact/io/bootstrap.rs`). -/
def SectionsMatch (k : KM) (secs : List (ModIdx × Digest)) (tc : Digest) : Prop :=
  (secs.map Prod.fst).Nodup ∧
  (∀ p ∈ secs, ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = tc) ∧
  (∀ a ∈ k.artifacts, (a.1, a.2.2.hash) ∈ secs)

/-- Declaration-level dependency, visibility, and module checks for `declareNow` /
`declareDeferred` (`parse.rs:1578-1622`, `views.rs:799-809, 953-961`, §2.3). -/
def DeclareViewOK (k : KM) (d : Decl) (sp : List Name) (rs : List Row) : Prop :=
  (k.isRoot = true → k.view.isSome) ∧
  (∀ n ∈ sp, n ∈ fixedNames ∧ n ∈ spelledNames ∧
    n ∈ (allRows k.toK.entries).map (·.name) ∧ Visible k n) ∧
  (∀ n ∈ d.mentions ++ rs.flatMap Row.refs,
    (n ∈ (allRows k.toK.entries).map (·.name) ∧ Visible k n) ∨ n ∈ rs.map (·.name)) ∧
  (∀ v, k.view = some v → (k.nativeNameOf v.module).isSome →
    ∀ r ∈ rs, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) ∧
  (∀ r ∈ rs, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → qk ≠ .type →
    k.ownerOf fam = k.view.map (·.module))

/-! ### Module calls, outcomes, and `KM.Step` -/

/-- Calls on a single `KM` state (lifted 1a calls plus module/root/artifact/snapshot calls). -/
inductive MCall where
  | session (c : Call)
  | nameNative (i : ModIdx) (s : String)
  | beginModule (M : ModuleArg)
  | commitModule (M : ModuleArg) (prov : Provenance)
  | importModule (M : ModuleArg) (bytes : List UInt8) (hash : Digest)
  | rollbackModule
  | enterRootView (i : ModIdx) (s : String) (imports : List ModIdx) (axioms : List (ModIdx × Name))
  | writeBootstrap (path : String) (secs : List (ModIdx × Digest)) (tc : Digest)
  deriving DecidableEq

/-- Outcomes of `KM.Step`. -/
inductive MOutcome where
  | ok
  | err
  | answer (a : QueryAnswer)
  | section (bytes : List UInt8) (hash : Digest)
  | bytes (imgBytes : List UInt8)
  deriving DecidableEq

/-- `KM.Step blake3 k c o k'`: transition relation of the module-layer model (§2.3),
parameterized by `blake3 : List UInt8 → Digest`. -/
inductive KM.Step (blake3 : List UInt8 → Digest) : KM → MCall → MOutcome → KM → Prop where
  | other {k o} :
      KM.Step blake3 k (.session .other) o k
  | declareIdentical {k d} :
      k.failed = false → Identical k.toK.entries d →
      KM.Step blake3 k (.session (.declare d)) .ok k
  | declareNow {k d sp rs} :
      k.failed = false → Immediate d →
      RowsOf k.toK.entries d rs → Checks sp k.toK.entries d rs →
      DeclareViewOK k d sp rs →
      KM.Step blake3 k (.session (.declare d)) .ok
        { k with entries := k.entries ++ [⟨⟨d, rs, true, sp⟩, k.view.map (·.module), false⟩] }
  | declareDeferred {k d sp rs} :
      k.failed = false → ¬ Immediate d →
      RowsOf k.toK.entries d rs →
      DeclareViewOK k d sp rs →
      KM.Step blake3 k (.session (.declare d)) .ok
        { k with entries := k.entries ++ [⟨⟨d, rs, false, sp⟩, k.view.map (·.module), false⟩] }
  | declareRefused {k d} :
      KM.Step blake3 k (.session (.declare d)) .err { k with failed := true }
  | flush {k} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session .flush) .ok k.flushed
  | flushRefused {k} :
      KM.Step blake3 k (.session .flush) .err { k with failed := true }
  | query {k q a} :
      k.failed = false → k.toK.FlushOK → Answers k.flushed.toK.entries q a →
      KM.Step blake3 k (.session (.query q)) (.answer a) k.flushed
  | checkpoint {k} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session .checkpoint) .ok
        { k.flushed with marks := ⟨k.entries.length, .session, k.view, k.masked⟩ :: k.marks }
  | commit {k m ms} :
      k.failed = false → k.toK.FlushOK →
      k.marks = m :: ms → m.kind = .session → (m.view = none → k.view = none) →
      KM.Step blake3 k (.session .commit) .ok { k.flushed with marks := ms }
  | rollback {k m ms} :
      k.marks = m :: ms → m.kind = .session →
      KM.Step blake3 k (.session .rollback) .ok
        { k with
          entries := k.entries.take m.len
          marks := ms
          artifacts := k.artifacts.filter (fun p => p.2.1 ≤ m.len)
          view := m.view
          masked := m.masked
          failed := false }
  | sessionRefusedBefore {k c} :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit ∨ c = .rollback) →
      KM.Step blake3 k (.session c) .err k
  | sessionRefusedInFlush {k c} :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      KM.Step blake3 k (.session c) .err { k with failed := true }
  | sessionRefusedAfter {k c} :
      ((∃ q, c = .query q) ∨ c = .checkpoint) → k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session c) .err k.flushed
  | nameNative {k i s} :
      k.failed = false → k.marks = [] → freshNative i s k →
      KM.Step blake3 k (.nameNative i s) .ok { k with natives := (i, s) :: k.natives }
  | nameNativeRefused {k i s} :
      KM.Step blake3 k (.nameNative i s) .err k
  | beginModule {k M} :
      k.failed = false → k.isRoot = false → k.view = none →
      NoUnowned k → ImportsInstalled k M →
      ValidMask k.flushed (closureOf' k (M.imports.map Prod.fst)) M.partialAxioms →
      k.toK.FlushOK →
      KM.Step blake3 k (.beginModule M) .ok
        { k.flushed with
          marks := ⟨k.entries.length, .modInner, k.view, k.masked⟩ ::
                   ⟨k.entries.length, .modOuter, k.view, k.masked⟩ :: k.marks
          view := some ⟨M.index, closureOf k M, false⟩
          masked := maskOf k.flushed M.partialAxioms }
  | beginModuleRefusedBefore {k M} :
      KM.Step blake3 k (.beginModule M) .err k
  | beginModuleRefusedInFlush {k M} :
      KM.Step blake3 k (.beginModule M) .err { k with failed := true }
  | beginModuleRefusedAfter {k M} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.beginModule M) .err k.flushed
  | commitModule {k M prov v mIn mOut ms σ bytes h} :
      k.failed = false → k.view = some v → v.module = M.index →
      (∀ o, o ∈ v.closure ↔ o ∈ closureOf k M) →
      k.toK.FlushOK →
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      SectionOf k.flushed M σ → Encodes σ bytes → blake3 bytes = h →
      KM.Step blake3 k (.commitModule M prov) (.section bytes h)
        { k.flushed with
          marks := ms
          view := mOut.view
          masked := mOut.masked
          artifacts := (M.index, k.entries.length,
            ⟨M.name, h, M.toolchain, prov, M.imports.map Prod.fst,
              rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts }
  | commitModuleRefused {k M prov mIn mOut ms} :
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      KM.Step blake3 k (.commitModule M prov) .err
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mOut.len)
          failed := false
          view := mOut.view
          masked := mOut.masked }
  | commitModuleUnowned {k M prov} :
      KM.Step blake3 k (.commitModule M prov) .err k
  | importModule {k M bytes h σ ν new} :
      k.failed = false → k.view = none → NoUnowned k → k.toK.FlushOK →
      blake3 bytes = h → Encodes σ bytes → RefsInstalled k.flushed M σ →
      Realized k.flushed M σ ν new →
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) →
      (∀ i (hi : i < new.length),
        let e := new[i]'hi
        let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
        let kExt := { k.flushed with entries := k.flushed.entries ++ new }
        RowsOf pre e.decl e.rows ∧
        Checks e.spelled pre e.decl e.rows ∧
        (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
          n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∧
        (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
          (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∨ n ∈ e.rows.map (·.name)) ∧
        (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
          ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
            ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName)) →
      KM.Step blake3 k (.importModule M bytes h) .ok
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, h, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
            k.artifacts }
  | importModuleRefusedBefore {k M bytes h} :
      KM.Step blake3 k (.importModule M bytes h) .err k
  | importModuleRefusedInFlush {k M bytes h} :
      KM.Step blake3 k (.importModule M bytes h) .err { k with failed := true }
  | importModuleRefusedAfter {k M bytes h} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.importModule M bytes h) .err k.flushed
  | rollbackModule {k mIn mOut ms} :
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      KM.Step blake3 k .rollbackModule .ok
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mOut.len)
          failed := false
          view := mOut.view
          masked := mOut.masked }
  | rollbackModuleRefused {k} :
      KM.Step blake3 k .rollbackModule .err k
  | enterRootView {k i s imports axioms} :
      k.failed = false → k.isRoot = true → k.marks ≠ [] → k.view = none →
      ImportsEntered k i s imports →
      ValidMask k (closureOf' k imports) axioms →
      KM.Step blake3 k (.enterRootView i s imports axioms) .ok
        { k with
          view := some ⟨i, i :: closureOf' k imports, true⟩
          masked := maskOf k axioms }
  | enterRootViewRefused {k i s imports axioms} :
      KM.Step blake3 k (.enterRootView i s imports axioms) .err k
  | writeBootstrap {k path secs tc imgBytes} :
      k.failed = false → k.isRoot = false → k.marks = [] → k.view = none →
      AllChecked k → NoUnowned k → SectionsMatch k secs tc →
      KM.Step blake3 k (.writeBootstrap path secs tc) (.bytes imgBytes) k
  | writeBootstrapRefused {k path secs tc} :
      KM.Step blake3 k (.writeBootstrap path secs tc) .err k

/-! ### Snapshot load, freeze, and thaw (§2.3) -/

/-- Frozen model state produced by `freeze` on a quiescent non-root `KM`. -/
abbrev FrozenK := KM

/-- Quiescence precondition shared by `writeBootstrap` and `freeze`. -/
def KM.Quiescent (k : KM) : Prop :=
  k.failed = false ∧ k.isRoot = false ∧ k.marks = [] ∧ k.view = none ∧ AllChecked k

/-- Initialize a new `KM` from a bootstrap snapshot writer state `k_W` (`loadBootstrap`). -/
def KM.loadBootstrap (k_W : KM) (isRoot : Bool) : KM :=
  { k_W with marks := [], view := none, masked := [], isRoot := isRoot }

/-- Initialize a new `KM` from a frozen state `fr` (`thaw`). -/
def KM.thaw (fr : FrozenK) : KM :=
  { fr with isRoot := false }

/-! ### `KM.Inv` (§2.3) -/

/-- `modInner` sits directly on `modOuter` with matching `(len, none, [])` (since `beginModule`
requires `view = none`), no nested module marks exist beneath `modOuter`, and `modOuter` sits
directly under `modInner`. -/
inductive MarksPaired : List Mark → Prop where
  | nil : MarksPaired []
  | session {m : Mark} {ms : List Mark} :
      m.kind = .session → MarksPaired ms → MarksPaired (m :: ms)
  | modPair {mIn mOut : Mark} {ms : List Mark} :
      mIn.kind = .modInner → mOut.kind = .modOuter →
      mIn.len = mOut.len → mIn.view = none → mOut.view = none →
      mIn.masked = [] → mOut.masked = [] →
      (∀ m ∈ ms, m.kind = .session) →
      MarksPaired ms → MarksPaired (mIn :: mOut :: ms)

/-- Every direct import of an installed artifact appears earlier (in the tail of `k.artifacts`),
giving closure and topological acyclicity simultaneously. -/
inductive ArtifactsClosed : List (ModIdx × Nat × Installed) → Prop where
  | nil : ArtifactsClosed []
  | cons {idx : ModIdx} {ts : Nat} {art : Installed} {rest : List (ModIdx × Nat × Installed)} :
      (∀ d ∈ art.direct, ∃ p ∈ rest, p.1 = d) →
      ArtifactsClosed rest →
      ArtifactsClosed ((idx, ts, art) :: rest)

/-- Well-formedness of a `(view, masked)` pair at entry prefix length `bound`. -/
def ViewOK (k : KM) (bound : Nat) (v? : Option View) (masked : List MaskedDef) : Prop :=
  match v? with
  | none => masked = []
  | some v =>
      v.root = k.isRoot ∧
      v.module ∈ v.closure ∧
      (∀ p ∈ k.artifacts, p.2.1 ≤ bound → p.1 ≠ v.module) ∧
      (∀ o ∈ v.closure, o ≠ v.module →
        ∃ p ∈ k.artifacts, p.1 = o ∧ p.2.1 ≤ bound ∧
          ∀ d ∈ p.2.2.direct, d ∈ v.closure) ∧
      (∀ m ∈ masked,
        ∃ r, findRow ((k.entries.take bound).map (·.toEntry)) m.actualName = some r ∧
          m.original = r ∧ r.partialFlag = true ∧ r.unsafeFlag = false)

/-- In native modules, no row is a relocated copy of any `fixedNames` entry. -/
def FixedNamesUnrelocated (k : KM) : Prop :=
  ∀ e ∈ k.entries, ∀ o, e.owner = some o → (k.nativeNameOf o).isSome →
    ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name

/-- Per-family quotient uniqueness and same-module ownership (`views.rs:953-995`). -/
def QuotUnique (k : KM) : Prop :=
  ∀ (i₁ : Nat) (e₁ : MEntry), k.entries[i₁]? = some e₁ → ∀ r₁ ∈ e₁.rows, ∀ qk fam eqName,
    r₁.kind = .quotient qk fam eqName → qk ≠ .type →
    (∃ eQ ∈ k.entries, ∃ rQ ∈ eQ.rows,
      rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName ∧ e₁.owner = eQ.owner) ∧
    (∀ (i₂ : Nat) (e₂ : MEntry), k.entries[i₂]? = some e₂ → ∀ r₂ ∈ e₂.rows, ∀ eqName₂,
      r₂.kind = .quotient qk fam eqName₂ → i₁ = i₂ ∧ r₁ = r₂)

/-- Reachable-state invariant of the module-layer model `KM` (§2.3). -/
structure KM.Inv (k : KM) : Prop where
  base : Model.Inv k.toK
  marksPaired : MarksPaired k.marks
  rootNoModMarks : k.isRoot = true → ∀ m ∈ k.marks, m.kind = .session
  nativesNodup :
    (k.natives.map Prod.fst).Nodup ∧
    (k.natives.map Prod.snd).Nodup ∧
    ∀ p ∈ k.natives, p.2 ≠ ""
  artifactsMono :
    (k.artifacts.map fun p => p.2.1).Pairwise (· ≥ ·) ∧
    ∀ p ∈ k.artifacts, p.2.1 ≤ k.entries.length
  artifactsNodup :
    (k.artifacts.map Prod.fst).Nodup ∧
    (k.artifacts.map fun p => p.2.2.name).Nodup ∧
    ∀ p ∈ k.artifacts, k.nativeNameOf p.1 = some p.2.2.name
  artifactsClosed : ArtifactsClosed k.artifacts
  artifactRows :
    ∀ p ∈ k.artifacts,
      p.2.2.rows = rowNamesOf ((k.entries.take p.2.1).filter (·.owner == some p.1)) ∧
      ∀ (i : Nat) (e : MEntry), p.2.1 ≤ i → k.entries[i]? = some e → e.owner ≠ some p.1
  ownersClosed :
    ∀ e ∈ k.entries, ∀ o, e.owner = some o →
      (k.artifactOf o).isSome ∨ k.view.map (·.module) = some o
  viewOK : ViewOK k k.entries.length k.view k.masked
  viewNeedsMark : k.view.isSome → ∃ mk ∈ k.marks, mk.view = none
  marksView : ∀ (i : Nat) (mk : Mark), k.marks[i]? = some mk → mk.view.isSome →
    mk.view = k.view ∧ ∀ m' ∈ k.marks.take i, m'.kind = .session ∧ m'.view = mk.view
  rootOwned : k.isRoot = true → NoUnowned k
  viewOwned : k.view.isSome → NoUnowned k
  ownedPrefix : ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e → e.owner.isSome →
    ∀ j < i, ∀ (e' : MEntry), k.entries[j]? = some e' → e'.owner.isSome
  modMarksNeedView : k.view = none → ∀ m ∈ k.marks, m.kind = .session
  sessionNoneNoMod : ∀ (i : Nat) (mk : Mark), k.marks[i]? = some mk →
    mk.kind = .session → mk.view = none → ∀ m' ∈ k.marks.drop (i + 1), m'.kind = .session
  marksViewOK :
    ∀ mk ∈ k.marks,
      ViewOK k mk.len mk.view mk.masked ∧
      (∀ e ∈ k.entries.take mk.len, ∀ o, e.owner = some o →
        (∃ p ∈ k.artifacts, p.1 = o ∧ p.2.1 ≤ mk.len) ∨ mk.view.map (·.module) = some o)
  fixedUnrelocated : FixedNamesUnrelocated k
  quotUnique : QuotUnique k
  spelledVisible :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows (k.toK.entries.take i)).map (·.name) ∧ VisibleAt k e.owner n)
  depsVisible :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      ∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows (k.toK.entries.take i)).map (·.name) ∨ n ∈ e.rows.map (·.name)) ∧
        VisibleAt k e.owner n

/-! ### Proof helpers -/

theorem KM.toK_entries (k : KM) : k.toK.entries = k.entries.map (·.toEntry) := rfl

theorem KM.toK_marks (k : KM) : k.toK.marks = k.marks.map (·.len) := rfl

/-- Two entries of a list whose row names are pairwise distinct and which share a row name are
equal. -/
theorem entry_eq_of_names_nodup {L : List MEntry}
    (hnd : ((L.flatMap (·.rows)).map (·.name)).Nodup)
    {e₁ e₂ : MEntry} (h₁ : e₁ ∈ L) (h₂ : e₂ ∈ L) {r₁ r₂ : Row} (hr₁ : r₁ ∈ e₁.rows)
    (hr₂ : r₂ ∈ e₂.rows) (hn : r₁.name = r₂.name) : e₁ = e₂ := by
  induction L with
  | nil => cases h₁
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append] at hnd
    have ⟨_, hndL, hdisj⟩ := List.nodup_append.mp hnd
    have hmemA : ∀ r ∈ a.rows, r.name ∈ a.rows.map (·.name) := fun r hr => List.mem_map_of_mem hr
    have hmemL : ∀ e ∈ L, ∀ r ∈ e.rows, r.name ∈ (L.flatMap (·.rows)).map (·.name) :=
      fun e he r hr => List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, hr⟩)
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd hn (hdisj _ (hmemA r₁ hr₁) _ (hmemL e₂ h₂' r₂ hr₂))
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd hn.symm (hdisj _ (hmemA r₂ hr₂) _ (hmemL e₁ h₁' r₁ hr₁))
      · exact ih hndL h₁' h₂'

theorem allRows_toK (k : KM) : allRows k.toK.entries = k.entries.flatMap (·.rows) := by
  simp [allRows, KM.toK, List.flatMap_map]

theorem mem_toK_take {k : KM} {i : Nat} {e : Entry} (he : e ∈ k.toK.entries.take i) :
    ∃ me ∈ k.entries, ∃ j, k.entries[j]? = some me ∧ j < i ∧ me.toEntry = e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hji : j < i := by
    by_contra hge
    rw [List.getElem?_take_eq_none (by omega)] at hj
    cases hj
  rw [List.getElem?_take_of_lt hji] at hj
  simp only [KM.toK, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨me, hme, rfl⟩ := hj
  exact ⟨me, List.mem_of_getElem? hme, j, hme, hji, rfl⟩

theorem VisibleAt_some_iff {k : KM} {o : ModIdx} {n : Name} :
    VisibleAt k (some o) n ↔ ∀ ow, k.ownerOf n = some ow → ow ∈ closureOfAt k o := by
  unfold VisibleAt
  cases k.ownerOf n <;> simp

theorem closureOfAt_of_view_some {k : KM} {v : View} (hv : k.view = some v) (o : ModIdx) :
    closureOfAt k o = if v.module = o then v.closure else closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem closureOfAt_of_view_none {k : KM} (hv : k.view = none) (o : ModIdx) :
    closureOfAt k o = closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem ArtifactsClosed.direct_mem {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {p : ModIdx × Nat × Installed} (hp : p ∈ arts) {d : ModIdx}
    (hd : d ∈ p.2.2.direct) : ∃ q ∈ arts, q.1 = d := by
  induction hcl with
  | nil => cases hp
  | @cons idx ts art rest hdir _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨q, hq, hqd⟩ := hdir d hd
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩
    · obtain ⟨q, hq, hqd⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩

theorem mem_closureReach_single {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {o m : ModIdx} (hm : m ∈ closureReach arts ([o])) :
    m = o ∨ ∃ p ∈ arts, p.1 = m :=
  closureReach_ind (P := fun m => m = o ∨ ∃ p ∈ arts, p.1 = m)
    (fun x hx => Or.inl (by simpa using hx))
    (fun _ _ _ _ hart _ hd => Or.inr (hcl.direct_mem hart hd)) m hm

theorem eq_of_mem_of_key_nodup {arts : List (ModIdx × Nat × Installed)}
    (hnd : (arts.map Prod.fst).Nodup) {p q : ModIdx × Nat × Installed} (hp : p ∈ arts)
    (hq : q ∈ arts) (hpq : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map hnd hp hq hpq

/-- Row names a `RowsOf` layout installs are distinct and absent from the rows before it. -/
theorem rowsOf_names {before : List Entry} {d : Decl} {rs : List Row} (h : RowsOf before d rs) :
    (rs.map (·.name)).Nodup ∧ ∀ r ∈ rs, r.name ∉ (allRows before).map (·.name) := by
  cases d with
  | «axiom» sig u => cases u <;> (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | definition sig v hs sf => cases sf <;> (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | «theorem» sig v => (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | «opaque» sig v u => cases u <;> (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | quotient sig qk => (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | «inductive» np types => (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))
  | mutualDefs defs sf => (first
      | (obtain ⟨_, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hfr, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
         exact ⟨List.nodup_singleton _, fun r hr => by
           simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩)
      | (obtain ⟨_, _, hndn, hall, rfl⟩ := h
         refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
         obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
         exact (hall m hm).2.1.2.1)
      | (have hb := BlockRows.fresh h
         refine ⟨hb.1, fun r hr hm => ?_⟩
         obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
         obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
         cases hs : (!x.unsafeFlag && !x.partialFlag)
         · apply hflag
           rw [← hxn]
           refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
           revert hs
           cases x.unsafeFlag <;> cases x.partialFlag <;> simp
         · apply hlog
           rw [← hxn]
           exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)))

/-- A quotient-kind row comes from a quotient declaration's single safe row. -/
theorem rowsOf_quot {before : List Entry} {d : Decl} {rs : List Row} (h : RowsOf before d rs)
    {r : Row} {qk : QuotKind} {fam eqName : Name} (hr : r ∈ rs)
    (hk : r.kind = .quotient qk fam eqName) :
    rs = [r] ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      (qk ≠ .type → (∃ rQ ∈ logical before, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
        ¬ ∃ r' ∈ logical before, ∃ eq', r'.kind = .quotient qk fam eq') := by
  cases d with
  | «axiom» sig u => cases u <;> (first
      | (obtain ⟨_, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk)
      | (obtain ⟨_, _, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk))
  | definition sig v hs sf => cases sf <;> (first
      | (obtain ⟨_, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk)
      | (obtain ⟨_, _, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk))
  | «theorem» sig v => (first
      | (obtain ⟨_, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk)
      | (obtain ⟨_, _, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk))
  | «opaque» sig v u => cases u <;> (first
      | (obtain ⟨_, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk)
      | (obtain ⟨_, _, _, _, rfl⟩ := h
         simp only [List.mem_singleton] at hr; subst hr; cases hk))
  | quotient sig qk' =>
    obtain ⟨fam', mk', eq', _, _, _, _, _, _, _, hnt, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Kind.quotient.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨rfl, rfl, rfl, hnt⟩
  | «inductive» np types => exact absurd hk (BlockRows.not_quotient h r hr qk fam eqName)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    cases hk

/-! ### Invariant helpers and preservation theorems -/

/-- `KM.Inv` holds on `KM.init root`.
Proof idea: every list is empty, so all universal clauses hold vacuously and `base := inv_init`. -/
theorem KM.inv_init (root : Bool) : KM.Inv (KM.init root) := by
  constructor
  all_goals first
    | exact MarksPaired.nil
    | exact ArtifactsClosed.nil
    | (rw [KM.toK_init]; exact Model.inv_init)
    | simp [KM.init, ViewOK, FixedNamesUnrelocated, QuotUnique, NoUnowned]

/-- All installed row names in `k` are distinct (follows from `base.rows` + `FreshName`).
Proof idea: induct on `k.entries` backwards, using `RowsOf` freshness at each step. -/
theorem KM.allRows_names_nodup {k : KM} (h : KM.Inv k) :
    ((allRows k.toK.entries).map (·.name)).Nodup := by
  suffices hn : ∀ n, ((allRows (k.toK.entries.take n)).map (·.name)).Nodup by
    have := hn k.toK.entries.length
    rwa [List.take_length] at this
  intro n
  induction n with
  | zero => simp [allRows]
  | succ n ih =>
    by_cases hlt : n < k.toK.entries.length
    · rw [List.take_succ, List.getElem?_eq_getElem hlt]
      have he : k.toK.entries[n]? = some k.toK.entries[n] := List.getElem?_eq_getElem hlt
      obtain ⟨hnd, hfr⟩ := rowsOf_names (h.base.rows n _ he)
      simp only [Option.toList_some, allRows, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append]
      refine List.nodup_append.mpr ⟨ih, hnd, fun a ha b hb hab => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact hfr r hr (hab ▸ ha)
    · rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at ih
      exact ih

/-- In a valid state, `ownerOf` of an installed row name is its entry's owner. -/
theorem KM.ownerOf_of_mem {k : KM} (h : KM.Inv k) {e : MEntry} (he : e ∈ k.entries)
    {r : Row} (hr : r ∈ e.rows) : k.ownerOf r.name = e.owner := by
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup h
  unfold KM.ownerOf
  cases hf : k.entries.find? (fun e => e.rows.any (·.name == r.name)) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact absurd rfl (this r hr)
  | some e' =>
    have hmem := List.mem_of_find?_eq_some hf
    obtain ⟨r', hr', hn⟩ := List.any_eq_true.mp
      (List.find?_some (p := fun e : MEntry => e.rows.any fun x => x.name == r.name) hf)
    have := entry_eq_of_names_nodup hnd hmem he hr' hr (by simpa using hn)
    subst this
    rfl

/-- `effectiveRows_safe_eq` holds in every reachable `KM.Inv` state.
Proof idea: apply `effectiveRows_safe_eq` using `h.viewOK` and `KM.allRows_names_nodup`. -/
theorem KM.inv_effectiveRows_safe_eq {k : KM} (h : KM.Inv k) :
    k.effectiveRows.filter Row.safe = logical k.toK.entries := by
  apply effectiveRows_safe_eq
  intro r hr m hm hmn
  have hvok := h.viewOK
  cases hv : k.view with
  | none =>
    rw [hv] at hvok
    simp only [ViewOK] at hvok
    rw [hvok] at hm
    cases hm
  | some v =>
    rw [hv] at hvok
    obtain ⟨_, _, _, _, hmask⟩ := hvok
    obtain ⟨r', hfind, _, hpart, _⟩ := hmask m hm
    rw [List.take_of_length_le (by simp)] at hfind
    have hr'mem : r' ∈ allRows k.toK.entries := List.mem_of_find?_eq_some hfind
    have hr'n : r'.name = m.actualName := by simpa using List.find?_some hfind
    have := List.inj_on_of_nodup_map (KM.allRows_names_nodup h) hr hr'mem (hmn.symm.trans hr'n.symm)
    subst this
    exact hpart

/-- Suffixes of an `ArtifactsClosed` list remain `ArtifactsClosed`.
Proof idea: if timestamps are non-increasing (`Pairwise (· ≥ ·)`), `filter (·.2.1 ≤ m)` drops a
prefix and returns a suffix; induct on `ArtifactsClosed`. -/
theorem ArtifactsClosed.filter_le {arts : List (ModIdx × Nat × Installed)} {m : Nat}
    (hmono : (arts.map fun p => p.2.1).Pairwise (· ≥ ·))
    (hcl : ArtifactsClosed arts) :
    ArtifactsClosed (arts.filter fun p => p.2.1 ≤ m) := by
  induction hcl with
  | nil => exact .nil
  | @cons idx ts art rest hdir hrest ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hmono
    by_cases hts : ts ≤ m
    · have hall : rest.filter (fun p => p.2.1 ≤ m) = rest := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        have := hmono.1 p.2.1 ⟨p, hp, rfl⟩
        simp only [decide_eq_true_eq]
        omega
      rw [List.filter_cons_of_pos (by simpa using hts), hall]
      exact .cons hdir hrest
    · rw [List.filter_cons_of_neg (by simpa using hts)]
      exact ih hmono.2

/-- `KM.Inv` is preserved by flushing checked flags.
Proof idea: `inv_flushed` from 1a gives `base`; all other fields are unchanged or commute with
`flushed` via `KM.ownerOf_flushed`, `KM.artifactOf_flushed`, `KM.VisibleAt_flushed`. -/
theorem KM.inv_flushed {k : KM} (h : KM.Inv k) (hf : k.toK.FlushOK) :
    KM.Inv k.flushed := by
  sorry

/-- `KM.Inv` is preserved by `declareNow` / `declareDeferred`.
Proof idea: lift 1a's `inv_step` for `base`; new entry has `owner := k.view.map (·.module)` so
`ownersClosed`, `artifactRows`, `viewOK`, `fixedUnrelocated`, `quotUnique`, `spelledVisible`,
`depsVisible` follow from `DeclareViewOK` and freshness of the new row names (existing entries'
mentions/spelled are already in `allRows k.toK.entries`, so their `ownerOf` is unchanged). -/
theorem KM.inv_declare {k : KM} {d : Decl} {sp : List Name} {rs : List Row} {ck : Bool}
    (h : KM.Inv k) (hrows : RowsOf k.toK.entries d rs)
    (hchk : ck = true → Checks sp k.toK.entries d rs)
    (hview : DeclareViewOK k d sp rs) :
    KM.Inv { k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] } := by
  sorry

/-- `KM.Inv` is preserved by truncating to an open mark `mk` (shared by `rollback`,
`rollbackModule`, and `commitModuleRefused`).
Proof idea: `base` from 1a rollback; `ArtifactsClosed.filter_le` for `artifactsClosed`;
`h.marksViewOK mk` restores `viewOK` and `ownersClosed`; earlier entries' `ownerOf` and
`closureOfAt` are unchanged by truncating newer entries/artifacts. -/
theorem KM.inv_truncate {k : KM} {mk : Mark} {ms : List Mark}
    (h : KM.Inv k) (hsuf : ∃ pre, k.marks = pre ++ mk :: ms)
    (hpaired : MarksPaired ms)
    (hvm : mk.view.isSome → ∃ m' ∈ ms, m'.view = none)
    (hnone : mk.view = none → ∀ m ∈ ms, m.kind = .session)
    (hsess : ∀ (i : Nat) (m : Mark), ms[i]? = some m →
      m.kind = .session → m.view = none → ∀ m' ∈ ms.drop (i + 1), m'.kind = .session) :
    KM.Inv { k with
      entries := k.entries.take mk.len
      marks := ms
      artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mk.len)
      view := mk.view
      masked := mk.masked
      failed := false } := by
  sorry

/-- `KM.Inv` is preserved by `beginModule`.
Proof idea: `inv_flushed` first; `MarksPaired.modPair` (all existing marks are `.session` since
`k.view = none` — wait: if an earlier mark were `modInner`, `h.viewOK` and `h.marksPaired` give
a contradiction via `k.view = none` once `h.marksViewOK` holds, or directly since `k.view = none`);
`closureOf k M` is closed by `closureReach_closed`; `maskOf` produces valid `MaskedDef` entries
by `ValidMask`. -/
theorem KM.inv_beginModule {k : KM} {M : ModuleArg}
    (h : KM.Inv k) (hroot : k.isRoot = false) (hview : k.view = none) (hno : NoUnowned k)
    (himp : ImportsInstalled k M)
    (hmask : ValidMask k.flushed (closureOf' k (M.imports.map Prod.fst)) M.partialAxioms)
    (hf : k.toK.FlushOK) :
    KM.Inv { k.flushed with
      marks := ⟨k.entries.length, .modInner, k.view, k.masked⟩ ::
               ⟨k.entries.length, .modOuter, k.view, k.masked⟩ :: k.marks
      view := some ⟨M.index, closureOf k M, false⟩
      masked := maskOf k.flushed M.partialAxioms } := by
  sorry

/-- `KM.Inv` is preserved by `commitModule`.
Proof idea: `inv_flushed` first; `h.marksPaired` gives `mOut.view = none`, `mOut.masked = []`, and
`MarksPaired ms`; `SectionOf` gives `RefsInstalled` so `ArtifactsClosed.cons` and `artifactsNodup`
hold; `hclos` ensures `closureOfAt k' M.index` has the same membership as `v.closure`, preserving
`spelledVisible` and `depsVisible`. -/
theorem KM.inv_commitModule {k : KM} {M : ModuleArg} {prov : Provenance} {v : View}
    {mIn mOut : Mark} {ms : List Mark} {σ : ASection} {hhash : Digest}
    (h : KM.Inv k) (hv : k.view = some v) (hvm : v.module = M.index)
    (hclos : ∀ o, o ∈ v.closure ↔ o ∈ closureOf k M) (hf : k.toK.FlushOK)
    (hm : k.marks = mIn :: mOut :: ms) (hIn : mIn.kind = .modInner) (hOut : mOut.kind = .modOuter)
    (hsec : SectionOf k.flushed M σ) :
    KM.Inv { k.flushed with
      marks := ms
      view := mOut.view
      masked := mOut.masked
      artifacts := (M.index, k.entries.length,
        ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst,
          rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } := by
  sorry

/-- `KM.Inv` is preserved by `importModule`.
Proof idea: `inv_flushed` first; induct along `new` for `base.rows`/`base.checks`; `RefsInstalled`
gives `ArtifactsClosed.cons` and `artifactsNodup`; `Realized` gives freshness, `rowNamesOf new`
for `artifactRows`, and `QuotUnique`; `closureReach_cons_of_not_mem` keeps existing entries'
`closureOfAt` unchanged. -/
theorem KM.inv_importModule {k : KM} {M : ModuleArg} {hhash : Digest} {σ : ASection}
    {ν : Nat → Name} {new : List MEntry}
    (h : KM.Inv k) (hview : k.view = none) (hno : NoUnowned k) (hf : k.toK.FlushOK)
    (hrefs : RefsInstalled k.flushed M σ) (hreal : Realized k.flushed M σ ν new)
    (hnoncopy : ∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name)
    (hnew : ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
      let kExt := { k.flushed with entries := k.flushed.entries ++ new }
      RowsOf pre e.decl e.rows ∧
      Checks e.spelled pre e.decl e.rows ∧
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∨ n ∈ e.rows.map (·.name)) ∧
      (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName)) :
    KM.Inv { k.flushed with
      entries := k.flushed.entries ++ new
      artifacts := (M.index, k.flushed.entries.length + new.length,
        ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
        k.artifacts } := by
  sorry

/-- Every `KM.Step` preserves `KM.Inv`.
Proof idea: case split on `hs`, delegating each non-trivial arm to the corresponding helper above. -/
theorem KM.inv_step {blake3 : List UInt8 → Digest} {k : KM} {c : MCall} {o : MOutcome} {k' : KM}
    (h : KM.Inv k) (hs : KM.Step blake3 k c o k') : KM.Inv k' := by
  sorry

/-- Loading a bootstrap snapshot from a quiescent valid writer state preserves `KM.Inv`.
Proof idea: `k_W` has `marks = []`, `view = none`, `masked = []`, so changing `isRoot` preserves
every clause of `KM.Inv`. -/
theorem KM.inv_loadBootstrap {k_W : KM} (h : KM.Inv k_W) (hq : k_W.Quiescent)
    (hno : NoUnowned k_W) (isRoot : Bool) :
    KM.Inv (k_W.loadBootstrap isRoot) := by
  obtain ⟨_, _, hm, hv, _⟩ := hq
  have hmask : k_W.masked = [] := by
    have := h.viewOK
    rw [hv] at this
    exact this
  obtain ⟨entries, marks, failed, natives, artifacts, view, root, masked⟩ := k_W
  simp only at hm hv hmask
  subst hm hv hmask
  exact { h with
    rootNoModMarks := fun _ m hm => by cases hm
    rootOwned := fun _ => hno
    viewOK := rfl
    marksViewOK := fun _ hm => by cases hm
    viewNeedsMark := fun hv => by cases hv
    marksView := fun i mk hmk => by simp [KM.loadBootstrap] at hmk }

/-- Thawing a frozen quiescent state preserves `KM.Inv`.
Proof idea: `fr.isRoot = false` already holds by `hq`, so `fr.thaw = fr`. -/
theorem KM.inv_thaw {fr : FrozenK} (h : KM.Inv fr) (hq : fr.Quiescent) :
    KM.Inv fr.thaw := by
  obtain ⟨_, hroot, _⟩ := hq
  have : fr.thaw = fr := by
    cases fr
    simp only at hroot
    simp [KM.thaw, hroot]
  rw [this]
  exact h

/-- Soundness of any reachable `KM` state: its underlying `K` satisfies 1a's `Sound`.
Proof idea: `sound_of_inv h.base`. -/
theorem KM.sound_of_inv {k : KM} (h : KM.Inv k) : Sound k.toK := by
  exact Model.sound_of_inv h.base

end Model
