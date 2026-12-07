# Stateful layer: milestone 1a, the model

This file is the paper plan of milestone 1a of the [stateful layer plan](stateful-layer-plan.md): the Lean text of the model `K`, of what a declaration installs (`RowsOf`), of what the kernel establishes before it accepts (`Checks`), of the model's steps (`Step`) and of its soundness (`Sound`). The model's checks are typing judgments; it has no evaluator. It does not depend on which end statement is chosen: it ends at a theorem about `K` alone.

The text has not been compiled. Lean references are to the proof trunk `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `E/` is `kernel/verification/refinement/src/LeapRefinement/EndStatement/`, `T/` is `kernel/verification/refinement/theory/SessionTheory/`. Rust references are to `kernel/src` at `f7b82d7bdb` and are evidence for what the model must say; the kernel is being reworked, and sections 5 and 6 are to be read again against it. No theorem here takes a hypothesis about the kernel's runs.

Sections 1 to 5, 6.1 and 7 are by the first reviewer; sections 6.2 to 6.6 are by the second.

## 1. Syntax

Names are structural names. Terms are trees; a tree has no handle and no sharing. A universe parameter is a name.

```lean
namespace Model
abbrev Name := Lean.Name

inductive ULevel
  | zero | succ (l : ULevel) | max (a b : ULevel) | imax (a b : ULevel) | param (n : Name)

/-- The kernel's `expr_ast::Node` (`expr_ast.rs`) as a tree. `free` occurs only in a query. -/
inductive Term
  | bound (i : Nat) | free (i : Nat)
  | sort (l : ULevel) | const (n : Name) (us : List ULevel)
  | app (f a : Term) | lam (dom body : Term) | pi (dom body : Term) | letE (ty val body : Term)
  | proj (owner : Name) (idx : Nat) (subject : Term)
  | natLit (k : Nat) | strLit (s : String)

inductive Hints | opaque | abbrev | regular (height : Nat)          -- `env.rs:14-18`
structure Rule where ctor : Name; nfields : Nat; rhs : Term         -- `env.rs:8-12`
inductive QuotKind | type | ctor | lift | ind                       -- `declaration.rs:44-49`

/-- What a row of each kind holds: the kernel's `env::Kind` (`env.rs:20-55`). -/
inductive Kind
  | axiom
  | definition (value : Term) (hints : Hints)
  | opaque
  | former (params indices : Nat) (ctors : List Name) (recursive reflexive : Bool) (nested : Nat)
      (all : List Name) (result index : ULevel)
  | ctor (induct : Name) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List Rule) (k : Bool) (induct : Name)
  | quotient (q : QuotKind)

/-- One installed row: the kernel's `env::Decl` (`env.rs:85-93`) without its identity field. -/
structure Row where
  name : Name
  params : List Name
  type : Term
  kind : Kind
  unsafeFlag : Bool
  partialFlag : Bool

/-- A declaration as the caller submits it: `declaration::Declaration` (`declaration.rs:28-133`). -/
structure Signature where name : Name; params : List Name; type : Term
inductive Safety | safe | unsafe | partial
structure CtorDecl where sig : Signature; fields : Nat; unsafeFlag : Bool
structure IndDecl where sig : Signature; indices : Nat; ctors : List CtorDecl; unsafeFlag : Bool
structure MutualDef where sig : Signature; value : Term; hints : Hints
inductive Decl
  | axiom (sig : Signature) (unsafeFlag : Bool)
  | definition (sig : Signature) (value : Term) (hints : Hints) (safety : Safety)
  | theorem (sig : Signature) (value : Term)
  | opaque (sig : Signature) (value : Term) (unsafeFlag : Bool)
  | inductive (params : Nat) (types : List IndDecl)
  | quotient (sig : Signature) (kind : QuotKind)
  | mutualDefs (defs : List MutualDef) (safety : Safety)
```

## 2. State

```lean
/-- One accepted declaration, the rows it installed, and whether its checks are established. -/
structure Entry where
  decl : Decl
  rows : List Row
  checked : Bool

structure K where
  entries : List Entry      -- in the order accepted
  marks : List Nat          -- open checkpoints, innermost first: lengths of `entries`
  failed : Bool             -- set by a refused declare or flush, cleared only by rollback

def K.init : K := ⟨[], [], false⟩

/-- The rows that belong to the logical environment: the safe ones. A flagged row is installed and
seen by duplicate tests and by flagged declarations, and denotes nothing. -/
def logical (es : List Entry) : List Row :=
  (es.flatMap (·.rows)).filter (fun r => !r.unsafeFlag && !r.partialFlag)

def checkedPrefix (es : List Entry) : List Entry := es.takeWhile (·.checked)
```

## 3. Reading a tree in an environment

A reading turns a tree into an expression of a calculus environment. It is `ExprDenotes` of the end statement (`E/Syntax.lean:152-218`) with the captured cells replaced by the tree itself and the table keyed by names. The role coordinates and the block decoration are the existing ones (`RoleCoord`, `IndBlockDecor`, `T/Heads.lean:25-52`), which speak of the environment only.

```lean
/-- Which head and role each row name has, and each inductive head's public decoration. -/
structure Roles {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  coord : Name → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ n₁ n₂ rc, coord n₁ = some rc → coord n₂ = some rc → n₁ = n₂
  seedPriv : ∀ n rc, coord n = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position

/-- `denoteCoord` (`E/Syntax.lean:75-101`) with the decoration read from `ρ`. -/
noncomputable def Roles.denote (ρ : Roles E pre) {ℓ} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0)

/-- The head term of the row named `n` at levels `us`. -/
noncomputable def Roles.head (ρ : Roles E pre) {ℓ} (n : Name) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.coord n >>= fun rc => ρ.denote rc us

/-- `litN`, `litS` (`E/Syntax.lean:112-140`) with `B.support k >>= B.coord` replaced by `ρ.coord k`:
a literal is read through the rows named `Nat.zero`, `Nat.succ`, `List.nil`, `List.cons`, `Char`,
`Char.ofNat`, `String.ofList`. -/
noncomputable def Roles.litN (ρ : Roles E pre) {ℓ} : Nat → Option (Expr ζ ℓ 0)
noncomputable def Roles.litS (ρ : Roles E pre) {ℓ} : String → Option (Expr ζ ℓ 0)

/-- A level tree over the ordered parameters `ps` is the level `u`. -/
inductive ULevel.Denotes (ps : List Name) : ULevel → Level ps.length → Prop
  | zero : Denotes ps .zero .zero
  | succ : Denotes ps l u → Denotes ps (.succ l) (.succ u)
  | max : Denotes ps a u → Denotes ps b v → Denotes ps (.max a b) (.max u v)
  | imax : Denotes ps a u → Denotes ps b v → Denotes ps (.imax a b) (.imax u v)
  | param (i : Fin ps.length) : Denotes ps (.param ps[i]) (.param i)

/-- The tree `t` reads as `e`, under universe parameters `ps`, the local telescope `Ξ`, and the
query's free-variable map `φ` (empty for a declaration), at the rule set `R`. -/
inductive Reads (E : Env ζ) (R : HeadRuleSet ζ) (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (Nat → Option (Var n)) → Term → Expr ζ ps.length n → Prop
  | bound (h : i < n) : Reads E R ρ ps hnd Ξ φ (.bound i) (.var ⟨n - 1 - i, by omega⟩)
  | free : φ i = some v → Reads E R ρ ps hnd Ξ φ (.free i) (.var v)
  | sort : ULevel.Denotes ps l u → Reads E R ρ ps hnd Ξ φ (.sort l) (.sort u)
  | const : List.Forall₂ (ULevel.Denotes ps) us ls → ρ.head c ls = some t →
      Reads E R ρ ps hnd Ξ φ (.const c us) t.wkClosed
  | app : Reads E R ρ ps hnd Ξ φ f f' → Reads E R ρ ps hnd Ξ φ a a' →
      Reads E R ρ ps hnd Ξ φ (.app f a) (.app f' a')
  | lam : Reads E R ρ ps hnd Ξ φ d d' → Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.lam d b) (.lam d' b')
  | pi : Reads E R ρ ps hnd Ξ φ d d' → Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.pi d b) (.forallE d' b')
  | letE : Reads E R ρ ps hnd Ξ φ ty ty' → Reads E R ρ ps hnd Ξ φ v v' →
      Reads E R ρ ps hnd (Ξ.snocLet ty' v') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.letE ty v b) (.letE ty' v' b')
  | natLit : ρ.litN k = some t → Reads E R ρ ps hnd Ξ φ (.natLit k) t.wkClosed
  | strLit : ρ.litS s = some t → Reads E R ρ ps hnd Ξ φ (.strLit s) t.wkClosed
  | proj : -- the `proj` constructor of `ExprDenotes` (`E/Syntax.lean:201-218`) verbatim, with
           -- `B.resolve owner = some occ → B.coord occ = some (.ind η sSort)` replaced by
           -- `ρ.coord owner = some (.ind η sSort)` and `B.indDecor` by `ρ.indDecor`
      Reads E R ρ ps hnd Ξ φ (.proj owner idx s)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- `TypedRead` (`E/Syntax.lean:223-232`) on `Reads`: `t` reads as `r`, `r` has type `T`, and every
other reading of `t` is convertible to `r` at `T`. -/
def TypedReads (E : Env ζ) (R : HeadRuleSet ζ) (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup)
    {n m} (Ξ : LocalTele ζ ps.length n m) (φ : Nat → Option (Var n))
    (t : Term) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop
```

**Why names and not spellings.** The kernel reads a literal and the engine-known names through spellings resolved in a context. In the model a spelling is the structural name it displays, a name has at most one row (section 6.3, duplicates), and the context of a check is the rows before it. That a kernel context resolves each of its 25 spellings to the row of that structural name among the rows before the declaration is a clause of the simulation relation, not of the model.

## 4. What it means for rows to denote an environment

```lean
/-- A well-formed environment that the rows denote, with model support at every entry. -/
structure Pred where
  ζ : Sigs
  E : Env ζ
  pre : Env.Prefix punitEnv E
  wf : EnvWF E
  rows : List Row
  ρ : Roles E pre.hom
  denotes : RowsDenote E ρ rows
  supported : Env.Prefix.ForallEnv (fun E e => e.SetSupported E) pre    -- `M/SetSemantics/Consistency/Extension.lean:67-76`
```

`RowsDenote E ρ rows` is the conjunction of the following clauses. Each is an existing clause of the session theory's cut semantics with a row's cells replaced by its trees; the Lean text is the cited definition with `ExprDenotes index L.E K tbl nodes levels` replaced by `Reads E K ρ` and `tbl.resolve n = some occ ∧ L.B.coord occ = some rc` by `ρ.coord n = some rc`.

| Clause | Statement | Source |
|---|---|---|
| `nodup` | `(rows.map (·.name)).Nodup` | new; the kernel's duplicate test |
| `safe` | every row has both flags false | new; `logical` filters |
| `dom` | `ρ.coord n` is defined exactly for the names of `rows` | `CatOK.dom`, `T/Interface.lean` |
| `bound` | every public role of every head other than the seed is the role of a row, and every such inductive head has a decoration | `RolesBound`, `T/Interface.lean` |
| `reads` | for each row `r`, `RowReadsT E ρ r`: its type has a typed reading at `.all`, its head term is typed at that reading, and by kind: a definition's value reads and is typed and convertible to the head term; a former, a constructor and a recursor are bound to the roles of one inductive head with the counts, the field exchanges, the level reading and, for each rule, the typed right-hand side and the computation equation; a quotient member is bound to its role | `RowReadsWith`, `T/Rows.lean:240-406` |
| `ctorKind`, `quotName`, `quotOne`, `quotEq`, `reserved`, `propProj` | as stated | `CutSem`, `T/Interface.lean:39-62` |
| `axioms` | every axiom head of `E` above the seed is the role of a row of kind `axiom` | the ledger, T14 |

`reserved` gives, for rows named `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, the typed heads that milestone 1b's `reserved_nat_typed` and the quotient step use.

## 5. Steps, the invariant, and soundness

```lean
/-- What the kernel establishes before it accepts `d` with rows `rs` after the entries `before`:
the evidence of its checks, in every well-formed environment the safe rows before it denote. -/
def Checks (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ P : Pred, P.rows = logical before → Nonempty (CheckEv P d rs)

inductive Call
  | declare (d : Decl) | flush | query (q : Query) | checkpoint | commit | rollback
  | other                    -- creation of names, levels and nodes; inspections; naming; memory calls

def K.flushed (k : K) : K := { k with entries := k.entries.map (fun e => { e with checked := true }) }

/-- The unchecked entries pass their checks, each at its own position. -/
def K.FlushOK (k : K) : Prop :=
  ∀ i e, k.entries[i]? = some e → e.checked = false → Checks (k.entries.take i) e.decl e.rows

/-- `Step k c ok k'`: the call `c` in state `k` may return `Ok` (`ok = true`) or `Err`, leaving `k'`. -/
inductive Step : K → Call → Bool → K → Prop
  | other : Step k .other ok k
  -- declare
  | declareIdentical : k.failed = false → Identical k.entries d → Step k (.declare d) true k
  | declareNow : k.failed = false → Immediate d → RowsOf k.entries d rs → Checks k.entries d rs →
      Step k (.declare d) true { k with entries := k.entries ++ [⟨d, rs, true⟩] }
  | declareDeferred : k.failed = false → ¬ Immediate d → RowsOf k.entries d rs →
      Step k (.declare d) true { k with entries := k.entries ++ [⟨d, rs, false⟩] }
  | declareRefused : Step k (.declare d) false { k with failed := true }
  -- flush
  | flush : k.failed = false → k.FlushOK → Step k .flush true k.flushed
  | flushRefused : Step k .flush false { k with failed := true }
  -- the three calls that flush first and do not poison when they refuse afterwards
  | query : k.failed = false → k.FlushOK → Answers k.flushed.entries q a → Step k (.query q) true k.flushed
  | checkpoint : k.failed = false → k.FlushOK →
      Step k .checkpoint true { k.flushed with marks := k.entries.length :: k.marks }
  | commit : k.failed = false → k.FlushOK → k.marks = m :: ms →
      Step k .commit true { k.flushed with marks := ms }
  | refusedBefore (c) : c = .query q ∨ c = .checkpoint ∨ c = .commit → Step k c false k
  | refusedInFlush (c) : c = .query q ∨ c = .checkpoint ∨ c = .commit →
      Step k c false { k with failed := true }
  | refusedAfter (c) : c = .query q ∨ c = .checkpoint → k.failed = false → k.FlushOK →
      Step k c false k.flushed
  -- rollback
  | rollback : k.marks = m :: ms → Step k .rollback true ⟨k.entries.take m, ms, false⟩
  | rollbackRefused : Step k .rollback false k
```

`Immediate d` holds of an inductive block, a quotient member, a mutual definition block and a flagged declaration; a safe constant is deferred. `RowsOf`, `CheckEv`, `Identical` and `Answers` are section 6. A refused step claims nothing about why the kernel refused; it says only what the state is afterwards, which is what the simulation has to match (`parse/transaction.rs:478-491` for the two poisoning calls; the plan's 3.4 for the others).

```lean
/-- The invariant of reachable states. -/
structure Inv (k : K) : Prop where
  rows : ∀ i e, k.entries[i]? = some e → RowsOf (k.entries.take i) e.decl e.rows
  checks : ∀ i e, k.entries[i]? = some e → e.checked = true → Checks (k.entries.take i) e.decl e.rows
  marks : k.marks.Pairwise (· ≥ ·) ∧ ∀ m ∈ k.marks, m ≤ k.entries.length

/-- The checked prefix denotes a well-formed, supported environment. -/
def Sound (k : K) : Prop := ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

theorem inv_init : Inv K.init
theorem inv_step : Inv k → Step k c ok k' → Inv k'
theorem sound_of_inv : Inv k → Sound k
```

**`inv_step`.** By cases on the step. A declare appends one entry whose `RowsOf` and, when checked, `Checks` are the step's premises at `k.entries = (k.entries ++ [e]).take k.entries.length`; earlier positions are unchanged because `take i` of the longer list is `take i` of the shorter for `i ≤ length`. A flush changes no declaration and no rows, so `rows` is kept and `checks` at an entry that was unchecked is `FlushOK`. A rollback truncates: for `i < m` the entry and `take i` are those of `k`. The other steps leave `entries` alone or are a flush followed by a change of `marks`.

**`sound_of_inv`.** Let `es := checkedPrefix k.entries`; it is `k.entries.take j` for some `j`, and every entry of it is checked. By induction on `i ≤ j` there is `P_i : Pred` with `P_i.rows = logical (k.entries.take i)`.
- `i = 0`: `Pred.seed`, the environment `punitEnv` with no row: `EnvWF punitEnv`, the empty `Roles`, `RowsDenote` at `[]` (every clause is empty; `bound` holds because the only head is the seed), `ForallEnv` at the reflexive prefix.
- `i + 1`: the entry `e` at `i` is checked, so `Inv.checks` gives `Checks (take i) e.decl e.rows`, and at `P_i` it gives `CheckEv P_i e.decl e.rows`. With `Inv.rows` the extension lemma of the entry's kind gives `P_{i+1}` with rows `P_i.rows ++ logical [e]`:

| Kind of `e.decl` | Extension lemma | Where |
|---|---|---|
| flagged declaration, flagged mutual block | `logical [e] = []`; `P_{i+1} := P_i` | here: `RowsOf` gives flagged rows (6.3) |
| axiom, definition, theorem, opaque | `extend_const` | 6.2 |
| quotient member | `extend_quot` | 6.4 |
| inductive block | `block_wf` and `block_supported` | 6.1, [stateful-layer-m1c.md](stateful-layer-m1c.md) |

Each lemma must return all of `Pred`: `wf` by `EnvWF.snoc`, `denotes` at the longer list, and `supported` by `ForallEnv.step` with the new entry's `SetSupported`, which is `True` for every kind but a block (`Extension.lean:67-69`).

**The native operations are not in `Sound`.** The model has no evaluator, so it never computes a native result. Where a kernel check used one, the simulation produces the judgment of `CheckEv` from the engine's soundness, and that proof calls milestone 1b's `native_row_sound` at the `Pred` of the check. This departs from the plan's 3.2, which listed the native equations as a clause of `Sound`; with judgments the clause has no reader in the model.

## 6. What each kind of declaration installs and establishes

For each kind: `RowsOf before d rs` (syntax only), `CheckEv P d rs` (judgments at one predecessor), and the extension lemma.

### 6.1 Inductive block

`RowsOf before (.inductive np types) rs` is `∃ reg, BlockLayout (logical before) (flaggedNames before) b reg rs` of [stateful-layer-m1c.md](stateful-layer-m1c.md), section 1, for the block `b` of the declaration: the registry of nested occurrences, the replacement, the field walks, the generated recursor rows compared up to levels, the uniform occurrences, the group order, the zero check, and the names, order and flags of the rows. `CheckEv P d rs` is `Σ reg, BlockLayout … reg rs × BlockEv P b reg`: the typed evidence of the signed inductive theory plan. The extension lemma is `block_wf` with `block_supported`. A block of unsafe types installs flagged rows and has `CheckEv := PUnit`; the kernel validates its structure only.

One change to m1c follows from section 4: `Pred` there is this file's `Pred` (it has `pre` and `supported`), and `block_wf` returns the whole extended `Pred`, with `supported` from `block_supported`.

### 6.2 Axiom, definition, theorem, opaque constant

(second reviewer)

### 6.3 Flagged declarations, duplicates and identical redeclaration

(second reviewer)

### 6.4 Quotient members

(second reviewer)

### 6.5 Reserved names

(second reviewer)

### 6.6 Queries

(second reviewer)

## 7. Consistency

`sound_of_inv` gives a well-formed environment with support at every entry, and `RowsDenote.axioms` says its axioms are exactly the safe axiom rows. Two statements follow, neither with a hypothesis about the kernel.

```lean
/-- Whatever the kernel accepted is derivable in the calculus from the declared safe axioms. -/
theorem K_sound (h : Inv k) : ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

/-- If every safe axiom row of the checked prefix is one of the three standard axioms at its
canonical statement, the environment is consistent. -/
theorem K_consistent (h : Inv k) (P : Pred) (hP : P.rows = logical (checkedPrefix k.entries))
    (hax : StandardAxioms P) : P.E.Con
```

`StandardAxioms P` is a property of the rows, stated in the model: each row of kind `axiom` is named `propext`, `Quot.sound` or `Classical.choice`, and its type reads as the formula the validity lemmas are stated for (`quotSound_valid`, `propext_valid`, `classicalChoice_valid`, `M/SetSemantics/Consistency/Axioms.lean`), at the roles of `Eq`, `Iff`, `Nonempty` and the quotient. It is a hypothesis about what the user declared, not about the kernel. The proof is the model fold: `Env.Model.extend`-style induction along `P.pre` from the seed's model, using `P.supported` at each non-axiom entry (`Extend.setSupported`, `Extension.lean:152`) and the validity lemma at each axiom entry; then `E.Con` from the model (`M/SetSemantics/Soundness.lean`). It uses the metatheory's axiom of inaccessible cardinals and nothing else outside Lean's three.

## 8. What this milestone owes the others

| Owed to | Item |
|---|---|
| 1b | `reserved_nat_typed`: from `RowsDenote.reserved` and `reads` at the rows named `Nat`, `Nat.zero`, `Nat.succ`, the typed numerals (6.5) |
| 1c | `Pred` with `supported`; the container rows' field exchanges and projection certificates in `RowsDenote.reads` and `propProj` |
| milestones 3, 4 | `Step` as the target of each call's simulation; `Checks` as the form in which an engine run's result is recorded |
