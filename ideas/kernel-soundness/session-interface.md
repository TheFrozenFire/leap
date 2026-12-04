# Session theorem interface for M1–M3 and local M4

**Draft for joint review.** This milestone concerns every live prefix of returned calls. The two existence claims about closed returning transcripts belong to the extraction and host milestone. Both standing reviewers own the interface. A worker proposes an amendment to them, and both approve the exact revision before either side uses the change.

## Pure cell views and the bridge to the signed statement

The theory imports Metalean and its Lean dependencies only. A slot stays an element of a parameter type `H`; `index : H → Nat` gives its numeric index when a constructor calls for one. The concrete instance takes `H := U32` and `index := fun h => h.val`. This preserves parameter vectors and all their dependent lengths literally. The theory works directly on finite cell readings. It never needs a second, recursively decoded expression language.

```lean
inductive LevelView (H : Type) where
  | zero
  | param (name : H)
  | succ (u : H)
  | max (u v : H)
  | imax (u v : H)

inductive NodeView (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : H)
  | lam (domain body : H)
  | pi (domain body : H)
  | letE (type value body : H)
  | proj (owner : H) (field : Nat) (subject : H)
  | natLit (value : Nat)
  | strLit (text : String)

inductive KeyView (H : Type) where
  | root
  | str (parent : H) (component : String)
  | num (parent : H) (component : Nat)

structure Cells (H : Type) where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat
  key : Nat → Option (KeyView H)
  level : Nat → Option (LevelView H)
  node : Nat → Option (NodeView H)
```

Project a captured node or level with `Option.map`. Map every constructor by its arguments, projecting bound indices, projection field indices and big naturals to their natural values. Flatten a constant's universe arguments with the signed `UniverseArgs.toList`. For names use `Option.bind`; an invalid UTF-8 string component maps to `none`. Key derivability is then equivalent even for an arbitrary scope whose key graph contains invalid UTF-8 or cycles. The pure finite-derivation relation has the root rule and the two extension rules following the parent edge. For the reverse implication, invert the matching projected lookup. For a string key, this yields the original key, a successful decode and the parent index; apply the induction hypothesis to the derivation for the parent. The root and numeral cases follow by the same constructor inversion with no decode. This proves an iff for every scope, including scopes outside well-formed histories.

Keep the three distinct judgments for levels: structural comparison across arenas retains operand order and compares parameter *names*, raw level reading uses a parameter's position in the supplied vector, and semantic reading interprets that raw tree. Translating a raw level derivation in either direction uses the corresponding constructor on the matching projected cell, the same parameter lookup at a `Fin ps.length` index, and the induction hypotheses on the children. The iff for semantic reading uses the same witness tree in both directions. Existing definitions are in `src/LeapRefinement/Decode.lean:52–98`.

For the reading of expressions, move the constructors at `src/LeapRefinement/EndStatement/Syntax.lean:613–676` verbatim up to the view substitutions. The pure binding table's domain for `resolve` is `H`, so the concrete instance can copy `resolve`, `coord`, `indDecor`, their proofs and `support` without changes. Terms, telescope, free map, head rules, `denoteCoord`, `litC`, `litN`, `litL`, `litS` and `TelescopeProjOK` have the same indices and definitions. Compare the concrete specialization with the pinned reading by induction on either derivation. For each cell premise, case on the original option and constructor, simplify its view and invert `some` equality. The constant case transports the universal argument list by induction on its `List.Forall₂` proof; both `none` and an empty vector project to the same argument list, as the old rule specifies. The binder cases recurse under the same extended telescope and free map. The projection case uses the same owner occurrence, field permutation, source telescope, subject typing, stage permission and projection-motive witness on both sides. The literal cases keep the same denoting expression. For `TypedRead`, carry the same positive witness and typing proof; convert each alternate reading in the *opposite* direction before invoking coherence. This proves an iff with identical expression and type, with no totality requirement on the supplied tables or cells.

The concrete adapter also owes equivalences for every relation the signed conclusion observes, including raw tree comparison, binder peeling, returned domains and the staged inductive clauses. Agreement on closed constants alone does not establish that bridge.

## Submissions and installed rows

Source signatures and installed row signatures contain the same three fields. A submitted theorem and opaque declaration remain separate. The installed identity retains either a body and its theorem tag, a 128-bit fingerprint, or inductive metadata. It is necessary for error accounting and duplicate receipts even when the theory creates zero logical entries. The following views live alongside `Cells`. `Export.Hints`, `Export.Safety` and `Export.QuotKind` are the pure enumerations in `Metalean/Export/Basic.lean:129–146`.

```lean
structure SignatureView (H : Type) where
  name : H
  params : List H
  ty : H

structure RuleView (H : Type) where
  ctor : H
  nfields : Nat
  rhs : H

inductive IdentityView (H : Type) where
  | body (v : H) (theoremTag : Bool)
  | theoremHash (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List H) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : H) (params fields : Nat) (unsafeFlag : Bool)

inductive KindView (H : Type) where
  | axiomRow
  | definition (value : H) (hints : Metalean.Export.Hints)
  | opaqueRow
  | former (params indices : Nat) (ctors : List H) (recursive reflexive : Bool)
      (nested : Nat) (all : List H) (resultLevel indexLevel : H)
  | ctor (parent : H) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List (RuleView H))
      (k : Bool) (parent : H)
  | quotient (tag : String)

structure RowView (H : Type) extends SignatureView H where
  kind : KindView H
  unsafeFlag : Bool
  partialFlag : Bool
  identity : Option (IdentityView H)

structure SubmittedCtor (H : Type) where
  sig : SignatureView H
  fields : Nat
  unsafeFlag : Bool

structure SubmittedFormer (H : Type) where
  sig : SignatureView H
  indices : Nat
  constructors : List (SubmittedCtor H)
  unsafeFlag : Bool

structure SubmittedDef (H : Type) where
  sig : SignatureView H
  value : H
  hints : Metalean.Export.Hints

inductive DeclView (H : Type) where
  | axiomRow (sig : SignatureView H) (unsafeFlag : Bool)
  | definition (d : SubmittedDef H) (safety : Metalean.Export.Safety)
  | theoremRow (sig : SignatureView H) (value : H)
  | opaqueRow (sig : SignatureView H) (value : H) (unsafeFlag : Bool)
  | block (params : Nat) (types : List (SubmittedFormer H))
  | quotient (sig : SignatureView H) (kind : Metalean.Export.QuotKind)
  | mutualDefs (defs : List (SubmittedDef H)) (safety : Metalean.Export.Safety)

structure RecordView (H : Type) where
  epoch : Nat
  eventIdx : Nat
  submitted : DeclView H
  before : Cells H
  expectedNames : List H
  submittedSafe : Bool
  rows : List (H × RowView H)
  removed : List H
  after : Cells H

inductive Cut (H : Type) where
  | fresh (epoch : Nat)
  | snoc (pred : Cut H) (q : RecordView H)
```

Project concrete declarations into these views by constructor matching in `generated/Kernel/Types.lean:303–376,734–809`. Use unsigned values for counts, indices, heights and fingerprints. Preserve handles for names and expression or universe references. The stored quotient tag is a string; a submitted quotient kind is a four-way sum. Copy flags, removed keys, argument order, every rule and both retained inductive identity vectors. The refinement proves the `expectedNames` and `submittedSafe` fields equal the functions of the submitted declaration at creation of the record. The pure interface retains both fields so that mapping an arbitrary old record requires no reachability or well-formedness proof. Fresh row order and duplicate member order are separately computed functions.

## Cuts, names and the observer

A cut has an input-allocation identity and an ordered sequence of fresh accepted submissions that have settled on that history. Each row has an occurrence identity given by its input allocation, declaration event and index in the block. The index is in canonical role order for fresh declarations. A duplicate receipt instead uses submitted member order. Interned slot numbers can be reused after rollback. A theory-side name is a structural `Lean.Name`, and the map from a particular scope's name slots to names is a partial function. Different scopes can give the same slot number different meanings.

The following part of the interface is independent of expression reading. It uses only core Lean. Rows are listed in the canonical installation order at the cut. The refinement supplies the row list and proves both uniqueness properties from the cut's installation history. The caller supplies neither property to the final theorem.

```lean
structure Placement where
  epoch : Nat
  eventIdx : Nat
  rowInBlock : Nat
  deriving DecidableEq

structure NamedPlacement where
  name : Lean.Name
  occurrence : Placement
  safe : Bool

structure Catalogue where
  rows : List NamedPlacement
  uniqueNames : (rows.map NamedPlacement.name).Nodup
  uniqueOccurrences : (rows.map NamedPlacement.occurrence).Nodup

def atName (c : Catalogue) (n : Lean.Name) : Option Placement :=
  (c.rows.find? (fun r => r.name == n)).map NamedPlacement.occurrence

def resolveAt {H : Type} (c : Catalogue) (decode : H → Option Lean.Name)
    (slot : H) : Option Placement :=
  (decode slot).bind (atName c)

def supportAt (c : Catalogue) (spellings : List Lean.Name)
    (n : Lean.Name) : Option Placement :=
  if n ∈ spellings then atName c n else none

def onCoordinates {α : Type} (coord : Placement → Option α)
    (o : Option Placement) : Option Placement :=
  o.bind fun p => if (coord p).isSome then some p else none

theorem onCoordinates_bind {α : Type} (coord : Placement → Option α)
    (o : Option Placement) :
    (onCoordinates coord o).bind coord = o.bind coord
```

The theory fixes `spellings` to the signed spelling list. Its public table takes `resolveAt` and `supportAt` for every placement including flagged rows. Its checker table applies `onCoordinates` to both results. Both tables use the same coordinate map and inductive decorations. For the displayed theorem, split on `o`. At `none` both sides reduce to `none`. At `some p`, split on `coord p`. A missing coordinate gives `none` on both sides, and `some r` gives `some r` on both. For the lookup equation of `atName`, induct on the rows. If the head name matches, the tail contains no row of that name by `uniqueNames`. Otherwise drop the head and apply the induction hypothesis. Substitution yields the exact graph of either public lookup. For an arbitrary scope, `decode slot = some n` means the finite structural derivation of the slot's name is `n`. A scope with a cyclic or missing key can have `none`. This specification applies even to the arbitrary completed scopes quantified over by the end statement.

## What crosses the interface

An admission is evaluated at the strict predecessor of the submitted record in this input. The source expression is captured at submission and installed rows at the end of that call. A later check can supply a judgment about the earlier source only with a proof relating its reading to those captures. Queries likewise distinguish the scope of each operand from that of the returned expression. The theory owns environment extension, the table at every scope, the axiom ledger and reuse of one world for every visit to the same cut.

| Outcome | Local evidence consumed by the theory | Environment operation |
| --- | --- | --- |
| Safe axiom | Duplicate-free universe parameters and a coherent reading of the submitted type as `A : Sort u` | Append `.axiom A` and add its occurrence to the ledger |
| Safe definition | A coherent type reading `A : Sort u` and value reading `v : A` | Append `.def A v` |
| Theorem | A coherent type reading `A : Sort 0` and proof reading `v : A` | Append `.opaque A` |
| Safe opaque declaration | A coherent type reading `A : Sort u` and body reading `v : A` | Append `.opaque A` |
| Quotient type | Predecessor support and coordinate for `Eq`, exact `(E.get ηEq).block = Eq.block`, coherent submitted type reading and its conversion to the canonical quotient type in the one-entry extension | Append `.quot ηEq` and bind the type role |
| Quotient constructor, lift and induction | Submitted canonical name, arity, predecessor type role, constructor role for either eliminator, and coherent type reading convertible to that primitive at this quotient head | Bind the new member role on the existing head |
| Safe inductive, ordinary or nested | The canonically chosen block and decoration, formation by stages, constructor exchange, public role correspondence, minors and oriented rules required by the signed inductive statement | Append the block and bind its public roles in installation order |
| Flagged declaration or block | Exact flags, roles and installed rows, including generated rows; zero logical entries | Preserve the environment and extend public name lookup |

For constants, coherence includes equality at the claimed type of every alternative reading of the same captured syntax. An arbitrary well-typed expression in the predecessor cannot serve as evidence about the submission. Metalean's primitive rules for producing the new well-formed environment are `EntryWF.axiom`, `EntryWF.def`, `EntryWF.opaque`, `EntryWF.quot`, `EntryWF.inductive` and `EnvWF.snoc` in `Metalean/Typing/Env/Defs.lean:20–53`. The axiom arm supplies its type judgment and records its origin. The opaque arms use the body's judgment before discarding the body. The quotient type arm must use equality of the installed block as demanded by `EntryWF.quot`.

A query judgment ranges over the caller's well-formed local telescope and every eligible reading at the input scope. Inference returns a coherently read type and a term of that type. Weak-head normalization returns a coherently read term equal to the typed input. A true conversion result gives typed equality of the two well-typed inputs at their common type. A false result carries no inequality judgment. Every returned binder domain is compared after substitution of earlier local definitions. An empty telescope has no domain comparisons. These judgments apply to successfully returned queries after settlement.

## Literal checking at the refinement boundary

The proof source at `835d327e5a` requires a property of stages with a safe zero-universe definition named `String.ofList`. In `layered/Layered/Nbe/Motives.lean:906–910`, any denotation of this name entails a denotation of `String` and a function type with that codomain. A fresh input admits the ordinary closed definition `String.ofList : Sort 1 := Sort 0` before any declaration of `String`. The name prefix is interned, but has no declaration row. The former name has a coordinate and denotes the definition head; the latter has no placement in the catalogue. The two support equations therefore give a direct contradiction to that invariant.

At Rust `55f09f3508`, `kernel/src/builtins.rs:68–74` passes unreserved declarations, and `kernel/src/parse.rs:1361–1369` queues this ordinary safe definition. The source test at `kernel/src/parse/query.rs:141–157` checks the same type and body under an ordinary name. The relevant zero-argument denotation and support composition are in `src/LeapRefinement/EndStatement/Syntax.lean:487–492,518–521`. The consumer of the false implication is `layered/Layered/Nbe/Sound/StringNativeRules.lean:990–1053`. Physical checking distinguishes the schema-checked path, checked fallback and unchecked type query at `kernel/src/nbe.rs:2973–2981,3003–3032,4004`. The refinement supplies canonical-package evidence at uses that require string-literal typing. Declarations use their literal checks. For queries the extraction worker owns the canonical-package guard and its extraction. The theory proves the conditional implication from canonical signatures to typing of the actual literal expansion. No condition on the declaration of an arbitrary name with no literal use is needed. This finding concerns a proof premise. The example itself is a well-typed definition.

The exact projected per-kind Lean statements, their query counterparts and the unconditional return-prefix theorem still need joint review. This draft carries no signature or authorization to resume proof work.
