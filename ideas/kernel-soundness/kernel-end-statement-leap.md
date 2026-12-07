# The kernel's end statement in leap's terms (draft)

This is a draft of the end statement written for a reader who knows leap's calls into the kernel, Lean terms, and metalean's typing rules, and nothing else. It stands next to the signed statement ([kernel-end-statement.md](kernel-end-statement.md), `KernelSound`), which it does not replace until it is agreed. It does not mention the kernel's state, its journal, cuts, captured arenas or world families, and it does not mention the model the proof uses.

Part 1 is the statement. Part 2 compares it with the signed statement element by element. Part 3 answers why the signed statement has the shape it has. The Lean text has not been compiled.

## Part 1. The statement

### 1.1 What the reader is given

**The calls.** `Call` and `CallReturn` are leap's calls and what each returns, as the signed statement lists them (`EndStatement/Calls.lean:98-138`): creating an input; the four builders for names, universe levels and term nodes; declare; flush; checkpoint, commit and rollback; the three queries; the inspections and the two naming calls; the two memory calls.

**A transcript** is what leap sees of a run: the calls made, in order, each with what it returned.

```lean
structure Event where
  call : Call
  ret : CallReturn call

abbrev Transcript := List Event

/-- `tr` is what some run of build `b` showed: the calls that returned, and their returns. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop
```

`Runs` is the only place the kernel's code enters. It says that the extracted kernel, run from the start on these calls, returned these values; a call that panicked or did not return ends the transcript before it. The reader does not need its definition to read the theorem.

**Trees.** A name is a structural name. A universe level and a term are trees (`ULevel`, `Term`); a declaration over trees is `Decl`, with one constructor per kind leap can submit. These are the definitions of sections 1 and 3 of [stateful-layer-m1a.md](stateful-layer-m1a.md), which belong to the statement and not to the model: they are the syntax leap builds.

**Reading a tree as a Lean term.** `Roles E` says which constant, inductive type, constructor, recursor or quotient primitive of the environment `E` each declared name is. `Reads E ρ ps Γ t e` says the tree `t` is the term `e` of `E`: a constant is the term of its role at the given universe levels, a numeric literal is the unary numeral of the declared `Nat`, a string literal the corresponding term of the declared `String`, a projection the calculus's projection of the declared structure, and every other node is the same node of the calculus.

### 1.2 What a handle stands for

The builders return handles. Leap can compute what each stands for from the builder calls alone; the kernel also returns handles leap did not build, in query answers and in inspected rows, and leap learns what those stand for by inspecting them. The statement says there is one consistent reading of all of them.

```lean
/-- What each handle of one input stands for at one point of a transcript. -/
structure Meaning where
  name : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- `ms i` is the meaning after the first `i` events. -/
structure Readable (tr : Transcript) (ms : Nat → InputId → Meaning) : Prop where
  /-- A builder's result stands for the node it was given, over what its arguments stand for. -/
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  /-- An inspection of a name, level or node returns what the handle stands for. -/
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  /-- A handle keeps what it stands for, until a rollback past the point it was made. -/
  kept : ∀ i ev, tr[i]? = some ev → ¬ ev.IsRollback → (ms i) ≤ (ms (i + 1))
  /-- A rollback returns to the meaning at its checkpoint. -/
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j → ms (i + 1) = ms j
```

`BuilderAgrees m ev m'` is, for `strName prefix s` returning `n`: `m'.name n = (m.name prefix).map (·.str s)`; likewise a numeric component; for `level u` returning `l`: `m'.level l` is the tree of `u` with its child handles read in `m`; for `node x` returning `e`: `m'.term e` is the tree of `x` with its child handles read in `m`. Handle `0` is the anonymous name and the level zero. `InspectionAgrees` is the same equations read from the return of `nameKey`, `getLevel` and `getNode`. `≤` is extension of the three maps.

### 1.3 The declarations leap has been told are accepted

Leap can compute this list from the transcript, per input. A declaration is *settled* once a flush has succeeded after it; queries, checkpoints and commits flush.

```lean
/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def accepted (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) : List Decl
```

It is defined by one pass over the transcript, keeping a list of declarations each marked pending or settled, and a saved copy of the list per checkpoint token:
- `declare d` returning `Ok`: append `d`, read in the meaning at that point, as pending; if every name it declares is already in the list, change nothing.
- `flush`, a query, `checkpoint` or `commit` returning `Ok`: mark every entry settled. A `checkpoint` also saves the list under the token it returns.
- `rollback` to a token, returning `Ok`: the list becomes the copy saved under that token.
- any call returning `Err`: change nothing.

`accepted` is the settled entries. Pending declarations and declarations after a failure are not in it, and the theorem says nothing about them.

### 1.4 The theorem

```lean
theorem kernel_sound (b : BuildIdentity) (tr : Transcript) (h : Runs b tr) :
    ∃ ms, Readable tr ms ∧
    ∀ (i : Nat) (iid : InputId), i ≤ tr.length →
      ∃ (ζ : Sigs) (E : Env ζ) (ρ : Roles E),
        EnvWF E ∧                                                    -- metalean's typing rules
        Realizes E ρ (accepted (tr.take i) ms iid) ∧                 -- 2. accepted declarations
        (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr i →
            AnswerHolds E ρ (ms (j + 1) iid) ev) ∧                   -- 3. queries and inspections
        (StandardAxioms (accepted (tr.take i) ms iid) → Consistent E) -- 4. consistency
```

**1. Handles** is `Readable`.

**2. Accepted declarations.** `Realizes E ρ ds` says that `E` is the environment of exactly the safe declarations of `ds`, in order:
- *every declared name has its type.* For each safe declaration of `ds` and each name it declares with a type, the type's tree reads as a type of `E`, and the name's term in `E` has that type. For an inductive block this is each type former and each constructor at the type leap submitted.
- *definitions unfold and theorems are proved.* A definition's term is convertible to the reading of its value. A theorem's and an opaque constant's value reads as a term of the stated type.
- *nothing else is there.* The entries of `E`, in order, are one per safe declaration of `ds` in order (the four quotient members share one entry), and every axiom of `E` is an axiom declaration of `ds`.
- *unsafe and partial declarations are outside.* They are in `accepted` and not in `E`; no safe declaration's reading mentions one.

**3. Queries and inspections.** `AnswerHolds E ρ m ev` is by the kind of call, for a call that returned normally with `Ok`:
- `whnfUnder e n` returning `r`: under the first `n` binders of `e`, the body of what `r` stands for is convertible in `E` to the body of what `e` stands for, at a common type.
- `inferUnder e n` returning `r`: under those binders, the body of `e` has the type that the body of `r` stands for.
- `defEqUnder a b n` returning `true`: under those binders the two bodies are convertible in `E`. Returning `false` claims nothing.
- an inspection of a declared name returning a row: the row is what the rules define for that name. Its type reads as the type of the name's term in `E`. A constructor row is a constructor of its inductive type with the stated field count. A recursor row is the recursor of its inductive type: its type reads as the calculus's recursor type, and each of its rules reads as a term for which the calculus's computation rule is the stated equation.

**4. Consistency.** `StandardAxioms ds` holds when every safe axiom declaration of `ds` is `propext`, `Quot.sound` or `Classical.choice` at its standard statement. `Consistent E` is that no closed term of `E` has type `False` (`∀ P : Prop, P`).

### 1.5 What the theorem assumes

Nothing about the kernel's behaviour and nothing about how leap calls it. It rests on the base named in [stateful-layer-premises.md](stateful-layer-premises.md), section 0: the toolchain and the extraction, the laws of the Rust library code the kernel calls, the thread and atomic primitives, and the metatheory's axioms.

## Part 2. The signed statement, element by element

(second reviewer)

## Part 3. Why the signed statement has the shape it has

(second reviewer)
