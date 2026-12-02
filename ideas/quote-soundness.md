# Read-back soundness for the Rust kernel

## Goal

`Engine::quote` (`nbe.rs:5469-5528` at `9f5a5d8b4d`) reads a value back into a term of the arena. Its result is what `Input::whnf_under` and `Input::infer_under` return (`parse/query.rs:14-39`), and what the query part of M3 (`kernel-end-statement.md` §4.1, `QueryPost`) has to give a meaning: the returned term reads as an expression definitionally equal to the one the value represents. The existing proof of `quote` (`Layered/Check/QuoteInv.lean`, `QuoteSpec`) only keeps the engine invariant, the arenas and the cleanliness of names. This page states the semantic theorem, the universe-scope invariant it needs, and the shape of its proof.

## Statement

Read-back is the converse of evaluation, so the statement mirrors `MotiveInferFull` (`Layered/Nbe/Motives.lean:1136-1161`): the reading coordinates are fixed by the caller and quantified universally.

Fix the engines `en` and `en'` of `quote en v = Ok (r, en')`, a frame `Δ` and the depth `d = en.d` (binders opened by read-back itself). The value `v` reads as `a : CVal` with `a.Below d` and is universe-scoped (`ValScoped`, below). `MotiveQuote en' Δ d a r` says: for every world `W` with `WorldExtends (engineWorld en') W` and every logical world `L` with `WorldAgreesC W g K L`, `L.ps = Δ.params` and `L.unsafe_ = false`, where the footprint `K` is `CValNames W.node a` together with `CCtxNames W.node Δ`, and for every `Γ`, `ρ`, `Ξ : LocalTele k n`, `φ` and `sub : Subst k n` with

- `L.E[Γ] ⊢ ok`, `CtxEquiv L.E Ξ.toCtx Γ`, `SubstEquiv L.E Γ sub Ξ.letSubst`, `FreeMapAgrees ρ.loc φ sub`, `LocalsOK W L Γ ρ Δ.locals`,
- `RigidDomBelow ρ.rigid d`, `d ≤ k`, and `ρ.rigid j = some x → sub ⟨k - d + j⟩ = .var x` for `j < d`,

and every `e` with `RepC W L Γ ρ a e` and `L.E[Γ] ⊢ e : T`:

1. `r` has a reading `r'` (`ExprDenotes … L.ps … Ξ φ r r'` and `ExprProjTeleOK`) with `L.E[Γ] ⊢ e ≡ r'.subst sub : T`;
2. every other reading `r₂` of `r` under `Ξ, φ` gives `L.E[Γ] ⊢ r'.subst sub ≡ r₂.subst sub : T`, by `exprDenotes_unique_defeq` (`Nbe/Sound/SpinesAndCheckRules.lean:454-467`). This is the `TypedRead` clause of `QueryPost`.

Read-back writes rigid level `j` as `Bound (d - 1 - j)`, and Metalean reads `Bound idx` at depth `k` as `.var ⟨k - 1 - idx⟩` (`Metalean/Syntax.lean:583-585`), so `Bound (d - 1 - j)` is the slot `k - d + j`. That slot is why `d ≤ k` and the rigid coordinate condition are needed.

The world is quantified after the call because `WorldAgreesC` pins `L.nodes` in both directions (`Motives.lean:880-881`): a world taken before the call cannot read the nodes that read-back allocates. This is how `QuoteClean` is stated (`QuoteInv.lean:93-96`). The engine calls inside `quote` (`lam_domain`, `apply`, `instantiate`) return `Evidence` for their `Derives` judgments, which stays valid as the world grows. `derives_sound` turns it into `MotiveDom`, `MotiveApply` and `MotiveInst` at the final world.

The footprint needs `CCtxNames`. Take a local `x : A` with a fresh axiom `A`, and read back the inferred type of `fun (_ : Prop) => x`. That type is a `LamType` with an empty closure and the body `Free x`, so `A ∉ CValNames`. Yet `quote` infers the body's type and emits `Π (_ : Prop), A`. Locals' types reach the result through inference, so `CCtxNames` belongs in the footprint.

`quote_sound` states: `QuoteSpec`'s hypotheses together with `ValScoped` imply `MotiveQuote` for the result. It is proved beside `QuoteSpec` and reuses `QuotePost`, `QuoteOut` and `QuoteClean`.

## Universe scope

`RepC.sort` asks only `LvlDenotes L.ps u lv`, which is extensional. `ExprDenotes` of a `Sort` or `Const` node asks for `RawUnivDenotes` over `L.ps`, which is syntactic. With `L.ps = []`, the stored level `imax (Param p) 0` evaluates to `0`, so `RepC.sort` holds, but the exported `Sort (imax p 0)` has no reading. Read-back therefore needs a syntactic invariant: the levels in a quoted value use only `Δ.params`.

**Predicates.**

- `LvlIn R ps r`: the store level `r` uses only the parameters `ps`. This is structural over `R.s.u.levels`, like `LvlMatchesSrc` (`Nbe/LevelPrimitiveBE.lean:418`). Its source-level counterpart is `W.LevelUsesOnly` (`Nbe/Judgments.lean:70`).
- `paramsOf R ps env`: the parameter list a closure's source terms are written over. It is `ps` when the environment's substitution is `NONE`. Otherwise it is the substitution's `params`, whose `levels` list has the same length, with every entry `LvlIn R ps`.
- `TermLevelsIn W ps e`: every `Sort` level and every constant's universe argument reachable in the source term `e` satisfies `W.LevelUsesOnly · ps`, and every constant has as many arguments as its declaration has parameters.
- `ScopedStore W ps R`, the per-cell store invariant:
  - every `Sort l` cell has `LvlIn R ps l`;
  - every `Const (n, ls, _)` head has each entry of `ls` in `LvlIn R ps`, with arity equal to `n`'s parameter count;
  - every `Lam`, `Pi` and `LamType` cell with environment `env` has `TermLevelsIn W (paramsOf R ps env)` for its source domain and body;
  - every environment node's substitution satisfies the `paramsOf` condition.

  The cells a value reaches are again cells, so the invariant needs no recursion. `ValScoped` of a handle follows from `ScopedStore`.

**Carrier.** The query checker starts from `Store::default()` and runs one engine with `params = Δ.params` (`parse/query.rs:16,29`). Every cell of its store is created in that scope, so the invariant can be store-wide. Declaration checking hands one store across scopes, so the invariant cannot be an unconditional field of `Inv`. It is a field `levelScope` of `Inv`, guarded by a ghost `G.scope : Option (List U32)`:
- `some ps` asserts `ScopedStore W ps R`, and `ps = Δ.params`;
- `none` asserts nothing.

`InitEngine` sets `some Δ.params` for an empty store and `none` otherwise.

No additive route exists. `EnginePost` says nothing about new cells beyond `Inv`, and `quote` itself evaluates closure bodies through `apply` and `instantiate`. The fact must therefore be established wherever a cell is written, and those are the places that already re-establish `Inv`. Writes that leave the value and environment cells alone carry the field over unchanged, as `ClosureWorldOK.same_slots` does (`Nbe/Physical/Inv.lean:111`). The cells with levels are written only by:
- `Engine::sort` (`nbe.rs:1605`) and `Engine::constant` (`nbe.rs:1641`);
- closure allocation in `eval`;
- `subst_root` (`nbe.rs:2227`).

Each gets a lemma whose premise is the scope of its arguments. Its callers discharge that premise from:
- `subst_level` / `subst_list`, which give `LvlIn ps` from `TermLevelsIn (paramsOf env)` and the substitution's scoped `levels`;
- the level constructors `succ`, `max` and `imax`, which preserve `LvlIn`;
- `import_level` of a source level under a `NONE` environment, which turns `LevelUsesOnly ps` into `LvlIn ps` through `LvlMatchesSrc`;
- existing cells, through the invariant.

Every `subst_root` call checks arity first: `nbe.rs:3233` for definitions, `3500` for recursors and `3944` for `const_type`. So `subst_level`'s arity-mismatch fallback (`nbe.rs:2269-2273`) never runs on a scoped store. The invariant records that.

**Establishment.**
- Query inputs: `QueryPost` asks for safe scoped syntax, which includes that level parameters occur in the ordered parameter vector (`kernel-end-statement.md` §4.1). This gives `TermLevelsIn W Δ.params e` for the input. Arities come from `ExprDenotes` of constants.
- Opened locals: their types and let values are subterms of the input, so they are scoped the same way.
- Declarations: an admitted declaration's type, value and recursor rules read over its own `d.params` (`EnvOK`), which gives `TermLevelsIn W d.params`. `levelUsesOnly_toRawUnivDenotes` (`Nbe/Sound/MetaleanHelpers.lean:1328-1347`) bridges in the opposite direction, from the invariant to the reading.
- Identity substitutions: `identity_levels` (`nbe.rs:1059-1070`) skips `subst_root` only when the arguments are exactly `Param d.params[i]`. Those arguments are scoped, so `d.params ⊆ Δ.params`, and the declaration's body is scoped in `Δ.params` as well.

**Use in read-back.**
- `Sort l`: `export_level` copies `l` node by node into a term level `l'`, giving `LvlIn ps l ⇒ W'.LevelUsesOnly l' ps`. `levelUsesOnly_toRawUnivDenotes` then gives `RawUnivDenotes`, and `rawUnivDenotes_lvlDenotes` with `RepC.sort` gives `e = .sort lv` with the same denotation.
- `Const`: the same argument applies to each level, with the arity from the head clause.

## Proof structure

The proof is an induction over the same mutual contract as `QuoteSpec` (`QuoteContract`: `quote`, its guarded body, `quote_body` and the spine loop), with `MotiveQuote` added to each conclusion. An inner `Err` returns no term and carries no obligation. The cases follow `nbe.rs:5469-5528`. Inversion of `RepC` and `CHeadRep` is plain `cases`. Two representations of one value are related by `repC_unique_defeq`.

- **`Unused`**: an error.
- **`Sort l`**: see Universe scope.
- **`Nat i`**: a `Nat` node with the same number. `RepC.nat` gives the literal's reading `litN`.
- **`Str e`**: returns the node `e` itself, which `RepC.str` already reads.
- **`Lam`, `Pi`, `LamType`**: `lam_domain` gives the domain value. `engine_lam_domain_sound` and `MotiveDom` show it represents the domain `D` of `e`. `RepC.lam` and `RepC.pi` force `e` to be syntactically `.lam D b` or `.forallE D b`, and `RepC.lamType` gives `.forallE D B`, so no η step is needed. Quoting the domain gives `D'` with `D ≡ D'.subst sub`. `fresh(d, dom)` is the rigid variable at level `d`. The body call runs under these coordinates:
  - `Γ.snoc D`, `ρ.extendRigid d` (`RigidDomBelow (d + 1)` by `RigidDomBelow.extend`, locals by `LocalsOK.extendRigid`);
  - `Ξ.snocVar D'`, `liftFree φ`, `sub.lift`.

  These keep `CtxEquiv`, `SubstEquiv` (`substEquiv_lift`, `MetaleanHelpers.lean:1288-1297`) and the rigid coordinate condition: the new slot `k` is `.var` of the new last variable.

  The body value represents the body:
  - for a λ, `apply v x` by `MotiveApply`, which is β-equal to `b` with `#0` substituted, since `x` represents the variable (`CHeadRep.rigid`);
  - for Π, `instantiate v x` by `MotiveInst`;
  - for `LamType`, `B` itself.

  The body is quoted at depth `d + 1` to `B'`. λ- and Π-congruence close the case. A failure in the body returns `binder_failure`, an error.
- **`Neutral (h, sp)`**: `RepC.neutral` gives `e = applyArgs h' args'` with `CHeadRep h h'` and a representation for every argument. The head:
  - `Var level` becomes `Bound (d - 1 - level)` after the check `level < d`. It reads as slot `k - d + level`, which `sub` sends to `ρ.rigid level`.
  - `Local id` becomes `Free index`, which reads through `φ`. `FreeMapAgrees` gives `ρ.loc index` up to definitional equality.
  - `Proj (n, i, s)` quotes the major premise `s` and builds the `Proj` node. `CHeadRep.proj` gives the canonical projection term. Its parameters live at the source width and are pulled back through `localTeleEmb` (`MetaleanHelpers.lean:1299-1326`), with the selector congruence that the `project` motive uses.
  - `Const (n, l)` exports its levels in a loop. Its invariant is `List.Forall₂` between the exported prefix and the head's levels, each pair related as in Universe scope. It then builds the constant.

  The spine loop quotes the arguments in order and applies them with `Terms::app`. Its invariant indexes the remaining suffix of `sp`. It carries a typed accumulated prefix: the term built so far reads as `r'` with `L.E[Γ] ⊢ applyArgs h' (args'.take i) ≡ r'.subst sub : Tᵢ`, where `Tᵢ` comes from inverting `e : T` along the spine. Application congruence extends the prefix by one argument.

## Consumers

- **`whnf_under`, `n = 0`.** `Checker::reduce` (`check.rs:383-395`) first returns `e` itself when `is_whnf e`, and `e`'s reading closes that path by reflexivity. Otherwise it evaluates, reduces to weak head form and reads back at depth 0. `MotiveEval`, `MotiveWhnf` and `MotiveQuote` compose to `e ≡ w'`.
- **`infer_under`, `n = 0`.** `infer_term` gives `MotiveInferFull` with a type value `τ`. `read_back` quotes `τ` to `T'` with `T ≡ T'`. `T : Sort u` follows from `hty.regular` (as in `Check/CheckSoundness.lean:374`).
- **`n > 0`.** This is a stage of its own, in `Layered/Check/Query.lean`:
  - **open**: `Checker.local` adds locals without checking them. `LocalsOK` and `FreeMapAgrees` come from `QueryPost`'s well-formed telescope, including the values of `snocLet` entries.
  - **`subst_many`**: replaces the bound variables by the opened locals. It keeps the reading through `extendFreeStack` (`exprDenotes_openFree_aux`).
  - **`Checker::bind`** (`Bind.lean:345-355`): closes the result over the locals as λs or Πs. It drops let values and compares the reclosed domains under each source prefix's `letSubst`, which returns to an empty `φ`.

  `derives_sound`, `nbe_eval`, `nbe_whnf` and `nbe_infer_full_locals_sound` already allow an arbitrary open frame `Δ.locals`.

## Relation to the reference proof

Metalean's `quoteM` (`Metalean/Checker/Value/Eval.lean:1270-1319`) and `quoteM_sound` (`Metalean/Checker/Value/Soundness.lean:9221-9234`) prove the same statement for the reference checker. They use `Val.Rep` in place of `RepC` and a value context in place of `(Γ, ρ.rigid, d)`. The case split above is theirs. The Rust proof differs in five places:
- read-back allocates in the arena, which the world quantified after the call handles;
- levels are exported from the store, which needs the universe-scope invariant;
- query and checker locals are `Free` nodes read through `φ`;
- the value shapes are Rust's: `LamType`, the `Proj` head, and number and string literals as nodes;
- the footprint includes the local frame's names.
