# Read-back soundness for the Rust kernel

## Goal

`Engine::quote` (`nbe.rs:5440-5510` at `9f5a5d8b4d`) reads a value back into a term of the arena. Its result is what `Input::whnf_under` and `Input::infer_under` return (`parse/query.rs:14-39`), and what the query part of M3 (`kernel-end-statement.md` §4.1, `QueryPost`) has to give a meaning: the returned term reads as an expression definitionally equal to the one the value represents. The existing proof of `quote` (`Layered/Check/QuoteInv.lean`, `QuoteSpec`) only keeps the engine invariant, the arenas and the cleanliness of names. This page states the semantic theorem and the shape of its proof.

## Statement

Read-back is the converse of evaluation, so the statement mirrors `MotiveEval` (`Layered/Nbe/Motives.lean`). Fix a world `W`, a generation `g`, a frame `Δ` and a depth `d` (the engine's `en.d`, the number of binders opened by read-back itself). For a value handle `v` that reads as `a : CVal` with `a.Below d`, and `quote en v = Ok (r, en')`, `MotiveQuote W g Δ d a r` says:

1. Footprint: every name of the term `r` is in the footprint of `a`'s names, as for the other motives.
2. For every logical world `L` agreeing with `W` on that footprint, every typed frame `(Γ, ρ)` with `L.E[Γ] ⊢ ok`, `RigidDomBelow ρ.rigid d` and `LocalsPartialOK W L Γ ρ Δ.locals`, and every `e` with `RepC W L Γ ρ a e` and `∃ T, L.E[Γ] ⊢ e : T`, there are a telescope `Ξ : LocalTele k m`, a free map `φ` and a substitution `sub : Subst k n` such that:
   - `EnvTyped L.E Γ sub` and `FreeMapSound ρ.loc φ sub`, and `sub` sends the de Bruijn index `d - 1 - j` to `ρ.rigid j` for every `j < d` (read-back writes the rigid level `j` as `Bound (d - 1 - j)`);
   - `r` has a reading `r'` (`ExprDenotes … Ξ φ r r'` and `ExprProjTeleOK`) with `L.E[Γ] ⊢ e ≡ r'.subst sub : T` for every `T` with `L.E[Γ] ⊢ e : T`.

The theorem `quote_sound` is `QuoteSpec`'s hypotheses ⇒ `MotiveQuote` for the result. It sits beside `QuoteSpec` and reuses its postcondition `QuotePost` (arena extension, so earlier readings stay valid by `ExprDenotes.mono`).

## Proof structure

Induction over the same mutual contract as `QuoteSpec` (`QuoteContract`: `quote`, its guarded body, `quote_body` and the spine loop), with the motive conjoined to the invariant. The cases follow `nbe.rs:5440-5510`:

- **`Unused`**: an error, no obligation.
- **`Sort l`**: `export_level l` interns a level whose reading is the `LvlDenotes` of `l` (existing level-export lemmas). `RepC.sort` gives `e = .sort lv`.
- **`Nat i`**: a `Nat` node with the same number; `RepC.nat` gives the literal's reading `litN`.
- **`Str e`**: returns the existing `Str` node `e`; `RepC.str` already reads that node.
- **`Lam`, `Pi`, `LamType`**: `lam_domain` gives the domain value. By `engine_lam_domain_sound` and `MotiveDom` it represents the domain `D` of `e`'s type for a λ, or `e`'s own domain for Π types. The domain is quoted recursively to `D'` with `D ≡ D'`. `fresh(d, dom)` makes the rigid variable at level `d` of type `dom`, so the extended frame `(Γ.snoc D, ρ.extendRigid d)` satisfies `RigidDomBelow (d + 1)`. The body is `apply v x` for a λ (`MotiveApply`: it represents `e.wk #0`) and `instantiate v x` otherwise (`MotiveInst`: it represents the codomain `B`). It is quoted at depth `d + 1` to `B'`. The results are:
  - for a λ, `e ≡ λ D. (e.wk #0)` by η at `e`'s Π type, then `≡ λ D'. B'` by λ-congruence;
  - for Π and `LamType`, `RepC.pi` and `RepC.lamType` invert to `e ≡ Π D B`, then Π-congruence.
  A failure in the body returns `binder_failure`, an error with no obligation.
- **`Neutral (h, sp)`**: `RepC.neutral` gives `e = applyArgs h' args'` with `CHeadRep h h'` and `RepC` for every argument. The head is read back as follows:
  - `Var level` becomes `Bound (d - 1 - level)` after checking `level < d`, which reads as `ρ.rigid level` through `sub`;
  - `Local id` becomes `Free index`, which reads through `φ` and `FreeMapSound` as `ρ.loc index`;
  - `Proj (n, i, s)` quotes the major premise `s` and builds the projection node;
  - `Const (n, l)` exports its levels and builds the constant.
  The spine arguments are quoted in application order and applied with `Terms::app`. Typing of every prefix application comes from inverting `e : T` along the spine. The equality follows by application congruence, one argument at a time.

Every recursive call needs a typed `e`. These come from the inversions above: Π-domain formation, the body in the extended context, the application spine, and the projection's major premise.

## Relation to the reference proof

Metalean's `quoteM` (`Metalean/Checker/Value/Eval.lean:1270-1319`) and `quoteM_sound` (`Metalean/Checker/Value/Soundness.lean:9221-9234`) prove the same statement for the reference checker, with `Val.Rep` in place of `RepC` and a value context `vctx` in place of `(Γ, ρ.rigid, d)`. The case split above is theirs. The Rust proof differs in four places:
- read-back allocates in the arena, which `QuotePost` and reading monotonicity handle;
- levels are exported through the level store;
- query and checker locals are `Free` nodes read through `φ`, where Metalean has no free locals;
- the head and value shapes are Rust's (`LamType`, the `Proj` head, string and number literals as nodes).

## Consumers

- `whnf_under` at `n = 0`: `Checker::reduce` is evaluation, weak-head reduction and read-back at depth 0. `MotiveEval`, `MotiveWhnf` and `MotiveQuote` compose to `e ≡ w'` for the reading `w'` of the result.
- `infer_under` at `n = 0`: `infer_term` gives `MotiveInferFull` with a type value `τ`, and `read_back` quotes `τ` to a term whose reading `T'` satisfies `e : T'` (the represented type and `T'` are equal as types).
- `n > 0`: the opened locals are `Head::Local` values, read back as `Free`. `Checker::bind` then abstracts them back into λ or Π binders over the query's telescope, which is the reading `QueryPost` asks for.

## Open points

- Inversion lemmas for `RepC` at `lam`, `pi` and `lamType` (only the constructors are used so far) and for `CHeadRep` at each head.
- The η step for a λ value whose represented `e` is not itself a λ (a neutral of Π type never reaches the λ case; a λ value always represents a term definitionally equal to a λ).
- The `Proj` head's reading uses the structure-projection form of `ExprDenotes`. It needs the same selector congruence the `project` motive uses.
