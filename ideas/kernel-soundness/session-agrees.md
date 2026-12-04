# Session theorem, refinement side: from the coupling to the checker's world agreement

**Draft by the Fable reviewer for the refinement plan (`session-refinement.md`); unsigned.** It states the one lemma through which every checker soundness theorem of the layered library is applied to a coupled world of the theory (`session-theory.md`), lists exactly what each kind of check must supply to it, and derives the constant and query evidence of the interface from it. Lean source lines are relative to `kernel/verification/refinement` at `kernel-metatheory` `835d327e5a`; MO = `layered/Layered/Nbe/Motives.lean`, IB = `layered/Layered/Check/InductiveBridge.lean`, EPS = `layered/Layered/Check/EntryPointsSoundness.lean`. Rust lines are `kernel/src` at pin `55f09f3508`.

## Setting

A check is a run of the checker on a physical world `Wp : Layered.Nbe.World` (MO's `World`: `node`, `srcLevel`, `level`, `decl`, `known`, `natOp`, `authorized`) with a spelling map `g : GenContextC` and key names `K`, reading node, level and key cells `nodes`, `levels`, `keys`. Write `c := cellsOf nodes levels keys` for their view. The check is for a cut `h : Cut U32` (the strict predecessor of the record being checked, or the settled cut of a query) and a theory world `W` at that cut. `viewRow d` is the view of a physical row's `DeclInfo` (parameters, type, kind, the two flags) and `RowView.toInfo` the same four fields of a row view, so `viewRow d = r.row.toInfo` says the physical row at a slot is the cut's row.

The logical world the checker's theorems are applied to is the concrete counterpart of `W.logical index hE h c ps hnd` (theory plan, section 1.2): environment `W.E`, table `W.chk index h c`, cells `nodes`, `levels`, parameters `ps`, with any two flags. Call it `Lc W hE h nodes levels keys ps hnd u p`.

## Readiness

```lean
structure Ready (h : Cut U32) (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (keys : Nat → Option env.NameKey)
    (Wp : Layered.Nbe.World) (g : GenContextC) (K : U32 → Prop) : Prop where
  /-- The check's cells extend the cells every row of the cut was installed in. -/
  cellsLe : ∀ r ∈ h.rows index, CellsLe r.cells (cellsOf nodes levels keys)
  /-- One slot per name. -/
  canon : ∀ s s' nm, decodeName index (cellsOf nodes levels keys) s = some nm →
    decodeName index (cellsOf nodes levels keys) s' = some nm → s = s'
  /-- The physical world reads these cells. -/
  nodeEq : ∀ e nd, Wp.node e = some nd ↔ nodes e.val = some nd
  srcLevel : ∀ l u, Wp.srcLevel l = some u → levels l.val = some u
  levelEval : ∀ l v, Wp.level l = some v → RawUnivEval levels l v
  /-- Every safe row of the cut is the physical row at the slot that names it. -/
  rowAt : ∀ r ∈ h.rows index, r.safeRecord = true →
    ∀ s, decodeName index (cellsOf nodes levels keys) s = some r.name →
      ∃ d, Wp.decl s = some d ∧ viewRow d = r.row.toInfo
  /-- Every safe physical row the check can reach is a safe row of the cut. -/
  footIn : ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
    ∃ r ∈ h.rows index, r.safeRecord = true ∧
      decodeName index (cellsOf nodes levels keys) n = some r.name
  /-- A spelling the context resolves to a physical row is resolved at that spelling's own name. -/
  spellName : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    decodeName index (cellsOf nodes levels keys) n = some sp
  /-- The context resolves the spelling of every safe row of the cut. -/
  spellAll : ∀ sp ∈ fixedSpellings, ∀ r ∈ h.rows index, r.name = sp → r.safeRecord = true →
    ∃ n, g.resolve sp = some n ∧ decodeName index (cellsOf nodes levels keys) n = some sp
  known : GenKnownMatch Wp g
```

`Ready` mentions no world of the theory and no typing. It also needs, of the cut alone, one fact beyond the theory plan's `CutWF`: every row of a safe record is safe (`r.safeRecord = true → r.row.Safe`); the theory plan's `RecordShape` has it for constants and quotients and states it for blocks.

## The lemma

```lean
theorem agrees_of_ready {h : Cut U32} {W : TWorld} (hwf : CutWF index h) (hE : EnvWF W.E)
    (hC : CatOK index h W) (hS : CutSem index h W)
    {nodes levels keys} {Wp : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hR : Ready h nodes levels keys Wp g K)
    (hNat : NativeAt h W hE nodes levels keys Wp)          -- the extraction milestone's native clause
    (hStr : StringAt h W hE nodes levels keys Wp)          -- the conditional string clause, section "Strings"
    (ps : List U32) (hnd : ps.Nodup) (u p : Bool) :
    WorldAgreesC Wp g K (Lc W hE h nodes levels keys ps hnd u p)
```

`NativeAt` is exactly the `nativeSound` field of `WorldAgreesC` (MO:936-950) for `Wp` and this logical world; the extraction milestone proves it from `hS.rows` and `hR`. Proof, one field of `WorldAgreesC` (MO:862-960) at a time. Write `B := W.chk index h c`. Two facts are used throughout.

*(a) A resolved slot is a safe row of the cut.* If `B.resolve n = some occ` then, unfolding `onCoordinates` and `resolveAt`, `decodeName index c n = some nm`, `atName (h.named) nm = some occ` and `W.coord occ` is defined. By the theory plan's T1 (names are `Nodup` by `hwf`) there is `r ∈ h.rows` with `r.name = nm`, `r.occ = occ`; by `hC.dom`, `occ ∈ h.safeOccs`, and since placements are `Nodup`, `r.safeRecord = true`. By `hR.rowAt`, `Wp.decl n = some d` with `viewRow d = r.row.toInfo`, and `d.Safe` because rows of safe records are safe.

*(b) A safe-record row named by a fixed spelling is supported.* If `r ∈ h.rows`, `r.safeRecord = true`, `r.name = sp ∈ fixedSpellings`, then `B.support sp = some r.occ`: `supportAt` is `atName` at a fixed spelling, T1 gives `r.occ`, and `W.coord r.occ` is defined by `hC.dom`. Conversely `B.support sp = some occ` gives such a row, as in (a).

- `declSound`: given `Wp.decl n = some d` and `B.resolve n = some occ`, (a) gives the row `r` with `viewRow d = r.row.toInfo`. `hS.rows hE r` is `RowReads` in `W.logical … r.cells [] .nil`. Move it to the check's cells and parameters with `rowReads_lift` (IB:8393 under the views; its two logical worlds need not share `ps` or flags) along the identity environment map and the table extension of the theory plan's T4′ (`hR.cellsLe`), with `hdecInj` trivial for the identity. The relation bridge turns `RowReads` of `r.row` into `RowReadsAsC` of `d`.
- `resolveSafe`: (a).
- `resolvesSafeFoot`: `hR.footIn` gives a safe-record row `r` named by the slot's name; `W.coord r.occ` is defined (`hC.dom`), so `B.resolve n = some r.occ` by T1.
- `spellingsAgree`, for `sp ∈ fixedSpellings`, by cases as the field is stated (MO:869-879). If `g.resolve sp = none` and `B.support sp = some occ`, (b) gives a safe-record row named `sp` and `hR.spellAll` contradicts `none`. If `g.resolve sp = some n` and `Wp.decl n = some d` with `d` safe: `hR.spellName` gives `decodeName … n = some sp`; `CFootprint.ofSpelling` and `hR.footIn` give a safe-record row `r` named `sp`; then `B.resolve n = some r.occ` (T1) and `B.support sp = some r.occ` by (b). If `d` is not safe and `B.support sp = some occ`: (b) gives a safe-record row `r` named `sp`, `hR.rowAt` at the slot `n` (which decodes to `sp`) makes `d` its row, which is safe, a contradiction. If `Wp.decl n = none` and `B.support sp = some occ`: (b) gives `r`, `hR.spellAll` gives a slot `n'` resolved by `g` for `sp`, so `n' = n` (`g.resolve` is a function), and `hR.rowAt` gives `Wp.decl n = some _`, a contradiction.
- `knownMatch`: `hR.known`.
- `nodesAgree`, `nodesAgreeInv`, `srcLevelsAgree`, `levelsAgree`: `hR.nodeEq`, `hR.srcLevel`, `hR.levelEval`.
- `ctorCoordKind`: (a) gives the row `r` with `r.occ = occ`; `hS.ctorKind` gives `r.row.kind = .ctor …`; `viewRow d = r.row.toInfo` gives `d.kind = .Constructor …`.
- `reservedBuiltins`, first four clauses (MO:890-905): each hypothesis `g.resolve sp = some n`, `Wp.decl n = some d`, `d.Safe` gives `B.support sp = some occ` by the safe case of `spellingsAgree` just proved; the matching clause of `hS.reserved c` is the conclusion verbatim. Fifth clause: `hStr`.
- `nativeSound`: `hNat`.
- `propProjMotiveOK`: `PropProjMotiveOKStable.to_propProjMotiveOK` (`layered/Layered/Check/FootprintRestrict.lean:429`) from `hS.propProj`.

No field uses anything about `Wp` beyond `hR`, `hNat`, `hStr`. In particular no field needs the physical world to contain only rows of the cut: later rows are unreachable from `K` and unresolved by `B`.

## What each check supplies

**Ordinary constant job** of record `q` with strict predecessor cut `h`, checked by a worker on forked terms `t₁` over the batch's environment snapshot `e₁` in the job's context `ctx`: `Wp := staticWorld t₁ e₁ ctx ctx.known`, `g := gOf ctx` (the map of `ctx.names`), `K := DeclInputNames Wp job.decl job.value`, cells those of `t₁` and of `e₁`'s name keys.
- `cellsLe`: every row of `h` was installed before `q`'s `declare`; cells only grow from an installation to the dispatch snapshot (no rollback intervenes: a rollback empties the queue), and the worker's fork extends the snapshot (`TermsExtend`, `src/LeapRefinement/EndStatement/Statement.lean:951`).
- `canon`: interning is injective (`NameTablesOK`).
- `nodeEq`, `srcLevel`, `levelEval`: the definition of `staticWorld` (`layered/Layered/Check/CheckSoundness.lean:247`) and `staticWorld_levels_eval` (EPS:8754).
- `rowAt`: the snapshot holds every row present at dispatch, hence every row of `h`, with equal content (`EnvSnapshotCellsEq`, `Statement.lean:1001`); `staticWorld_decl_eq_rows` (EPS:8712).
- `footIn`: three facts. The names in the job's type and body are rows installed before its own row (`check_dependencies` at install, `parse.rs:1327-1339`; `dep_ok`, `layered/Layered/Check/NdjsonDeps.lean:1293`), and on an unpoisoned input the rows installed before `q`'s row are exactly the rows of `h`. Every row of `h` names only rows of `h` (constants: strictly earlier rows; block and recursor metadata: rows of the same record). Every spelling `g` resolves is a row of `h` (next item). The footprint is the closure of these under `CRowEdge` (`layered/Layered/Nbe/CTermNames.lean:35`), so it stays inside the rows of `h` although `e₁` holds later rows.
- `spellName`, `spellAll`: the job's context is `Context::new(generation, names)` with `names[i]` the value of `Input::spelling(SPELLINGS[i])` immediately before the job's row was inserted (`parse.rs:1363-1364`; `parse/views.rs:797-801, 804-818`), which is the slot whose text is the spelling exactly when a visible row of that exact name is installed. This is a fact about the job as stored, to be kept in the reachable invariant for every queued or dispatched job; it is not a fact about `inp.context`.
- `known`: `Context::new` sets `known := Known::resolved(names)` (`synthetic.rs:86-89`; `knownOK_of_context_new`, EPS:338).

**Inline quotient or block check** inside the `declare` that queued record `q`, on the input before the call, in the live context: `Wp` is the static world at `Context::LIVE` of that input (the layered theorems then pass to their engine worlds themselves), `g` its map (`resolve` is the name map, `synthetic.rs:100-108`). The input is unpoisoned (`declare` returned `Ok`), so its catalogue is exactly the rows of `h` (the session invariant's `InputCoupled.catalogue`): `rowAt` and `footIn` hold with no dependency argument. A live context may resolve a spelling to an interned name with no row; `spellName` is conditional on a row for that reason. The quotient kinds need no world agreement at all in this plan (their evidence is syntactic); this instance is for the inductive milestone.

**Query**, after its opening flush on the drained input, in the live context, for the settled cut: as the inline case, the catalogue is exactly the cut's rows; `K` is the names of the query term and its locals.

## Evidence from the checks

**`ConstEvidence`.** Fix a coupled `W` at `h`. From the job's check, `check_validated_metalean_sound` (`layered/Layered/Check/ParseSoundness.lean:723`) gives `DeclMetaleanSound Wp g job.decl job.value job.theorem` (:552). Apply it to `Lc W hE h … job.decl.params hnd false false` with `agrees_of_ready`. It yields a reading `ty'` of `job.decl.ty` in the check's cells through `B`, its `ExprProjTeleOK`, `ty' : sort lv` with `lv = 0` for a theorem, uniqueness of readings up to conversion, and the same for the body. Then:
1. `job.decl.ty = sig.ty` and `job.decl.params = sig.params` (`Signature::into_decl`, `declaration.rs:167-189`).
2. From the check's cells down to `q.before`: `exprDenotes_shrink` and `exprProjTeleOK_shrink` (`layered/Layered/Check/ArenaShrink.lean:24, 66`) for the node cells, and for the table the theory plan's T4″: a reading through `W.chk index h c` of a tree that lies inside `q.before` (its node, level and key slots are occupied there: `DeclHandlesLive` of the `declare` event, `src/LeapRefinement/EndStatement/Calls.lean:589`, and child-before-parent order of the three arenas) is a reading through `W.chk index h q.before`.
3. From `chk` to `pub`: the theory plan's T5, T6.
4. Coherence at `q.before`: any other `pub` reading there goes to `chk` (T5), up to the check's cells (`reads_map` along T4′) and into the uniqueness clause of `DeclMetaleanSound`.

**`QueryEvidence`.** For a coupled `W` at the settled cut, `whnf_under_sound`, `infer_under_sound` (`layered/Layered/Check/QueryRead.lean:574, 775`) and `is_def_eq_under_sound` (`layered/Layered/Check/Query.lean:1239`) each conclude, for every `L` with `WorldAgreesC (engineWorld ck'.en) g K L`, `L.ps = params`, `L.unsafe_ = false`, the reading and typing statements of `QueryPost`'s matching arm with `L.nodes`, `L.B`. Instantiate `L := Lc W …` at the returned checker's cells with `agrees_of_ready` (query instance), and move the operand readings between `obs.before` and those cells as in steps 2 to 4. The antecedents of `QueryPost` (`SafeScopedExpr`, `PeelTeleDenotes`, `LocalTeleWF`) are stated on `pub` at `obs.before`; they go to `chk` by T5 and up by `reads_map`.

## Strings

`StringAt` is the fifth clause of `reservedBuiltins` in its conditional form: if the physical string schema holds of `Wp` (the predicate the changed `Derives.stringIO` takes as premise), then for every `ofL` with `litC … `String.ofList [] = some ofL` there are `strT`, `A` with `litC … `String [] = some strT` and `ofL : A → strT`. Proof from the theory plan's `string_canon`: the schema's ten slots are fixed spellings, so by `known`, `spellName` and `footIn` their safe physical rows are rows of `h`, with the same row views by `rowAt` and the same cells (the check reads `c`); that is the pure schema of the cut at `c`.

## Still open in this draft

- `footIn` for a constant job rests on a dependency-closure invariant of the journal's rows that is not yet stated as a predicate (the co-reviewer's strict-predecessor closure). It must cover names the kernel itself writes into rows (recursor rules, block metadata, quotient signatures).
- The relation bridge is used at two points (`RowReads` to `RowReadsAsC`; `cellsOf` to the concrete cell functions) and is the co-reviewer's.
