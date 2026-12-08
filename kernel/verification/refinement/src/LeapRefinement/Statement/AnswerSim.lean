module

public import LeapRefinement.Statement.TraceSim

/-!
# Bridging `Model.Answers` and `RowReadsT` to `QueryAnswerHolds` / `InspectAnswerHolds` (`stateful-layer-end.md` §2.4)

Covers both halves of the split clause 3 and assembles the pure M5 trace theorem:
- **Queries (`inferUnder`, `whnfUnder`, `defEqUnder`) at their own post-state `j + 1`:**
  direct instantiation of `Model.Answers` at the flushed state's `Pred` (`P.rows = logical es`),
  using `reads_iff_model` and `typedReads_iff_model`.
- **Row inspections (`getDecl`) at any later `i > j` with `NoRollbackBetween tr iid (j + 1) i`:**
  projects `P_i.denotes.reads` (`RowReadsT`) + `blockRows_orientedRuleRhs` (factored 1c arm) to
  `RowMatchesE`, and uses row-name uniqueness across `allRows es` to certify `unsafeFlag ∨ partialFlag`
  for settled flagged declarations.
- **`kernel_sound_of_trace_sim`:** combines `trace_sim_core` with clauses 3a, 3b, 4, and stability.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv Step RowsOf BlockDecl BlockRows
  Query QueryAnswer Answers logical allRows flaggedNames checkedPrefix)

/-! ### Query-telescope bridges between `Model` and `Statement` -/

/-- `Statement.PeelTeleReads` agrees with `Model.PeelTeleReads` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `reads_iff_model`. -/
theorem peelTeleReads_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {bs : List (Term ⊕ (Term × Term))} {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} :
    PeelTeleReads P.E (Roles.ofModel P.ρ) ps bs Ξ ↔ Model.PeelTeleReads P ps hnd bs Ξ := by
  sorry

/-- `Statement.LocalTeleWF` agrees with `Model.LocalTeleWF`.
Proof idea: structural induction on `Ξ`. -/
theorem localTeleWF_iff_model {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {Ξ : LocalTele ζ ℓ n m} :
    LocalTeleWF E Ξ ↔ Model.LocalTeleWF E Ξ := by
  sorry

/-- `Statement.ReturnedDomainsMatch` agrees with `Model.ReturnedDomainsMatch` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `typedReads_iff_model`. -/
theorem returnedDomainsMatch_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} {doms : List Term} :
    ReturnedDomainsMatch P.E (Roles.ofModel P.ρ) ps Ξ doms ↔
      Model.ReturnedDomainsMatch P ps hnd Ξ doms := by
  sorry

/-! ### Queries at their own post-state (`j + 1`) from `Model.Answers` -/

/-- `Model.Answers es (.infer ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, and `TypedReads` via the `*_iff_model` lemmas. -/
theorem queryAnswerHolds_infer_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.infer ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.inferUnder iid rawPs e n, .Ok res⟩ := by
  sorry

/-- `Model.Answers es (.whnf ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_whnf_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.whnf ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.whnfUnder iid rawPs e n, .Ok res⟩ := by
  sorry

/-- `Model.Answers es (.defEq ps aTree bTree n) (.flag true)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_defEq_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {a b : U32} {n : Usize}
    {ps : List Name} {aTree bTree : Term}
    (hps : rawPs.mapM m.name = some ps) (ha : m.term a = some aTree)
    (hb : m.term b = some bTree)
    (hAns : Answers es (.defEq ps aTree bTree n.val) (.flag true)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.defEqUnder iid rawPs a b n, .Ok true⟩ := by
  sorry

/-- For any transcript event `ev` simulated by `ModelEventSim`, `QueryAnswerHolds` holds at the
post-state's `Pred` `(chain (j + 1) ev.input)[m]`.
Proof idea: non-query / error events are `True`; `Ok` query events step via `Step.query`, so
`k (j + 1) ev.input = (k j ev.input).flushed`, `m = (k (j + 1) ev.input).entries.length`,
`P.rows = logical (k (j + 1) ev.input).entries`, and the three `queryAnswerHolds_*_of_model`
lemmas apply directly. -/
theorem queryAnswerHolds_of_modelEventSim {ms : Nat → InputId → Meaning} {iid : InputId} {j : Nat}
    {ev : Event} {k k' : K} {tids tids' : List TokenId} {st st' : AcceptedState}
    {chain' : List Pred}
    (hinput : ev.input = iid)
    (hsim : ModelEventSim ms iid j ev k k' tids tids')
    (hst' : st' = stepAccepted ms iid j ev st)
    (hchain : PredChain k'.entries chain')
    (hsync : AcceptedSync k' tids' st') :
    let m := settledCount st'.decls
    let hm : m < chain'.length := by
      have h1 := hsync.settledLeChecked
      have h2 := hchain.lenEq
      omega
    QueryAnswerHolds (chain'[m]'hm).E (Roles.ofModel (chain'[m]'hm).ρ) (ms (j + 1) iid) ev := by
  sorry

/-! ### Row inspections (`getDecl`) at any later `i` via `RowReadsT` -/

/-- Every row installed for a flagged declaration (`Decl.safe d = false`) carries
`unsafeFlag = true ∨ partialFlag = true`.
Proof idea: case split on `d` in `RowsOf`; safe arms contradict `hflag`, single/mutual flagged
arms set `unsafeFlag` or `partialFlag`, and unsafe inductive blocks use `BlockRows.flagged_rows`. -/
theorem flagged_row_of_rowsOf {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) (hflag : Decl.safe d = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true := by
  sorry

/-- Without a rollback on `iid` between `i₀` and `i`, every row in `allRows (k i₀ iid).entries`
remains in `allRows (k i iid).entries`.
Proof idea: induction on `i - i₀`; every non-rollback `Model.Step` either keeps `entries` with
identical `(decl, rows)` (`flushed`, `refused*`, `checkpoint`, `commit`, `declareIdentical`,
`other`) or appends an entry (`declareNow`, `declareDeferred`). -/
theorem allRows_subset_of_noRollback {tr : Transcript} {ms : Nat → InputId → Meaning}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {i₀ i : Nat} {iid : InputId} (hle : i₀ ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid i₀ i) :
    ∀ r ∈ allRows (k i₀ iid).entries, r ∈ allRows (k i iid).entries := by
  sorry

/-- Factored 1c obligation for `getDecl` on a type-former row: in an invariant state `es` with
`P.rows = logical es` and `Realizes`, every safe `.former` row installed by `BlockRows` reports
`nst = ι.nnested` and lists the block's type-former names `all` in sort order.
Proof idea: currently `False.elim hrows`; after 1c merge, `BlockLayoutPos` populates `nst` from
`ι.nnested` and `all := b.types.map (·.sig.name)`, matching `BlockOK` from `hreal.kinds`. -/
theorem blockRows_former_extra {es : List Entry} {i : Nat} {e : Entry} {b : BlockDecl}
    {P : Pred} (hP : P.rows = logical es)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    (he : es[i]? = some e) (hd : e.decl = .inductive b.params b.types)
    (hrows : BlockRows (logical (es.take i)) (flaggedNames (es.take i)) b e.rows)
    {row : Row} (hmem : row ∈ e.rows) (hsafe : row.unsafeFlag = false ∧ row.partialFlag = false)
    {np ni : Nat} {ctors : List Name} {rec refl : Bool} {nst : Nat} {all : List Name}
    {res idx : ULevel}
    (hk : row.kind = .former np ni ctors rec refl nst all res idx)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hrc : (Roles.ofModel P.ρ).coord row.name = some (.ind η s)) :
    nst = ι.nnested ∧
    ∃ ha : all.length = ι.nsorts,
      ∀ s' : Fin all.length, (Roles.ofModel P.ρ).coord all[s'] = some (.ind η (s'.cast ha)) := by
  sorry

/-- Factored 1c obligation for `getDecl` on a recursor row: in an invariant state `es` with
`P.rows = logical es`, every safe recursor row installed by `BlockRows` has `rules.length = ι.allNctors idx`,
lists each constructor's rule in constructor order `c.cast hr`, and satisfies `OrientedRuleRhs`.
Proof idea: currently `False.elim hrows`; after 1c merge, `BlockLayoutPos`'s `GenerateViews` emits
one rule per constructor in `c` order with the exact pre-conversion λ-binder + minor-app spine. -/
theorem blockRows_recursor_rules_ordered {es : List Entry} {i : Nat} {e : Entry} {b : BlockDecl}
    {P : Pred} (hP : P.rows = logical es) (he : es[i]? = some e)
    (hd : e.decl = .inductive b.params b.types)
    (hrows : BlockRows (logical (es.take i)) (flaggedNames (es.take i)) b e.rows)
    {row : Row} (hmem : row ∈ e.rows) (hsafe : row.unsafeFlag = false ∧ row.partialFlag = false)
    {np ni nMot nMin : Nat} {rules : List Model.Rule} {kf : Bool} {ind : Name}
    (hk : row.kind = .recursor np ni nMot nMin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx}
    {decor : IndBlockDecor P.E η}
    (hrc : (Roles.ofModel P.ρ).coord row.name = some (.recr η idx))
    (hdec : (Roles.ofModel P.ρ).indDecor η = some decor) :
    ∃ hr : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hr
        rule.nfields = ι.allCtorArity idx c' ∧
        (match hidx : idx with
         | .inl s => (Roles.ofModel P.ρ).coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             (Roles.ofModel P.ρ).coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        OrientedRuleRhs (Roles.ofModel P.ρ) η decor row.params idx c' rule.rhs := by
  sorry

/-- Every row `row ∈ P.rows` of a `Pred` denoting an invariant history `es` and realizing
`es.map (·.decl)` matches `(P.E, P.ρ)` via `RowMatchesE`.
Proof idea:
- `P.denotes.safe` gives `unsafeFlag = false ∧ partialFlag = false`;
- `P.denotes.reads` gives `RowReadsT P.E P.ρ row`, upgraded to `TypedReads` via `Reads.coherent P.wf`;
- `.axiom`/`.definition`/`.opaque` get `rc = .const ...` from `hreal.kinds` on the owning entry in `es`
  (via `Inv.rows` + `allRows_names_nodup`);
- `.former` gets `nst = ι.nnested` and `all[s']` from `blockRows_former_extra`;
- `.ctor` gets `row.params.length = ι.nlevels` from `RowReadsT`'s `hHeadTy` at `ownLevels`;
- `.recursor` gets `E[.nil] ⊢ A ≡ (recrHeadSpecWithPerm ...).type : .sort u` from `hHeadTy` +
  `Defeq.uniqTy`, and rule ordering + `OrientedRuleRhs` from `blockRows_recursor_rules_ordered`;
- `.quotient` gets `rc = quotRole η qk` directly from `RowReadsT`. -/
theorem rowMatchesE_of_pred {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {P : Pred} (hP : P.rows = logical es)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {row : Row} (hmem : row ∈ P.rows)
    {rc : RoleCoord (ζ := P.ζ)} (hrc : (Roles.ofModel P.ρ).coord row.name = some rc) :
    RowMatchesE P.E (Roles.ofModel P.ρ) row rc := by
  sorry

/-- `InspectAnswerHolds` for a `getDecl` event returning `rawRow` decoded to `row ∈ allRows es`,
evaluated at any `P` denoting and realizing a prefix `es.take mIdx`.
Proof idea:
- If `P.ρ.coord row.name = some rc`, `P.denotes.dom` puts some `row' ∈ P.rows = logical (es.take mIdx)`
  with `row'.name = row.name`; `allRows_names_nodup h` forces `row = row'`, so
  `rowMatchesE_of_pred` (on `es.take mIdx` with `hreal`) discharges `RowMatchesE`.
- If `row.name ∈ Decl.primaryNames d` for some flagged `d ∈ ds`, `primaryNames_subset_rowsOf` gives
  `row' ∈ e.rows` with `row'.name = row.name`; `allRows_names_nodup h` forces `row = row'`,
  and `flagged_row_of_rowsOf` discharges `row.unsafeFlag = true ∨ row.partialFlag = true`. -/
theorem inspectAnswerHolds_getDecl_of_model {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {mIdx : Nat} {P : Pred} (hP : P.rows = logical (es.take mIdx))
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)))
    {m : Meaning} {iid : InputId} {rawName : U32} {rawRow : Kernel.env.Decl}
    {nm : Name} {row : Row}
    (hnm : m.name rawName = some nm) (hread : m.readRow rawRow = some row)
    (hnameEq : row.name = nm) (hin : row ∈ allRows es) :
    InspectAnswerHolds P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)) m
      ⟨.inspect iid (.getDecl rawName), .Ok rawRow⟩ := by
  sorry

/-! ### Top-level pure M5 trace assembly -/

/-- Pure M5 assembly: given a per-event model simulation (`ModelEventSim`) from `K.init` for a
transcript `tr` and handle meanings `ms`, constructs `envAt` satisfying all of `kernel_sound`'s
per-trace clauses (EnvWF, Realizes, clause 3a `InspectAnswerHolds`, clause 3b `QueryAnswerHolds`,
clause 4 per-part `Consistent`, and no-rollback `EnvExtends`).
Proof idea: build `chain` via `trace_sim_core` and define `envAt i hi iid` from
`(chain i iid)[settledCount (acceptedState (tr.take i) ms iid).decls]`:
- `EnvWF`, `Realizes`, clause 4, and stability follow directly as in `envAt_of_trace_sim`;
- clause 3a follows from `ModelEventSim`'s `getDecl` arm, `allRows_subset_of_noRollback`, and
  `inspectAnswerHolds_getDecl_of_model`;
- clause 3b follows from `queryAnswerHolds_of_modelEventSim`. -/
theorem kernel_sound_of_trace_sim (tr : Transcript) (ms : Nat → InputId → Meaning)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
      (∀ i (hi : i ≤ tr.length) iid,
        let E := (envAt i hi iid).2.1
        let ρ := (envAt i hi iid).2.2
        EnvWF E ∧
        Realizes E ρ (accepted (tr.take i) ms iid) ∧
        (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
          InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
        (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
          DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
          ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
            EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
      (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
        QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
          (ms (j + 1) ev.input) ev) ∧
      (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
        i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
        EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
          (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  sorry

end Leap.Statement
