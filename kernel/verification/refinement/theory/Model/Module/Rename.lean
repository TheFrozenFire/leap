module

public import Model.Module.Cone

/-!
# Renaming algebra, Lemma M2 (`checks_rename`), and Lemma M3 (`rowsOf_rename`) (milestone 6a §2.4)

Composition of `Renaming`s (`Renaming.comp`, functoriality of `*.rename`, `RecStable.comp`,
`Hosts.comp`), **Lemma M2 (`checks_rename`)**, `inv_safe_reserved_prereqs` (discharging `hSafeRes`
from 1a's `Inv`), equivariance of `ReservedOK`, `HasCanonicalEqAt`, `canonicalQuotTypeAt`,
`RowsOfQuot`, the factored `blockRows_rename` lemma for 1c, and **Lemma M3 (`rowsOf_rename`)**.
-/

@[expose] public section

namespace Model

/-! ### Renaming composition and functoriality -/

/-- Composition of two `Renaming`s (`(ν.comp φ).f = ν.f ∘ φ.f`). -/
def Renaming.comp (ν φ : Renaming) : Renaming where
  f := ν.f ∘ φ.f
  inj := ν.inj.comp φ.inj
  fixed n hn := by
    change ν.f (φ.f n) = n
    rw [φ.fixed n hn, ν.fixed n hn]

/-- Proof idea: structural induction on `t`. -/
theorem Term.rename_comp (ν φ : Renaming) (t : Term) :
    (t.rename φ).rename ν = t.rename (ν.comp φ) := by
  sorry

theorem Rule.rename_comp (ν φ : Renaming) (rl : Rule) :
    (rl.rename φ).rename ν = rl.rename (ν.comp φ) := by
  sorry

/-- Proof idea: cases on `kd`, using `Term.rename_comp`, `Rule.rename_comp`, and `List.map_map`. -/
theorem Kind.rename_comp (ν φ : Renaming) (kd : Kind) :
    (kd.rename φ).rename ν = kd.rename (ν.comp φ) := by
  sorry

theorem Row.rename_comp (ν φ : Renaming) (r : Row) :
    (r.rename φ).rename ν = r.rename (ν.comp φ) := by
  sorry

theorem Signature.rename_comp (ν φ : Renaming) (s : Signature) :
    (s.rename φ).rename ν = s.rename (ν.comp φ) := by
  sorry

theorem CtorDecl.rename_comp (ν φ : Renaming) (c : CtorDecl) :
    (c.rename φ).rename ν = c.rename (ν.comp φ) := by
  sorry

theorem IndDecl.rename_comp (ν φ : Renaming) (i : IndDecl) :
    (i.rename φ).rename ν = i.rename (ν.comp φ) := by
  sorry

theorem MutualDef.rename_comp (ν φ : Renaming) (m : MutualDef) :
    (m.rename φ).rename ν = m.rename (ν.comp φ) := by
  sorry

/-- Proof idea: cases on `d`, using the `rename_comp` lemmas above and `List.map_map`. -/
theorem Decl.rename_comp (ν φ : Renaming) (d : Decl) :
    (d.rename φ).rename ν = d.rename (ν.comp φ) := by
  sorry

/-- `RecStable` composes along `Renaming.comp` (§2.4).
Proof idea: a recursor row `r ∈ rs` with `r.name = .str base s` has `(r.rename φ).name = .str (φ.f base) s`
by `hφ`, and `r.rename φ` is a recursor row in `rs.map (·.rename φ)`, so `hν` gives
`ν.f (φ.f r.name) = .str (ν.f (φ.f base)) s`. -/
theorem RecStable.comp {ν φ : Renaming} {rs : List Row}
    (hφ : RecStable φ rs) (hν : RecStable ν (rs.map (·.rename φ))) :
    RecStable (ν.comp φ) rs := by
  sorry

/-- `Hosts` pulls back along a renaming `φ` when `C.map (·.rename φ) ⊆ C'`.
Proof idea: for `r ∈ C`, `hsub r hr` puts `r.rename φ ∈ C'`, `hν` puts `(r.rename φ).rename ν ∈ P.rows`,
and `Row.rename_comp` rewrites it to `r.rename (ν.comp φ)`. -/
theorem Hosts.comp {P : Pred} {ν φ : Renaming} {C C' : List Row}
    (hν : Hosts P ν C') (hsub : ∀ r ∈ C, r.rename φ ∈ C') :
    Hosts P (ν.comp φ) C := by
  sorry

/-! ### Lemma M2 (`checks_rename`, §2.4) -/

/-- **Lemma M2 (`checks_rename`).** Host-parametric `Checks` is preserved under any recursor-stable
`Renaming` `φ` sending the declaration's cone into the target cone.
Proof idea: given `(P, ν)` with `Hosts P ν (cone sp before' ...)` and
`RecStable ν (rs.map (·.rename φ))`, apply `hchk` at `(P, ν.comp φ)` using `Hosts.comp` and
`RecStable.comp`, then rewrite with `Decl.rename_comp` and `Row.rename_comp` (note `List.map_map`). -/
theorem checks_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hchk : Checks sp before d rs)
    (hrec : RecStable φ rs)
    (hcone : ∀ r ∈ cone sp before d rs,
      r.rename φ ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ))) :
    Checks sp before' (d.rename φ) (rs.map (·.rename φ)) := by
  sorry

/-! ### Reserved-name safety and equivariance lemmas for Lemma M3 -/

/-- The six reserved prerequisite names checked by `ReservedOK` on the four reserved axioms
(`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`, `Model/Reserved.lean:150-170`). -/
def reservedPrereqNames : List Name :=
  [`Iff, `Eq, `Nonempty, `Quot, `Quot.mk, `True]

/-- Every row in a reachable 1a state (`Inv k`) with a name in `reservedPrereqNames` is safe
(`unsafeFlag = false ∧ partialFlag = false`). Discharges `hSafeRes` of `rowsOf_rename` from `Inv`.
Proof idea: find the entry `e` containing `r`; by `h.rows`, `RowsOf (k.entries.take i) e.decl e.rows`
holds, and every arm of `RowsOf` gives `ReservedOK _ r`, whose arms for the six names all demand
`r.unsafeFlag = false ∧ r.partialFlag = false`. -/
theorem inv_safe_reserved_prereqs {k : K} (h : Inv k) :
    ∀ r ∈ allRows k.entries, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false := by
  sorry

/-- Every reserved name validated by `ReservedOK` belongs to `fixedNames`.
Proof idea: direct membership check on the 23 names in `fixedNames`. -/
theorem isReservedName_mem_fixedNames {n : Name} (h : isReservedName n = true) :
    n ∈ fixedNames := by
  sorry

/-- `expectedType n ps` is fixed by every `Renaming` (all constants in it lie in `fixedNames`).
Proof idea: case split on `n` and `ps`, applying `φ.fixed` to each constant name. -/
theorem expectedType_rename (φ : Renaming) (n : Name) (ps : List Name) :
    (expectedType n ps).rename φ = expectedType n ps := by
  sorry

/-- `ReservedOK` is preserved by `Renaming` whenever the four reserved axioms' prerequisite rows
(when present in `before`) are safe and therefore mapped into `logical before'` via `cone`.
Proof idea: by `φ.inj` and `isReservedName_mem_fixedNames`, `φ.f r.name = r₀` for any reserved
name `r₀` iff `r.name = r₀`. On each of the 23 arms, `φ.fixed` and `expectedType_rename` preserve
kind/type; on the four axiom arms (`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`),
every prerequisite name appears in `r.type.mentions`, so `hSafeRes` puts its row in `logical before`,
hence in `cone`, hence its `φ`-image (with unchanged name via `φ.fixed`) is in `logical before' ⊆ allRows before'`. -/
theorem reservedOK_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming} {r : Row}
    (hr : r ∈ rs)
    (hres : ReservedOK (allRows before) r)
    (hmentions : ∀ n ∈ r.type.mentions, n ∈ d.mentions)
    (hSafeRes : ∀ r₀ ∈ allRows before, r₀.name ∈ reservedPrereqNames →
      r₀.unsafeFlag = false ∧ r₀.partialFlag = false)
    (hcone : ∀ r₀ ∈ cone sp before d rs, r₀.rename φ ∈ logical before') :
    ReservedOK (allRows before') (r.rename φ) := by
  sorry

/-! ### Equivariance of `HasCanonicalEqAt` and `RowsOfQuot` -/

theorem expectedEqType_rename (φ : Renaming) (eqName : Name) (ps : List Name) :
    (expectedEqType eqName ps).rename φ = expectedEqType (φ.f eqName) ps := by
  sorry

theorem expectedEqReflType_rename (φ : Renaming) (eqName : Name) (ps : List Name) :
    (expectedEqReflType eqName ps).rename φ = expectedEqReflType (φ.f eqName) ps := by
  sorry

/-- `HasCanonicalEqAt` transfers along `φ` whenever `rEq` and `rRefl` lie in the cone.
Proof idea: `rEq` and `rRefl` rename to `rEq.rename φ` and `rRefl.rename φ` in `logical before'`,
using `expectedEqType_rename` and `expectedEqReflType_rename`. -/
theorem hasCanonicalEqAt_rename {eqName : Name} {rows rows' : List Row} {φ : Renaming}
    (heq : HasCanonicalEqAt eqName rows)
    (hmem : ∀ r ∈ rows, (r.name = eqName ∨ ∃ rEq ∈ rows, rEq.name = eqName ∧ r.name ∈ rEq.refs) →
      r.rename φ ∈ rows') :
    HasCanonicalEqAt (φ.f eqName) rows' := by
  sorry

/-- `canonicalQuotTypeAt` is equivariant under `Renaming`.
Proof idea: case split on `qk` and `ps`. -/
theorem canonicalQuotTypeAt_rename (φ : Renaming) (qk : QuotKind) (fam mkName eqName : Name)
    (ps : List Name) :
    (canonicalQuotTypeAt qk fam mkName eqName ps).rename φ =
      canonicalQuotTypeAt qk (φ.f fam) (φ.f mkName) (φ.f eqName) ps := by
  sorry

/-- Quotient arm of Lemma M3 (`rowsOf_rename`).
Proof idea: witness `φ.f fam`, `φ.f mkName`, `φ.f eqName`. `eqName` and `fam` lie in
`r.kind.refs ⊆ seed`, so `rEq`, `rRefl` (via `cone_closed_refs`), and `rQ` are in `cone`; for
`qk = .ind`, `mkName` occurs in `canonicalQuotTypeAt .ind`, so `rMk` is in `cone` as well.
Per-family uniqueness in `before'` is `hquot`; `ReservedOK` uses `reservedOK_rename`. -/
theorem rowsOfQuot_rename {sp : List Name} {before before' : List Entry}
    {sig : Signature} {qk : QuotKind} {rs : List Row} {φ : Renaming}
    (hrows : RowsOfQuot before sig qk rs)
    (hcone : ∀ r ∈ cone sp before (.quotient sig qk) rs, r.rename φ ∈ logical before')
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name))
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk (φ.f fam) eq') :
    RowsOfQuot before' (sig.rename φ) qk (rs.map (·.rename φ)) := by
  sorry

/-! ### Factored inductive arm (`blockRows_rename`) and Lemma M3 (`rowsOf_rename`) -/

/-- Exact freshness condition matching 1c's `BlockFresh` (`Model/Inductive/Layout.lean:28-33`). -/
def BlockFreshAt (rows₀ : List Row) (flagged : List Name) (rs : List Row) : Prop :=
  (rs.map (·.name)).Nodup ∧
  ∀ r ∈ rs, r.name ≠ .anonymous ∧
    r.name ∉ rows₀.map (·.name) ∧
    r.name ∉ flagged ∧
    ¬ IsGeneratedRecName rows₀ r.name

/-- Bridge from `FreshName` on every renamed row to `BlockFreshAt`.
Proof idea: identical to 1c's `blockFresh_of_freshName`, plus `φ.inj` for `Nodup`. -/
theorem blockFreshAt_of_freshName {before' : List Entry} {rs : List Row} {φ : Renaming}
    (hnd : (rs.map (·.name)).Nodup)
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name)) :
    BlockFreshAt (logical before') (flaggedNames before') (rs.map (·.rename φ)) := by
  sorry

/-- Renamed block declaration (`Decl.rename` on `.inductive`). -/
def BlockDecl.rename (φ : Renaming) (b : BlockDecl) : BlockDecl :=
  ⟨b.params, b.types.map (·.rename φ)⟩

/-- Inductive arm of Lemma M3 (`rowsOf_rename`), factored cleanly so `Model/Inductive.lean` stays
untouched while 1c is in flight.
NOTE (1c merge open item, per Fable & Astra): against `origin/kernel-metatheory`'s stub
`BlockRows := False`, this proof is `False.elim`. When 1c merges, replacing the stub proof requires
generalizing 1c's `blockLayoutPos_hosts` (`origin/model-m1c` `Model/Inductive/Hosts.lean:5748`) from
a `Pred` host `P.rows` to an arbitrary row list `rows' : List Row` (covering unchecked entries),
from which `BlockRows` equivariance follows directly using `hcone`, `hrec`, and `hfresh`. -/
theorem blockRows_rename {sp : List Name} {before before' : List Entry}
    {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) (flaggedNames before) b rs)
    (hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hfresh : BlockFreshAt (logical before') (flaggedNames before') (rs.map (·.rename φ))) :
    BlockRows (logical before') (flaggedNames before') (b.rename φ) (rs.map (·.rename φ)) := by
  sorry

/-- **Lemma M3 (`rowsOf_rename`, §2.4).** `RowsOf` is preserved under a recursor-stable `Renaming`
`φ` sending the cone into `logical before'`, given freshness of renamed row names in `before'`,
safety of reserved prerequisite rows in `before` (discharged from `Inv` via
`inv_safe_reserved_prereqs`), and receiver per-family quotient uniqueness.
Proof idea: case split on `d`:
- Safe/flagged single constants and mutual defs: `reservedOK_rename`, `φ.inj` on `Nodup`, `hfresh`.
- Quotient: `rowsOfQuot_rename`.
- Inductive: `blockRows_rename` (using `blockFreshAt_of_freshName`; note `(rs.map (·.name)).Nodup`
  follows from `BlockRows` once 1c lands, and vacuously from the trunk stub). -/
theorem rowsOf_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hrows : RowsOf before d rs)
    (hcone : ∀ r ∈ cone sp before d rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hnd : (rs.map (·.name)).Nodup)
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name))
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk (φ.f fam) eq') :
    RowsOf before' (d.rename φ) (rs.map (·.rename φ)) := by
  sorry

end Model
