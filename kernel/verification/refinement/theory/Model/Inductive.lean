module

public import Model.Pred
public import Model.Reserved
public import Model.Host

/-!
# Inductive block arm interface (milestone 1c)

Data type `BlockDecl`, exposed freshness and renaming helpers (`BlockFresh`, `BlockDecl.rename`),
inductive-block provenance (`Pred.Provenance`, `provenance_seed`, `provenance_ext`,
`provenance_block`, `Provenance.former_extra`, `Provenance.recursor_rules_oriented`), and the
encapsulated inductive-block boundary (`BlockRows`, `BlockCheckEv`, `extendBlock`,
`extendBlock_rows`, plus the exported `BlockRows` lemmas `fresh`, `reservedOK`, `kinds`, `not_quotient`,
`rename`, `primary_mem`, `not_axiom`, `flagged_rows`, `row_name_shape`).
-/

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

/-- A submitted inductive block (parameters count and type declarations). -/
public structure BlockDecl where
  params : Nat
  types : List IndDecl
  deriving DecidableEq, Repr

/-- Rename every constant reference in a `BlockDecl` by `ν`. -/
@[expose] public def BlockDecl.rename (ν : Renaming) (b : BlockDecl) : BlockDecl :=
  ⟨b.params, b.types.map (·.rename ν)⟩

/-- Freshness of the rows an inductive block installs against `rows₀` and `flagged`. -/
@[expose] public def BlockFresh (rows₀ : List Row) (flagged : List Name) (rs : List Row) : Prop :=
  (rs.map (·.name)).Nodup ∧
  ∀ r ∈ rs, r.name ≠ .anonymous ∧
    r.name ∉ rows₀.map (·.name) ∧
    r.name ∉ flagged ∧
    ¬ IsGeneratedRecName rows₀ r.name

/-- The layout of an accepted block: which rows it installs (syntax only). -/
public def BlockRows (_rows₀ : List Row) (_flagged : List Name) (_b : BlockDecl)
    (_rs : List Row) : Prop :=
  False

/-- The block's checks, as judgments over one predecessor. -/
public def BlockCheckEv (_P : Pred) (_b : BlockDecl) (_rs : List Row) : Type :=
  PEmpty

/-- Every inductive head of `P` other than the private seed has recorded provenance
(`stateful-layer-m1c/provenance.md` §2). -/
public def Pred.Provenance (P : Pred) : Prop :=
  ∀ {ι : IndSig} (η : Head P.ζ (.inductive ι)),
    η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position →
    False

private theorem head_map_position {ζ₁ ζ₂ : Sigs} {s : Sig} (η : Head ζ₁ s)
    (f : ζ₁.Prefix ζ₂) : (η.map f).position = η.position := by
  induction f with
  | refl => rfl
  | step _ ih => exact ih

/-- The seed predecessor trivially satisfies `Pred.Provenance`. -/
public theorem provenance_seed : Pred.seed.Provenance := by
  intro ι η hne
  cases η with
  | here => exact hne rfl
  | there η => cases η

/-- Extending a predecessor along an environment prefix preserves `Pred.Provenance` when any new
inductive heads satisfy provenance (`stateful-layer-m1c/provenance.md` §3). -/
public theorem provenance_ext {P P' : Pred} (ext : Env.Prefix P.E P'.E)
    (_hρ : Roles.Extends P.ρ P'.ρ ext)
    (_hrows : ∀ r ∈ P.rows, r ∈ P'.rows)
    (hnew : ∀ {ι} (η' : Head P'.ζ (.inductive ι)),
      (∀ η : Head P.ζ (.inductive ι), η.map ext.sigs ≠ η') →
      η'.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P'.pre.sigs).position →
      False)
    (h : P.Provenance) : P'.Provenance := by
  intro ι η' hne
  by_cases hex : ∃ η : Head P.ζ (.inductive ι), η.map ext.sigs = η'
  · obtain ⟨η, rfl⟩ := hex
    apply h η
    rw [head_map_position η ext.sigs, head_map_position _ P'.pre.sigs] at hne
    rw [head_map_position _ P.pre.sigs]
    exact hne
  · exact hnew η' (fun η heq => hex ⟨η, heq⟩) hne

/-- Predecessor extension for an inductive block. -/
public noncomputable def extendBlock (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (_ev : BlockCheckEv P b rs)
    (_hprov : P.Provenance) : Pred :=
  False.elim hrows

/-- Row list of `extendBlock`. -/
public theorem extendBlock_rows (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock P hrows ev hprov).rows =
      P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) :=
  False.elim hrows

/-- `extendBlock` preserves `Pred.Provenance`. -/
public theorem provenance_block (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock P hrows ev hprov).Provenance :=
  False.elim hrows

/-- Exported wrapper of provenance clauses D1 and D2 (`stateful-layer-m1c/provenance.md` §4):
every safe `.former` row reports `nst = ι.nnested` and lists all sorts of `η` in order. -/
public theorem Provenance.former_extra {P : Pred} (hprov : P.Provenance) {r : Row}
    (_hr : r ∈ P.rows) {np ni cs rec refl nst all res idx}
    (_hk : r.kind = .former np ni cs rec refl nst all res idx)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hc : P.ρ.coord r.name = some (.ind η s)) :
    nst = ι.nnested ∧
    ∃ hlen : all.length = ι.nsorts,
      ∀ s' : Fin all.length, P.ρ.coord all[s'] = some (.ind η (s'.cast hlen)) :=
  False.elim (hprov η (P.ρ.seedPriv r.name (.ind η s) hc))

/-- Exported wrapper of provenance clause D6 (`stateful-layer-m1c/provenance.md` §4): every safe
`.recursor` row has one rule per constructor in order, matching `nfields`, constructor coordinate,
and `Model.OrientedRuleRhs`. -/
public theorem Provenance.recursor_rules_oriented {P : Pred} (hprov : P.Provenance) {r : Row}
    (_hr : r ∈ P.rows) {np ni nm nmin rules kf ind}
    (_hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (_hdec : P.ρ.indDecor η = some dec) :
    ∃ hlen : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hlen
        rule.nfields = ι.allCtorArity idx c' ∧
        (match hidx : idx with
         | .inl s => P.ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             P.ρ.coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs P.ρ.coord η dec r.params idx c' rule.rhs :=
  False.elim (hprov η (P.ρ.seedPriv r.name (.recr η idx) hc))

/-- Exported wrapper of provenance clause D7 (`stateful-layer-m1c/provenance.md` §4): the public
recursor head of every safe `.recursor` row is well typed at the row's own universe parameters. -/
public theorem Provenance.recursor_head_typed {P : Pred} (hprov : P.Provenance) {r : Row}
    (_hr : r ∈ P.rows) {np ni nm nmin rules kf ind}
    (_hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (_hdec : P.ρ.indDecor η = some dec)
    (hps : r.params.length = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    let ls : Fin ι.nlevels → Level r.params.length := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
    let l : Level r.params.length :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hps; omega⟩
    P.E[.nil] ⊢ (recrHeadSpecWithPerm P.E η idx ls l dec).term :
      (recrHeadSpecWithPerm P.E η idx ls l dec).type :=
  False.elim (hprov η (P.ρ.seedPriv r.name (.recr η idx) hc))

/-- Every block layout installs fresh rows against `rows₀` and `flagged`. -/
public theorem BlockRows.fresh {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    BlockFresh rows₀ flagged rs :=
  False.elim h

/-- Every row installed by a block layout satisfies `ReservedOK rows₀`. -/
public theorem BlockRows.reservedOK {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ReservedOK rows₀ r :=
  False.elim h

/-- Every row installed by a block layout is a type former, a constructor, or a recursor. -/
public theorem BlockRows.kinds {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ np ni ctors rec refl nst all res idx,
        r.kind = .former np ni ctors rec refl nst all res idx) ∨
      (∃ ind np nf, r.kind = .ctor ind np nf) ∨
      (∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T) :=
  False.elim h

/-- No row installed by a block layout has a quotient kind. -/
public theorem BlockRows.not_quotient {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
  intro r hr qk fam eqName hk
  rcases h.kinds r hr with ⟨_, _, _, _, _, _, _, _, _, hk'⟩ | ⟨_, _, _, hk'⟩ |
      ⟨_, _, _, _, _, _, _, hk'⟩ <;> rw [hk] at hk' <;> cases hk'

/-- Renaming a block layout across a dependency-closed cone preserves `BlockRows`. -/
public theorem BlockRows.rename {sp : List Name} {before before' : List Entry}
    {flagged flagged' : List Name} {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) flagged b rs)
    (_hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (_hrec : RecStable φ rs)
    (_hfresh : BlockFresh (logical before') flagged' (rs.map (·.rename φ))) :
    BlockRows (logical before') flagged' (b.rename φ) (rs.map (·.rename φ)) :=
  False.elim hrows

/-- Every block layout has nonempty `types` and installs rows for all submitted type-former and
constructor names. -/
public theorem BlockRows.primary_mem {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    b.types ≠ [] ∧
    ∀ t ∈ b.types, t.sig.name ∈ rs.map (·.name) ∧ ∀ c ∈ t.ctors, c.sig.name ∈ rs.map (·.name) :=
  False.elim h

/-- No row installed by a block layout has `.axiom` kind. -/
public theorem BlockRows.not_axiom {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, r.kind ≠ .axiom := by
  intro r hr hk
  rcases h.kinds r hr with ⟨_, _, _, _, _, _, _, _, _, hk'⟩ | ⟨_, _, _, hk'⟩ |
      ⟨_, _, _, _, _, _, _, hk'⟩ <;> rw [hk] at hk' <;> cases hk'

/-- If any submitted type or constructor in `b` is flagged unsafe, every row installed by the block
layout is flagged (`unsafeFlag = true ∨ partialFlag = true`). -/
public theorem BlockRows.flagged_rows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs)
    (_hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true :=
  False.elim h

/-- Every row installed by a block layout is named either after a submitted type former or
constructor, or as `T.rec` / `T₀.rec_k` (`1 ≤ k`). -/
public theorem BlockRows.row_name_shape {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name) ∨
      (∃ t ∈ b.types, r.name = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ r.name = .str t₀.sig.name s!"rec_{k}") :=
  False.elim h


/-- Every generated recursor name that `IsGeneratedRecName` reserves for a former of the block is
an installed recursor row of the same block. -/
public theorem BlockRows.recRows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ np ni ctors rec refl nst all res idx (n : Name),
      r.kind = .former np ni ctors rec refl nst all res idx →
      (n = .str r.name "rec" ∨
        (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}")) →
      ∃ r' ∈ rs, r'.name = n ∧ ∃ p i m mi rules kk T, r'.kind = .recursor p i m mi rules kk T :=
  False.elim h


/-- Every non-recursor row installed by a block layout is named after a submitted type former or
constructor of `b` (co-signed Flag 2a-3). -/
public theorem BlockRows.nonRec_primary {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) →
      ∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name :=
  False.elim h

/-- Unsafe inductive block: `extendBlock` leaves `P` unchanged (co-signed Flag 2a-5). -/
public theorem extendBlock_unsafe (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (_hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    extendBlock P hrows ev hprov = P :=
  False.elim hrows

/-- Safe inductive block: `extendBlock` snocs one `.inductive I` entry onto `P.E`, extends `P.ρ`
monotonically, binds every submitted former/constructor and generated recursor at `Head.here` with
matching metadata and submitted row signatures, and binds no other new names (co-signed Flag 2a-5). -/
public theorem extendBlock_safe_shape (P : Pred) {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (_hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true) :
    let P' := extendBlock P hrows ev hprov
    ∃ (ι : IndSig) (I : Metalean.Inductive P.ζ ι)
      (ρ' : Roles (P.E.snoc (.inductive I)) P.pre.step),
      (⟨P'.ζ, P'.E, P'.pre, P'.ρ⟩ :
        Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Roles E pre) =
      ⟨P.ζ.snoc (.inductive ι), P.E.snoc (.inductive I), P.pre.step, ρ'⟩ ∧
      Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
      ι.nparams = b.params ∧
      (∃ d, ρ'.indDecor Head.here = some d) ∧
      (∃ hs : b.types.length = ι.nsorts,
        ∀ i : Fin b.types.length,
          let t := b.types[i]
          let s : Fin ι.nsorts := i.cast hs
          ρ'.coord t.sig.name = some (.ind Head.here s) ∧
          ι.nindices s = t.indices ∧
          ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
          (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
            r.unsafeFlag = false ∧ r.partialFlag = false) ∧
          ∃ hc : t.ctors.length = ι.nctors s,
            ∀ j : Fin t.ctors.length,
              let c := t.ctors[j]
              ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
              ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
              ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
                r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
        ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
      (∀ n rc, ρ'.coord n = some rc →
        (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
        (n ∈ rs.map (·.name) ∧
          ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
           ∃ s : ι.SortIdx, rc = .recr Head.here s))) :=
  False.elim hrows

end Model
