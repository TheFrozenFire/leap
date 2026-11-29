/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Admission
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Checker.Value.CheckSound
import Metalean.Typing.Map

/-!
# Soundness of the Raw `Export.Decl` Value-Kernel Front End (`RawSound`)

Proves end-to-end soundness of `stepRawDecl`, `checkRawDecls`, and the polymorphic
streaming runner `checkRawStreamRun` used directly by `checkRawStream` on raw `Export.Decl`
(lean4export NDJSON) streams:

1. `RawState.initial` / `punitEnv`: the internal `PUnit` seed environment at position `0`
   is well-formed (`EnvWF punitEnv`), denoted by `(RawState.initial fuel).kE`, admissible
   (`KEnvAdmissible`), validates `(RawState.initial fuel).ka`, and satisfies `TableOK` and
   `AccelTableOK`.
2. `TableOK` & `AccelTableOK`: every binding in `st.table` resolves to an entry of `st.kE`
   of the matching kind, universe arity, sort/constructor index, and bijective field
   permutation; every active literal or `Nat` acceleration slot in `st.ka` is backed by
   Lean's public declaration names and constructor orders in `st.table`; and the seven
   unactivated binary `Nat` slots (`div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shr`) stay
   `none`.
3. `tryActivateStrAccel_valid`, `updateIndAccelMeta_valid`, `updateDefAccelMeta_valid`:
   every literal and binary `Nat` acceleration slot enabled by `Raw.lean` is backed by a
   verified check in `AccelVerify`, preserving both `KAccel.Valid E` and `AccelTableOK`.
4. `stepRawDecl_sound`, `checkRawDeclsFrom_sound`, `checkRawDecls_sound`:
   - `RawDeclCertified st st' d E₀ E'` pins freshness, exact `st'.table` updates,
     predecessor body typing witnesses (`E₀[.nil] ⊢ val' : ty'`) for `def`, `theorem`,
     and `opaque`, predecessor sort witness for `Quot`, exact block counts/parameter-index
     split/`numNested`/constructor order and coverage, predecessor typing in `E₀` for former
     types, and `E'` typing for constructor types, exported recursor types, recursor
     `numIndices` / rule counts / constructor-field specs, and exported recursor computation
     rules (translated in staged `stTypes` / `stTypesCtors` without own-block `ctorOrders`).
   - `RawStreamCertified st₀ st₁ ds E₀ E₁` records every intermediate `stepRawDecl`,
     prefix arrow, `EnvWF`, `KEnv.Denotes`, `TableOK`, `AccelTableOK`, and `RawDeclCertified`,
     yielding monotonicity (`RawDeclCertified.mono`, `RawStreamCertified.mono`).
   - Exact bidirectional axiom correspondence: logical `Entry.axiom` entries of `E` are
     in exact correspondence with the submitted raw `.axiom` declarations in `ds`.
5. `checkRawStreamRun`, `checkRawStream`, `checkRawStreamRun_eq_checkRawDecls`,
   `checkRawStreamRun_sound`: the CLI driver `checkRawStream` calls the exact polymorphic
   `ForIn` loop `checkRawStreamRun`, which is proved identical to `checkRawDecls` on lists
   of `Export.Declaration`.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Lean (Name)
open Fast (FLevel)
open Frontend (Failure)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)

/-! ### Part 1: Initial Internal `PUnit` Seed Environment -/

abbrev punitSigs : Sigs := Sigs.nil.snoc (.inductive PUnit.sig)

def punitEnv : Env punitSigs := Env.nil.snoc (.inductive PUnit.block)

theorem punit_setSmall : (PUnit.block (ζ := Sigs.nil)).SetSmall Env.nil :=
  ⟨rfl, fun _ _ f => f.elim0, fun _ _ f => f.elim0⟩

theorem kPUnitBlock_denotes :
    KInductive.Denotes punitEnv (Head.here : Head punitSigs (.inductive PUnit.sig))
      kPUnitBlock PUnit.block where
  nlevelsEq := rfl
  params := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  indicesSize := rfl
  indices := fun ⟨s, hs⟩ =>
    match s, hs with
    | 0, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  level := ⟨RawLevel.param ⟨0, by decide⟩, .param (by decide), rfl⟩
  ctorsSize := rfl
  ctorsRow := fun ⟨s, hs⟩ =>
    match s, hs with
    | 0, _ => rfl
  ctors := fun ⟨s, hs⟩ ⟨c, hc⟩ =>
    match s, hs, c, hc with
    | 0, _, 0, _ =>
      { ordinarySize := rfl
        ordinary := fun f => f.elim0
        recursiveSize := rfl
        recursive := fun r => r.elim0
        targetSize := rfl
        targetIndices := fun i => i.elim0 }
  auxSize := rfl
  auxSorts := fun a => a.elim0

private theorem punit_block_map' {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (PUnit.block (ζ := ζ₁)).map pre = PUnit.block (ζ := ζ₂) := by
  simp only [Inductive.map, PUnit.block]
  congr 1
  · funext s c
    cases s with | mk sv hs =>
    cases c with | mk cv hc =>
    have hsv : sv = 0 := by omega
    have hcv : cv = 0 := by omega
    subst hsv; subst hcv
    simp only [PUnit.ctorDecl, Ctor.map]
    congr 1 <;> (funext f; exact f.elim0)
  · funext a; exact a.elim0

private theorem punitEnv_get_here_block :
    (punitEnv.get Head.here).block = PUnit.block := by
  simp only [punitEnv, Env.get, Entry.map, Entry.block]
  exact punit_block_map' (.step .refl)

theorem punitEnv_wf : EnvWF punitEnv :=
  .snoc .nil (PUnit.wf Env.nil)

theorem punitEnv_kEnv_denotes (fuel : Nat) :
    KEnv.Denotes (RawState.initial fuel).kE punitEnv where
  size := rfl
  entries := fun i hi => by
    have hi0 : i = 0 := by simp [RawState.initial] at hi; omega
    subst hi0
    exact .inductive (η := Head.here) (by simp [Sigs.lookup, punitSigs, Sigs.length])
      (punitEnv_get_here_block.symm ▸ kPUnitBlock_denotes)

theorem punitEnv_admissible (fuel : Nat) :
    KEnvAdmissible (RawState.initial fuel).kE punitEnv :=
  .snoc_small .nil punit_setSmall

theorem punitEnv_ka_valid (fuel : Nat) :
    (RawState.initial fuel).ka.Valid punitEnv where
  punit := fun p hp => by
    simp only [RawState.initial, Option.some.injEq] at hp
    subst hp
    exact ⟨Head.here, by simp [Sigs.lookup, punitSigs, Sigs.length], punitEnv_get_here_block⟩
  nat _ h := nomatch h
  bool _ h := nomatch h
  str _ h := nomatch h
  add _ h := nomatch h
  sub _ h := nomatch h
  mul _ h := nomatch h
  pow _ h := nomatch h
  beq _ h := nomatch h
  ble _ h := nomatch h
  div _ h := nomatch h
  mod _ h := nomatch h
  gcd _ h := nomatch h
  land _ h := nomatch h
  lor _ h := nomatch h
  xor _ h := nomatch h
  shl _ h := nomatch h
  shr _ h := nomatch h

/-! ### Part 2: Name-Table Invariant (`TableOK`) and Freshness Helpers -/

/-- A `KBinding` is valid in `kE` when its position resolves to an entry of the matching
kind and universe arity, with in-bounds sort/constructor indices and a bijective field
permutation for constructors. -/
def KBinding.Valid (kE : KEnv) : KBinding → Prop
  | .const pos nlevels =>
    match kE[pos]? with
    | some (.axiom nl _) | some (.theorem nl _) | some (.opaque nl _) | some (.def nl _ _ _) =>
      nl = nlevels
    | _ => False
  | .ind pos s =>
    match kE[pos]? with
    | some (.inductive kI) => s < kI.indices.size ∧ s < kI.ctors.size
    | _ => False
  | .ctor pos s c mo =>
    match kE[pos]? with
    | some (.inductive kI) =>
      ∃ cs kc, kI.ctors[s]? = some cs ∧ cs[c]? = some kc ∧
        (orderMapsArr? mo (kc.ordinary.size + kc.recursive.size)).isSome
    | _ => False
  | .recr pos sNat _ =>
    match kE[pos]? with
    | some (.inductive kI) =>
      match sNat with
      | .inl s => s < kI.indices.size
      | .inr a => a < kI.auxSorts.size
    | _ => False
  | .quot pos _ =>
    match kE[pos]? with
    | some (.quot _) => True
    | _ => False
  | .reserved => True

/-- Every name bound in `table` resolves to a valid entry of the stated kind in `kE` and does
not have the reserved `_nested` root (`ideas/inductive-admission.md` §1). -/
def TableOK (table : Std.HashMap Name KBinding) (kE : KEnv) : Prop :=
  ∀ nm b, table.get? nm = some b → b.Valid kE ∧ hasRootName "_nested" nm = false

theorem TableOK.noNested {table : Std.HashMap Name KBinding} {kE : KEnv}
    (ht : TableOK table kE) : TableNoNested table :=
  fun nm b h => (ht nm b h).2

private theorem array_getElem?_push_of_some {α : Type _} {arr : Array α} {i : Nat} {x y : α}
    (h : arr[i]? = some x) : (arr.push y)[i]? = some x := by
  have hi : i < arr.size := by
    by_contra hge
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  rw [Array.getElem?_push_lt hi]
  rwa [Array.getElem?_eq_getElem hi] at h

theorem KBinding.Valid.push {kE : KEnv} {ke : KEntry} {b : KBinding} (hv : b.Valid kE) :
    b.Valid (kE.push ke) := by
  cases b with
  | const pos _ | ind pos _ | ctor pos _ _ _ | recr pos _ _ | quot pos _ =>
    simp only [KBinding.Valid] at hv ⊢
    cases hg : kE[pos]? with
    | none => rw [hg] at hv; exact hv.elim
    | some _ => rw [hg] at hv; rw [array_getElem?_push_of_some hg]; exact hv
  | reserved => trivial

theorem TableOK.push {t : Std.HashMap Name KBinding} {kE : KEnv} {ke : KEntry}
    (ht : TableOK t kE) : TableOK t (kE.push ke) :=
  fun nm b h => ⟨(ht nm b h).1.push, (ht nm b h).2⟩

theorem TableOK.insert {t : Std.HashMap Name KBinding} {kE : KEnv} {nm : Name} {b : KBinding}
    (ht : TableOK t kE) (hb : b.Valid kE) (hno : hasRootName "_nested" nm = false) :
    TableOK (t.insert nm b) kE := by
  intro nm' b' hget
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
  by_cases heq : (nm == nm') = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
    have hnmEq : nm = nm' := beq_iff_eq.mp heq
    subst hnmEq
    exact ⟨hget ▸ hb, hno⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
    exact ht nm' b' (by rwa [Std.HashMap.get?_eq_getElem?])

theorem punitEnv_tableOK (fuel : Nat) :
    TableOK (RawState.initial fuel).table (RawState.initial fuel).kE := by
  intro nm b h
  simp [RawState.initial, Std.HashMap.get?_eq_getElem?] at h

/-- Every active literal or binary `Nat` acceleration slot in `st.ka` is backed by Lean's
public declaration name(s) and constructor order in `st.table`. -/
def AccelTableOK (table : Std.HashMap Name KBinding) (ka : KAccel) : Prop :=
  (∀ p, ka.natPos? = some p →
    table.get? ``Nat = some (.ind p 0) ∧
    hasCtorAt table ``Nat.zero p 0 0 (some 0) = true ∧
    hasCtorAt table ``Nat.succ p 0 1 (some 1) = true) ∧
  (∀ p, ka.boolPos? = some p →
    table.get? ``Bool = some (.ind p 0) ∧
    hasCtorAt table ``Bool.false p 0 0 (some 0) = true ∧
    hasCtorAt table ``Bool.true p 0 1 (some 0) = true) ∧
  (∀ sa, ka.strPos? = some sa →
    table.get? ``Nat = some (.ind sa.pos.natPos 0) ∧
    hasCtorAt table ``Nat.zero sa.pos.natPos 0 0 (some 0) = true ∧
    hasCtorAt table ``Nat.succ sa.pos.natPos 0 1 (some 1) = true ∧
    table.get? ``List = some (.ind sa.pos.listPos 0) ∧
    hasCtorAt table ``List.nil sa.pos.listPos 0 0 (some 0) = true ∧
    hasCtorAt table ``List.cons sa.pos.listPos 0 1 (some 2) = true ∧
    table.get? ``Char = some (.ind sa.pos.charPos 0) ∧
    table.get? ``Char.ofNat = some (.const sa.pos.charOfNatPos 0) ∧
    table.get? ``String.ofList = some (.const sa.pos.stringOfListPos 0) ∧
    ∃ strPos strSort,
      table.get? ``String = some (.ind strPos strSort) ∧
      sa.stringType = .ind strPos strSort #[] #[] #[]) ∧
  (∀ p, ka.addPos? = some p → table.get? ``Nat.add = some (.const p 0)) ∧
  (∀ p, ka.subPos? = some p → table.get? ``Nat.sub = some (.const p 0)) ∧
  (∀ p, ka.mulPos? = some p → table.get? ``Nat.mul = some (.const p 0)) ∧
  (∀ p, ka.powPos? = some p → table.get? ``Nat.pow = some (.const p 0)) ∧
  (∀ p, ka.beqPos? = some p → table.get? ``Nat.beq = some (.const p 0)) ∧
  (∀ p, ka.blePos? = some p → table.get? ``Nat.ble = some (.const p 0)) ∧
  (∀ p, ka.shlPos? = some p → table.get? ``Nat.shiftLeft = some (.const p 0)) ∧
  (ka.divPos? = none ∧ ka.modPos? = none ∧ ka.gcdPos? = none ∧
   ka.landPos? = none ∧ ka.lorPos? = none ∧ ka.xorPos? = none ∧ ka.shrPos? = none)

theorem punitEnv_accelTableOK (fuel : Nat) :
    AccelTableOK (RawState.initial fuel).table (RawState.initial fuel).ka := by
  refine ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hasCtorAt_mono {t₁ t₂ : Std.HashMap Name KBinding}
    (hmono : ∀ nm b, t₁.get? nm = some b → t₂.get? nm = some b)
    {nm : Name} {pos s c : Nat} {arity? : Option Nat}
    (h : hasCtorAt t₁ nm pos s c arity? = true) :
    hasCtorAt t₂ nm pos s c arity? = true := by
  unfold hasCtorAt at h ⊢
  cases hg : t₁.get? nm with
  | none => rw [hg] at h; cases h
  | some b => rw [hg] at h; rw [hmono nm b hg]; exact h

theorem AccelTableOK.mono {t₁ t₂ : Std.HashMap Name KBinding} {ka : KAccel}
    (hmono : ∀ nm b, t₁.get? nm = some b → t₂.get? nm = some b)
    (h : AccelTableOK t₁ ka) : AccelTableOK t₂ ka := by
  obtain ⟨hnat, hbool, hstr, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun sa hsa => ?_,
    fun p hp => hmono _ _ (hadd p hp), fun p hp => hmono _ _ (hsub p hp),
    fun p hp => hmono _ _ (hmul p hp), fun p hp => hmono _ _ (hpow p hp),
    fun p hp => hmono _ _ (hbeq p hp), fun p hp => hmono _ _ (hble p hp),
    fun p hp => hmono _ _ (hshl p hp), hunact⟩
  · obtain ⟨h1, h2, h3⟩ := hnat p hp
    exact ⟨hmono _ _ h1, hasCtorAt_mono hmono h2, hasCtorAt_mono hmono h3⟩
  · obtain ⟨h1, h2, h3⟩ := hbool p hp
    exact ⟨hmono _ _ h1, hasCtorAt_mono hmono h2, hasCtorAt_mono hmono h3⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, strPos, strSort, h10, h11⟩ := hstr sa hsa
    exact ⟨hmono _ _ h1, hasCtorAt_mono hmono h2, hasCtorAt_mono hmono h3,
      hmono _ _ h4, hasCtorAt_mono hmono h5, hasCtorAt_mono hmono h6,
      hmono _ _ h7, hmono _ _ h8, hmono _ _ h9, strPos, strSort, hmono _ _ h10, h11⟩

private theorem sigs_lookup_lt {ζ : Sigs} {pos : Nat} {x : (sig : Sig) × Head ζ sig}
    (h : ζ.lookup pos = some x) : pos < ζ.length := by
  induction ζ with
  | nil => simp [Sigs.lookup] at h
  | snoc ζ sig ih =>
    simp only [Sigs.lookup] at h
    split at h
    · simp [Sigs.length]; omega
    · cases hprev : ζ.lookup pos with
      | none => rw [hprev] at h; cases h
      | some y => have := ih hprev; simp [Sigs.length]; omega

private theorem const_arity_zero_of_lookup {ζ : Sigs} {E : Env ζ} {kE : KEnv}
    {table : Std.HashMap Name KBinding} {nm : Name} {pos nl : Nat}
    {η : Head ζ (.const .def 0)}
    (hkE : KEnv.Denotes kE E) (htok : TableOK table kE)
    (hget : table.get? nm = some (.const pos nl))
    (hlu : ζ.lookup pos = some ⟨.const .def 0, η⟩) :
    table.get? nm = some (.const pos 0) := by
  have hv := (htok nm (.const pos nl) hget).1
  have hlt : pos < kE.size := by
    have := sigs_lookup_lt hlu; rwa [← hkE.size] at this
  have hent := hkE.entries pos hlt
  simp only [KBinding.Valid, Array.getElem?_eq_getElem hlt] at hv
  cases hke : kE[pos]'hlt with
  | «def» nl' _ _ _ =>
    rw [hke] at hv hent
    cases hent with | «def» hlu' _ _ =>
    rw [hlu] at hlu'; cases Option.some.inj hlu'
    subst hv; exact hget
  | «axiom» _ _ =>
    rw [hke] at hent; cases hent with | «axiom» hlu' _ => rw [hlu] at hlu'; cases Option.some.inj hlu'
  | «theorem» _ _ =>
    rw [hke] at hent; cases hent with | «theorem» hlu' _ _ => rw [hlu] at hlu'; cases Option.some.inj hlu'
  | «opaque» _ _ =>
    rw [hke] at hent; cases hent with | «opaque» hlu' _ => rw [hlu] at hlu'; cases Option.some.inj hlu'
  | «inductive» _ =>
    rw [hke] at hent; cases hent with | «inductive» hlu' _ => rw [hlu] at hlu'; cases Option.some.inj hlu'
  | quot _ =>
    rw [hke] at hent; cases hent with | quot hlu' => rw [hlu] at hlu'; cases Option.some.inj hlu'

private theorem throw_eq_error {ε α : Type _} (e : ε) : (throw e : Except ε α) = .error e := rfl

theorem checkFreshNames_sound {t : Std.HashMap Name KBinding} {names : List Name}
    (h : checkFreshNames t names = .ok ()) :
    ∀ nm ∈ names, t.get? nm = none := by
  unfold checkFreshNames at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hno
  intro nm hmem
  have hfalse : t.contains nm = false := by
    by_contra htrue
    have htrue' : t.contains nm = true := by cases hc : t.contains nm <;> simp_all
    exact hno (List.any_eq_true.mpr ⟨nm, hmem, htrue'⟩)
  rw [Std.HashMap.get?_eq_getElem?]
  exact Std.HashMap.getElem?_eq_none (by simpa [Std.HashMap.contains_iff_mem] using hfalse)

private theorem hashMap_get?_insert_self (t : Std.HashMap Name KBinding) (nm : Name) (b : KBinding) :
    (t.insert nm b).get? nm = some b := by
  simp [Std.HashMap.get?_eq_getElem?]

private theorem hashMap_get?_insert_ne (t : Std.HashMap Name KBinding) {nm₁ nm₂ : Name}
    (hne : nm₁ ≠ nm₂) (b : KBinding) :
    (t.insert nm₁ b).get? nm₂ = t.get? nm₂ := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  have hbeq : (nm₁ == nm₂) = false := beq_false_of_ne hne
  simp [hbeq]

private theorem foldl_insert_get?_of_not_mem {α : Type _} (f : α → Name) (g : α → KBinding)
    (xs : List α) (t : Std.HashMap Name KBinding) (nm : Name)
    (hnot : ∀ x ∈ xs, f x ≠ nm) :
    (xs.foldl (fun acc x => acc.insert (f x) (g x)) t).get? nm = t.get? nm := by
  induction xs generalizing t with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => hnot y (List.mem_cons_of_mem x hy))]
    exact hashMap_get?_insert_ne t (hnot x List.mem_cons_self) (g x)

private theorem foldl_mem_list_cons {α : Type _} (f : α → Name) (xs : List α) (acc : List Name) (nm : Name) :
    nm ∈ xs.foldl (fun a x => f x :: a) acc ↔ nm ∈ acc ∨ ∃ x ∈ xs, nm = f x := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · rintro ((rfl | hacc) | ⟨y, hy, rfl⟩)
      · exact .inr ⟨x, .inl rfl, rfl⟩
      · exact .inl hacc
      · exact .inr ⟨y, .inr hy, rfl⟩
    · rintro (hacc | ⟨y, hy, rfl⟩)
      · exact .inl (.inr hacc)
      · rcases hy with rfl | hy'
        · exact .inl (.inl rfl)
        · exact .inr ⟨y, hy', rfl⟩

private theorem mem_collectIndNames (types : List Export.InductiveType)
    (boundRecs : List (Name × Sum Nat Nat)) (nm : Name) :
    nm ∈ collectIndNames types boundRecs ↔
      (∃ ty ∈ types, nm = ty.name ∨ nm ∈ ty.ctors) ∨ (∃ p ∈ boundRecs, nm = p.1) := by
  unfold collectIndNames
  rw [foldl_mem_list_cons Prod.fst]
  suffices hfrom : ∀ (acc : List Name),
      nm ∈ types.foldl (fun a ty => ty.ctors.foldl (fun a' cn => cn :: a') (ty.name :: a)) acc ↔
        nm ∈ acc ∨ ∃ ty ∈ types, nm = ty.name ∨ nm ∈ ty.ctors by
    simpa using (Iff.or (hfrom []) Iff.rfl)
  induction types with
  | nil => intro acc; simp
  | cons ty rest ih =>
    intro acc
    simp only [List.foldl_cons, ih]
    rw [foldl_mem_list_cons (fun cn => cn)]
    simp only [List.mem_cons]
    constructor
    · rintro (((rfl | hacc) | ⟨cn, hcn, rfl⟩) | ⟨ty', hty', hor⟩)
      · exact .inr ⟨ty, .inl rfl, .inl rfl⟩
      · exact .inl hacc
      · exact .inr ⟨ty, .inl rfl, .inr hcn⟩
      · exact .inr ⟨ty', .inr hty', hor⟩
    · rintro (hacc | ⟨ty', hty', hor⟩)
      · exact .inl (.inl (.inr hacc))
      · rcases hty' with rfl | hty''
        · rcases hor with rfl | h
          · exact .inl (.inl (.inl rfl))
          · exact .inl (.inr ⟨nm, h, rfl⟩)
        · exact .inr ⟨ty', hty'', hor⟩

private theorem foldl_insert_const_get?_of_mem
    (l : List Name) (b : KBinding) (t : Std.HashMap Name KBinding) (nm : Name)
    (hmem : nm ∈ l) :
    (l.foldl (fun m x => m.insert x b) t).get? nm = some b := by
  induction l generalizing t with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.foldl_cons]
    by_cases hrest : nm ∈ rest
    · exact ih (t.insert a b) hrest
    · rcases List.mem_cons.mp hmem with rfl | hr
      · rw [foldl_insert_get?_of_not_mem (fun x => x) (fun _ => b) rest (t.insert nm b) nm
          (fun x hx heq => hrest (heq ▸ hx))]
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
      · exact absurd hr hrest

private theorem insertIndBindings_get?_of_omitted
    (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat))
    (omittedRecs : List Name) (nm : Name)
    (hmem : nm ∈ omittedRecs) :
    (insertIndBindings table ctorOrders ctorNames pos types metaOrders boundRecs omittedRecs).1.get? nm =
      some .reserved := by
  unfold insertIndBindings
  dsimp only
  exact foldl_insert_const_get?_of_mem omittedRecs .reserved _ nm hmem

private theorem insertIndBindings_get?_of_boundRec
    (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat))
    (omittedRecs : List Name) (rn : Name) (sNat : Sum Nat Nat)
    (hnd : (boundRecs.map Prod.fst).Nodup)
    (hmem : (rn, sNat) ∈ boundRecs)
    (hnotOm : rn ∉ omittedRecs) :
    (insertIndBindings table ctorOrders ctorNames pos types metaOrders boundRecs omittedRecs).1.get? rn =
      some (.recr pos sNat metaOrders) := by
  unfold insertIndBindings
  dsimp only
  rw [foldl_insert_get?_of_not_mem (fun x => x) (fun _ => .reserved) omittedRecs _ rn
    (fun x hx h => hnotOm (h ▸ hx))]
  have hfold : ∀ (bs : List (Name × Sum Nat Nat)) (t0 : Std.HashMap Name KBinding),
      (bs.map Prod.fst).Nodup → (rn, sNat) ∈ bs →
      (bs.foldl (fun t (p : Name × Sum Nat Nat) => t.insert p.1 (.recr pos p.2 metaOrders)) t0).get? rn =
        some (.recr pos sNat metaOrders) := by
    intro bs
    induction bs with
    | nil => intro _ _ hm; cases hm
    | cons p rest ih =>
      intro t0 hndB hm
      simp only [List.map_cons, List.nodup_cons] at hndB
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [foldl_insert_get?_of_not_mem Prod.fst (fun q => .recr pos q.2 metaOrders) rest _ rn
          (fun x hx heq => hndB.1 (List.mem_map.mpr ⟨x, hx, heq⟩))]
        exact hashMap_get?_insert_self _ _ _
      · exact ih _ hndB.2 hrest
  exact hfold boundRecs _ hnd hmem

private theorem insertIndBindings_ctorOrders_get?
    (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat))
    (omittedRecs : List Name) (s : Nat) (hs : s < types.length)
    (hmoSz : metaOrders.size = types.length) :
    (insertIndBindings table ctorOrders ctorNames pos types metaOrders boundRecs omittedRecs).2.1.get? (pos, s) =
      metaOrders[s]? := by
  unfold insertIndBindings
  dsimp only
  have hfold : ∀ (k : Nat) (ts : List Export.InductiveType)
      (co : Std.HashMap (Nat × Nat) (Array (Array Nat)))
      (cn : Std.HashMap (Nat × Nat) (Array Name)),
      (∀ s' < k, (ts.zipIdx k).foldl (fun (co, cn) (ty, idx) =>
        (co.insert (pos, idx) (metaOrders[idx]?.getD #[]), cn.insert (pos, idx) ty.ctors.toArray))
        (co, cn) |>.1.get? (pos, s') = co.get? (pos, s')) ∧
      (∀ s', k ≤ s' → s' < k + ts.length →
        ((ts.zipIdx k).foldl (fun (co, cn) (ty, idx) =>
          (co.insert (pos, idx) (metaOrders[idx]?.getD #[]), cn.insert (pos, idx) ty.ctors.toArray))
          (co, cn)).1.get? (pos, s') = some (metaOrders[s']?.getD #[])) := by
    intro k ts
    induction ts generalizing k with
    | nil => intro co cn; exact ⟨fun _ _ => rfl, fun _ h1 h2 => by simp at h2; omega⟩
    | cons ty rest ih =>
      intro co cn
      simp only [List.zipIdx_cons, List.foldl_cons]
      have ⟨hpres, hhit⟩ := ih (k + 1) (co.insert (pos, k) (metaOrders[k]?.getD #[]))
        (cn.insert (pos, k) ty.ctors.toArray)
      refine ⟨fun s' hs' => ?_, fun s' hlo hhi => ?_⟩
      · rw [hpres s' (by omega)]
        have hne : (pos, k) ≠ (pos, s') := fun heq => by cases heq; omega
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        simp [hne]
      · by_cases heq : s' = k
        · subst heq
          rw [hpres s' (Nat.lt_succ_self s')]
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
        · exact hhit s' (by omega) (by simp at hhi ⊢; omega)
  rw [(hfold 0 types ctorOrders ctorNames).2 s (Nat.zero_le s) (by omega)]
  have hs' : s < metaOrders.size := by omega
  simp [Array.getElem?_eq_getElem hs']

private theorem insertIndBindings_get?_of_not_mem
    (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat))
    (omittedRecs : List Name) (nm : Name)
    (hnot : nm ∉ collectIndNames types boundRecs)
    (hnotOm : nm ∉ omittedRecs) :
    (insertIndBindings table ctorOrders ctorNames pos types metaOrders boundRecs omittedRecs).1.get? nm =
      table.get? nm := by
  rw [mem_collectIndNames] at hnot
  push Not at hnot
  obtain ⟨hnotTys, hnotRecs⟩ := hnot
  unfold insertIndBindings
  dsimp only
  rw [foldl_insert_get?_of_not_mem (fun x => x) (fun _ => .reserved) omittedRecs _ nm
    (fun x hx h => hnotOm (h ▸ hx))]
  rw [foldl_insert_get?_of_not_mem Prod.fst _ boundRecs _ nm fun p hp h => hnotRecs p hp h.symm]
  unfold insertIndTypeCtorTable
  suffices hzip : ∀ (k : Nat) (t0 : Std.HashMap Name KBinding),
      ((types.zipIdx k).foldl (fun t (ty, s) =>
        let t := t.insert ty.name (.ind pos s)
        let sOrders := metaOrders[s]?.getD #[]
        ty.ctors.zipIdx.foldl (fun t' (cn, c) =>
          t'.insert cn (.ctor pos s c (sOrders[c]?.getD #[]))) t) t0).get? nm = t0.get? nm by
    exact hzip 0 table
  induction types with
  | nil => intro _ _; rfl
  | cons ty rest ih =>
    intro k t0
    simp only [List.zipIdx_cons, List.foldl_cons]
    have hty := hnotTys ty List.mem_cons_self
    have hrest : ∀ ty' ∈ rest, nm ≠ ty'.name ∧ nm ∉ ty'.ctors :=
      fun ty' h => hnotTys ty' (List.mem_cons_of_mem ty h)
    have hih := ih (fun ty' h => hrest ty' h) (k + 1)
    rw [hih]
    rw [foldl_insert_get?_of_not_mem Prod.fst _ ty.ctors.zipIdx _ nm fun p hp h => by
      have hzipP := List.mem_zipIdx hp
      have hlt : p.2 < ty.ctors.length := by omega
      have hmem : p.1 ∈ ty.ctors := by
        rw [hzipP.2.2]; exact List.getElem_mem hlt
      exact hty.2 (h ▸ hmem)]
    exact hashMap_get?_insert_ne t0 hty.1.symm _

/-! ### Part 3: Verified Acceleration Preservation -/

theorem tryActivateStrAccel_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E)
    (hacc : AccelTableOK st.table st.ka) :
    (tryActivateStrAccel st).kE = st.kE ∧
    (tryActivateStrAccel st).table = st.table ∧
    (tryActivateStrAccel st).ctorOrders = st.ctorOrders ∧
    (tryActivateStrAccel st).ka.Valid E ∧
    AccelTableOK (tryActivateStrAccel st).table (tryActivateStrAccel st).ka := by
  unfold tryActivateStrAccel
  cases hsp : st.ka.strPos? with
  | some _ => exact ⟨rfl, rfl, rfl, hka, hacc⟩
  | none =>
    dsimp only
    split
    · rename_i stringOfListPos strPos strSort charOfNatPos charPos listPos natPos
        hSol hStr hChOf hCh hLst hNat
      split
      · rename_i hv
        simp only [Bool.and_eq_true] at hv
        have hsaV := verifyStrAccel_sound hE hkE hka hv.2
        refine ⟨rfl, rfl, rfl, { hka with str := fun sp hsp' => ?_ }, ?_⟩
        · simp only [Option.some.injEq] at hsp'; subst hsp'; exact hsaV
        · obtain ⟨hn, hb, _, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩ := hacc
          refine ⟨hn, hb, fun sa hsa => ?_, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩
          simp only [Option.some.injEq] at hsa; subst hsa
          exact ⟨hNat, hv.1.1.1.1, hv.1.1.1.2, hLst, hv.1.1.2, hv.1.2, hCh, hChOf, hSol,
            strPos, strSort, hStr, rfl⟩
      · exact ⟨rfl, rfl, rfl, hka, hacc⟩
    · exact ⟨rfl, rfl, rfl, hka, hacc⟩

private theorem ka_valid_setNat {ζ : Sigs} {E : Env ζ} {ka : KAccel} {p : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)}
    (hka : ka.Valid E) (hnone : ka.natPos? = none)
    (hlu : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    ({ ka with natPos? := some p } : KAccel).Valid E where
  punit := hka.punit
  nat := fun q hq => by
    simp only [Option.some.injEq] at hq; subst hq; exact ⟨ηNat, hlu⟩
  bool := hka.bool
  str := hka.str
  add q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.add q hq; rw [hnone] at hn; cases hn
  sub q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.sub q hq; rw [hnone] at hn; cases hn
  mul q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.mul q hq; rw [hnone] at hn; cases hn
  pow q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.pow q hq; rw [hnone] at hn; cases hn
  beq q hq := by obtain ⟨_, _, _, _, _, _, hn, _⟩ := hka.beq q hq; rw [hnone] at hn; cases hn
  ble q hq := by obtain ⟨_, _, _, _, _, _, hn, _⟩ := hka.ble q hq; rw [hnone] at hn; cases hn
  div q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.div q hq; rw [hnone] at hn; cases hn
  mod q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.mod q hq; rw [hnone] at hn; cases hn
  gcd q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.gcd q hq; rw [hnone] at hn; cases hn
  land q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.land q hq; rw [hnone] at hn; cases hn
  lor q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.lor q hq; rw [hnone] at hn; cases hn
  xor q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.xor q hq; rw [hnone] at hn; cases hn
  shl q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.shl q hq; rw [hnone] at hn; cases hn
  shr q hq := by obtain ⟨_, _, _, _, hn, _⟩ := hka.shr q hq; rw [hnone] at hn; cases hn

private theorem ka_valid_setBool {ζ : Sigs} {E : Env ζ} {ka : KAccel} {b : Nat}
    {ηBool : Head ζ (.inductive Bool.sig)}
    (hka : ka.Valid E) (hnone : ka.boolPos? = none)
    (hlu : ζ.lookup b = some ⟨.inductive Bool.sig, ηBool⟩) :
    ({ ka with boolPos? := some b } : KAccel).Valid E where
  punit := hka.punit
  nat := hka.nat
  bool := fun q hq => by
    simp only [Option.some.injEq] at hq; subst hq; exact ⟨ηBool, hlu⟩
  str := hka.str
  add := hka.add
  sub := hka.sub
  mul := hka.mul
  pow := hka.pow
  beq q hq := by obtain ⟨_, _, _, _, _, _, _, hb, _⟩ := hka.beq q hq; rw [hnone] at hb; cases hb
  ble q hq := by obtain ⟨_, _, _, _, _, _, _, hb, _⟩ := hka.ble q hq; rw [hnone] at hb; cases hb
  div := hka.div
  mod := hka.mod
  gcd := hka.gcd
  land := hka.land
  lor := hka.lor
  xor := hka.xor
  shl := hka.shl
  shr := hka.shr

private theorem tryActivateStrAccel_lift {ζ : Sigs} {E : Env ζ} {st st1 : RawState}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E)
    (h1 : st1.kE = st.kE ∧ st1.table = st.table ∧ st1.ctorOrders = st.ctorOrders ∧
      st1.ka.Valid E ∧ AccelTableOK st1.table st1.ka) :
    (tryActivateStrAccel st1).kE = st.kE ∧
    (tryActivateStrAccel st1).table = st.table ∧
    (tryActivateStrAccel st1).ctorOrders = st.ctorOrders ∧
    (tryActivateStrAccel st1).ka.Valid E ∧
    AccelTableOK (tryActivateStrAccel st1).table (tryActivateStrAccel st1).ka := by
  obtain ⟨hk1, ht1, hco1, hka1, hacc1⟩ := h1
  have ⟨a, b, c, d, e⟩ := tryActivateStrAccel_valid hE (hk1 ▸ hkE) hka1 hacc1
  exact ⟨a.trans hk1, b.trans ht1, c.trans hco1, d, e⟩

theorem updateIndAccelMeta_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {name : Name} {pos s : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E)
    (hacc : AccelTableOK st.table st.ka) :
    (updateIndAccelMeta st name pos s).kE = st.kE ∧
    (updateIndAccelMeta st name pos s).table = st.table ∧
    (updateIndAccelMeta st name pos s).ctorOrders = st.ctorOrders ∧
    (updateIndAccelMeta st name pos s).ka.Valid E ∧
    AccelTableOK (updateIndAccelMeta st name pos s).table (updateIndAccelMeta st name pos s).ka := by
  unfold updateIndAccelMeta
  apply tryActivateStrAccel_lift hE hkE
  split
  · split
    · rename_i kI p0 hnone hget htab
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨rfl, hsh⟩, hz⟩, hs⟩ := hcond
        obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
        obtain rfl := isNatShape_sound hden hsh
        refine ⟨rfl, rfl, rfl, ka_valid_setNat hka hnone hlu, ?_⟩
        obtain ⟨_, hb, hstr, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩ := hacc
        exact ⟨fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact ⟨htab, hz, hs⟩,
          hb, hstr, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩
      · exact ⟨rfl, rfl, rfl, hka, hacc⟩
    · exact ⟨rfl, rfl, rfl, hka, hacc⟩
  · split
    · split
      · rename_i kI p0 hnone hget htab
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨⟨rfl, hsh⟩, hf⟩, ht⟩ := hcond
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
          obtain rfl := isBoolShape_sound hden hsh
          refine ⟨rfl, rfl, rfl, ka_valid_setBool hka hnone hlu, ?_⟩
          obtain ⟨hn, _, hstr, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩ := hacc
          exact ⟨hn, fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact ⟨htab, hf, ht⟩,
            hstr, hadd, hsub, hmul, hpow, hbeq, hble, hshl, hunact⟩
        · exact ⟨rfl, rfl, rfl, hka, hacc⟩
      · exact ⟨rfl, rfl, rfl, hka, hacc⟩
    · exact ⟨rfl, rfl, rfl, hka, hacc⟩

theorem updateIndAccelMetaList_indSources_ctorNames (st : RawState) (pos s : Nat)
    (types : List Export.InductiveType) :
    (updateIndAccelMetaList st pos s types).indSources = st.indSources ∧
    (updateIndAccelMetaList st pos s types).ctorNames = st.ctorNames ∧
    (updateIndAccelMetaList st pos s types).defBodies = st.defBodies := by
  have hStr : ∀ s0 : RawState,
      (tryActivateStrAccel s0).indSources = s0.indSources ∧
      (tryActivateStrAccel s0).ctorNames = s0.ctorNames ∧
      (tryActivateStrAccel s0).defBodies = s0.defBodies := by
    intro s0; unfold tryActivateStrAccel
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  have hOne : ∀ (s0 : RawState) (nm : Name) (p s' : Nat),
      (updateIndAccelMeta s0 nm p s').indSources = s0.indSources ∧
      (updateIndAccelMeta s0 nm p s').ctorNames = s0.ctorNames ∧
      (updateIndAccelMeta s0 nm p s').defBodies = s0.defBodies := by
    intro s0 nm p s'; unfold updateIndAccelMeta; dsimp only
    rw [(hStr _).1, (hStr _).2.1, (hStr _).2.2]
    split
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · split
      · split
        · split <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  induction types generalizing st s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons ty rest ih =>
    unfold updateIndAccelMetaList
    have ⟨h1, h2, h2b⟩ := ih (updateIndAccelMeta st ty.name pos s) (s + 1)
    have ⟨h3, h4, h4b⟩ := hOne st ty.name pos s
    exact ⟨h1.trans h3, h2.trans h4, h2b.trans h4b⟩

theorem updateDefAccelMeta_indSources_ctorNames (st : RawState) (name : Name) (pos : Nat) :
    (updateDefAccelMeta st name pos).indSources = st.indSources ∧
    (updateDefAccelMeta st name pos).ctorNames = st.ctorNames ∧
    (updateDefAccelMeta st name pos).defBodies = st.defBodies := by
  have hStr : ∀ s0 : RawState,
      (tryActivateStrAccel s0).indSources = s0.indSources ∧
      (tryActivateStrAccel s0).ctorNames = s0.ctorNames ∧
      (tryActivateStrAccel s0).defBodies = s0.defBodies := by
    intro s0; unfold tryActivateStrAccel
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  unfold updateDefAccelMeta; dsimp only
  rw [(hStr _).1, (hStr _).2.1, (hStr _).2.2]
  split <;> try exact ⟨rfl, rfl, rfl⟩
  all_goals (repeat' (split <;> try exact ⟨rfl, rfl, rfl⟩))

theorem updateIndAccelMetaList_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {pos s : Nat} {types : List Export.InductiveType}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E)
    (hacc : AccelTableOK st.table st.ka) :
    (updateIndAccelMetaList st pos s types).kE = st.kE ∧
    (updateIndAccelMetaList st pos s types).table = st.table ∧
    (updateIndAccelMetaList st pos s types).ctorOrders = st.ctorOrders ∧
    (updateIndAccelMetaList st pos s types).ka.Valid E ∧
    AccelTableOK (updateIndAccelMetaList st pos s types).table (updateIndAccelMetaList st pos s types).ka := by
  induction types generalizing st s with
  | nil => exact ⟨rfl, rfl, rfl, hka, hacc⟩
  | cons ty rest ih =>
    have ⟨hk1, ht1, hco1, hka1, hacc1⟩ :=
      updateIndAccelMeta_valid (name := ty.name) (pos := pos) (s := s) hE hkE hka hacc
    have ⟨hk2, ht2, hco2, hka2, hacc2⟩ := ih (s := s + 1) (hk1 ▸ hkE) hka1 hacc1
    exact ⟨hk2.trans hk1, ht2.trans ht1, hco2.trans hco1, hka2, hacc2⟩

private theorem updateNatSlot_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {cond : Bool} {ka' : KAccel}
    (hka : st.ka.Valid E) (hacc : AccelTableOK st.table st.ka)
    (hvalid : cond = true → ka'.Valid E ∧ AccelTableOK st.table ka') :
    (if cond then { st with ka := ka' } else st).kE = st.kE ∧
    (if cond then { st with ka := ka' } else st).table = st.table ∧
    (if cond then { st with ka := ka' } else st).ctorOrders = st.ctorOrders ∧
    (if cond then { st with ka := ka' } else st).ka.Valid E ∧
    AccelTableOK (if cond then { st with ka := ka' } else st).table
      (if cond then { st with ka := ka' } else st).ka := by
  by_cases hc : cond = true
  · rw [ite_eq_left hc]; obtain ⟨hv1, hv2⟩ := hvalid hc; exact ⟨rfl, rfl, rfl, hv1, hv2⟩
  · rw [ite_eq_right hc]; exact ⟨rfl, rfl, rfl, hka, hacc⟩

theorem updateDefAccelMeta_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {name : Name} {pos nl : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (htok : TableOK st.table st.kE)
    (hka : st.ka.Valid E) (hacc : AccelTableOK st.table st.ka)
    (hnmTab : st.table.get? name = some (.const pos nl)) :
    (updateDefAccelMeta st name pos).kE = st.kE ∧
    (updateDefAccelMeta st name pos).table = st.table ∧
    (updateDefAccelMeta st name pos).ctorOrders = st.ctorOrders ∧
    (updateDefAccelMeta st name pos).ka.Valid E ∧
    AccelTableOK (updateDefAccelMeta st name pos).table (updateDefAccelMeta st name pos).ka := by
  unfold updateDefAccelMeta
  apply tryActivateStrAccel_lift hE hkE
  split
  · rename_i hnm; have hnm' : name = ``Nat.add := beq_iff_eq.mp hnm; subst hnm'
    cases hn : st.ka.natPos? with
    | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
    | some p =>
      exact updateNatSlot_valid hka hacc fun hv => by
        obtain ⟨ηNat, hluN⟩ := hka.nat p hn
        obtain ⟨ηOp, hluOp, heq⟩ := verifyNatAdd_sound hE hkE hka hluN hv
        have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
        obtain ⟨hnA, hbA, hstrA, _, hsubA, hmulA, hpowA, hbeqA, hbleA, hshlA, hunact⟩ := hacc
        exact ⟨{ hka with add := (fun q hq => by
            simp only [Option.some.injEq] at hq; subst hq
            exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) },
          ⟨hnA, hbA, hstrA,
            fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
            hsubA, hmulA, hpowA, hbeqA, hbleA, hshlA, hunact⟩⟩
  · split
    · rename_i hnm; have hnm' : name = ``Nat.sub := beq_iff_eq.mp hnm; subst hnm'
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
      | some p =>
        cases hpr : st.table.get? ``Nat.pred with
        | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
        | some b =>
          cases b with
          | const predPos nl =>
            cases nl with
            | zero =>
              exact updateNatSlot_valid hka hacc fun hv => by
                obtain ⟨ηNat, hluN⟩ := hka.nat p hn
                obtain ⟨ηOp, hluOp, heq⟩ := verifyNatSub_sound hE hkE hka hluN hv
                have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
                obtain ⟨hnA, hbA, hstrA, haddA, _, hmulA, hpowA, hbeqA, hbleA, hshlA, hunact⟩ := hacc
                exact ⟨{ hka with sub := (fun q hq => by
                    simp only [Option.some.injEq] at hq; subst hq
                    exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) },
                  ⟨hnA, hbA, hstrA, haddA,
                    fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                    hmulA, hpowA, hbeqA, hbleA, hshlA, hunact⟩⟩
            | succ _ => exact ⟨rfl, rfl, rfl, hka, hacc⟩
          | _ => exact ⟨rfl, rfl, rfl, hka, hacc⟩
    · split
      · rename_i hnm; have hnm' : name = ``Nat.mul := beq_iff_eq.mp hnm; subst hnm'
        cases hn : st.ka.natPos? with
        | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
        | some p =>
          cases ha : st.ka.addPos? with
          | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
          | some addPos =>
            exact updateNatSlot_valid hka hacc fun hv => by
              obtain ⟨p', ηNat, _, ηAdd, hn', hluN, hluAdd, hAdd⟩ := hka.add addPos ha
              rw [hn] at hn'; cases Option.some.inj hn'
              obtain ⟨ηOp, hluOp, heq⟩ := verifyNatMul_sound hE hkE hka hluN hluAdd hAdd hv
              have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
              obtain ⟨hnA, hbA, hstrA, haddA, hsubA, _, hpowA, hbeqA, hbleA, hshlA, hunact⟩ := hacc
              exact ⟨{ hka with mul := (fun q hq => by
                  simp only [Option.some.injEq] at hq; subst hq
                  exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) },
                ⟨hnA, hbA, hstrA, haddA, hsubA,
                  fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                  hpowA, hbeqA, hbleA, hshlA, hunact⟩⟩
      · split
        · rename_i hnm; have hnm' : name = ``Nat.pow := beq_iff_eq.mp hnm; subst hnm'
          cases hn : st.ka.natPos? with
          | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
          | some p =>
            cases hm : st.ka.mulPos? with
            | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
            | some mulPos =>
              exact updateNatSlot_valid hka hacc fun hv => by
                obtain ⟨p', ηNat, _, ηMul, hn', hluN, hluMul, hMul⟩ := hka.mul mulPos hm
                rw [hn] at hn'; cases Option.some.inj hn'
                obtain ⟨ηOp, hluOp, heq⟩ := verifyNatPow_sound hE hkE hka hluN hluMul hMul hv
                have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
                obtain ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, _, hbeqA, hbleA, hshlA, hunact⟩ := hacc
                exact ⟨{ hka with pow := (fun q hq => by
                    simp only [Option.some.injEq] at hq; subst hq
                    exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) },
                  ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA,
                    fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                    hbeqA, hbleA, hshlA, hunact⟩⟩
        · split
          · rename_i hnm; have hnm' : name = ``Nat.beq := beq_iff_eq.mp hnm; subst hnm'
            cases hn : st.ka.natPos? with
            | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
            | some p =>
              cases hb : st.ka.boolPos? with
              | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
              | some b =>
                exact updateNatSlot_valid hka hacc fun hv => by
                  obtain ⟨ηNat, hluN⟩ := hka.nat p hn
                  obtain ⟨ηBool, hluB⟩ := hka.bool b hb
                  obtain ⟨ηOp, hluOp, heq⟩ := verifyNatBeq_sound hE hkE hka hluN hluB hv
                  have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
                  obtain ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA, _, hbleA, hshlA, hunact⟩ := hacc
                  exact ⟨{ hka with beq := (fun q hq => by
                      simp only [Option.some.injEq] at hq; subst hq
                      exact ⟨p, b, ηNat, ηBool, .def, ηOp, hn, hb, hluN, hluB, hluOp, heq⟩) },
                    ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA,
                      fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                      hbleA, hshlA, hunact⟩⟩
          · split
            · rename_i hnm; have hnm' : name = ``Nat.ble := beq_iff_eq.mp hnm; subst hnm'
              cases hn : st.ka.natPos? with
              | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
              | some p =>
                cases hb : st.ka.boolPos? with
                | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
                | some b =>
                  exact updateNatSlot_valid hka hacc fun hv => by
                    obtain ⟨ηNat, hluN⟩ := hka.nat p hn
                    obtain ⟨ηBool, hluB⟩ := hka.bool b hb
                    obtain ⟨ηOp, hluOp, heq⟩ := verifyNatBle_sound hE hkE hka hluN hluB hv
                    have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
                    obtain ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA, hbeqA, _, hshlA, hunact⟩ := hacc
                    exact ⟨{ hka with ble := (fun q hq => by
                        simp only [Option.some.injEq] at hq; subst hq
                        exact ⟨p, b, ηNat, ηBool, .def, ηOp, hn, hb, hluN, hluB, hluOp, heq⟩) },
                      ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA, hbeqA,
                        fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                        hshlA, hunact⟩⟩
            · split
              · rename_i hnm; have hnm' : name = ``Nat.shiftLeft := beq_iff_eq.mp hnm; subst hnm'
                cases hn : st.ka.natPos? with
                | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
                | some p =>
                  cases hm : st.ka.mulPos? with
                  | none => exact ⟨rfl, rfl, rfl, hka, hacc⟩
                  | some mulPos =>
                    exact updateNatSlot_valid hka hacc fun hv => by
                      obtain ⟨p', ηNat, _, ηMul, hn', hluN, hluMul, hMul⟩ := hka.mul mulPos hm
                      rw [hn] at hn'; cases Option.some.inj hn'
                      obtain ⟨ηOp, hluOp, heq⟩ := verifyNatShiftLeft_sound hE hkE hka hluN hluMul hMul hv
                      have htab0 := const_arity_zero_of_lookup hkE htok hnmTab hluOp
                      obtain ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA, hbeqA, hbleA, _, hunact⟩ := hacc
                      exact ⟨{ hka with shl := (fun q hq => by
                          simp only [Option.some.injEq] at hq; subst hq
                          exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) },
                        ⟨hnA, hbA, hstrA, haddA, hsubA, hmulA, hpowA, hbeqA, hbleA,
                          fun q hq => by simp only [Option.some.injEq] at hq; subst hq; exact htab0,
                          hunact⟩⟩
              · exact ⟨rfl, rfl, rfl, hka, hacc⟩

/-! ### Part 4: Post-Check Soundness for Inductive Shapes, Types, Constructors, and Recursors -/

theorem checkSortCtorNamesPost_sound {st' : RawState} {pos s c₀ : Nat} {kI : KInductive}
    {ctors : List Export.Constructor} {cnames : List Name}
    (h : checkSortCtorNamesPost st' pos s kI ctors c₀ cnames = .ok ()) :
    ∀ (i : Nat) (cn : Name), cnames[i]? = some cn →
      ∃ mo cs kc,
        st'.table.get? cn = some (.ctor pos s (c₀ + i) mo) ∧
        kI.ctors[s]? = some cs ∧ cs[c₀ + i]? = some kc ∧
        (orderMapsArr? mo (kc.ordinary.size + kc.recursive.size)).isSome = true ∧
        (∃ ctor, ctors.find? (·.name == cn) = some ctor ∧
          ctor.numFields = kc.ordinary.size + kc.recursive.size) := by
  induction cnames generalizing c₀ with
  | nil => intro i cn hi; simp at hi
  | cons cn rest ih =>
    unfold checkSortCtorNamesPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hget : st'.table.get? cn with
    | none => rw [hget] at h; simp at h
    | some b =>
      cases b with
      | ctor pos' s' c' mo =>
        rw [hget] at h; dsimp only at h
        split at h; swap; · cases h
        rename_i hids
        simp only [Bool.and_eq_true, beq_iff_eq] at hids
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hids
        cases hrow : kI.ctors[s']? with
        | none => simp [hrow] at h
        | some cs =>
          simp only [hrow, Option.bind_some] at h
          cases hkc : cs[c']? with
          | none => simp [hkc] at h
          | some kc =>
            simp only [hkc] at h
            split at h; swap; · cases h
            rename_i hord
            cases hfind : ctors.find? (·.name == cn) with
            | none => rw [hfind] at h; simp at h
            | some ctor =>
              rw [hfind] at h; dsimp only at h
              split at h; swap; · cases h
              rename_i hnf
              intro i cn₀ hi
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                rw [Nat.add_zero]
                exact ⟨mo, cs, kc, hget, rfl, hkc, hord, ⟨ctor, hfind, beq_iff_eq.mp hnf⟩⟩
              | succ i =>
                simp only [List.getElem?_cons_succ] at hi
                obtain ⟨mo', cs', kc', h1, h2, h3, h4, h5⟩ := ih h i cn₀ hi
                rw [hrow, Option.some.injEq] at h2; subst h2
                rw [Nat.add_assoc, Nat.add_comm 1 i] at h1 h3
                exact ⟨mo', cs, kc', h1, rfl, h3, h4, h5⟩
      | _ => rw [hget] at h; simp at h

theorem checkIndShapeRowsPost_sound {st' : RawState} {pos s₀ : Nat} {kI : KInductive}
    {ctors : List Export.Constructor} {types : List Export.InductiveType}
    (h : checkIndShapeRowsPost st' pos kI ctors s₀ types = .ok ()) :
    ∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
      kI.params.size = ty.numParams ∧
      (kI.indices[s₀ + i]?).map Array.size = some ty.numIndices ∧
      (kI.ctors[s₀ + i]?).map Array.size = some ty.ctors.length ∧
      kI.auxSorts.size = ty.numNested ∧
      st'.table.get? ty.name = some (.ind pos (s₀ + i)) ∧
      (∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
        ∃ mo cs kc,
          st'.table.get? cn = some (.ctor pos (s₀ + i) c mo) ∧
          kI.ctors[s₀ + i]? = some cs ∧ cs[c]? = some kc ∧
          (orderMapsArr? mo (kc.ordinary.size + kc.recursive.size)).isSome = true ∧
          (∃ ctor, ctors.find? (·.name == cn) = some ctor ∧
            ctor.numFields = kc.ordinary.size + kc.recursive.size)) := by
  induction types generalizing s₀ with
  | nil => intro i ty hi; simp at hi
  | cons ty rest ih =>
    unfold checkIndShapeRowsPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    split at h; swap; · cases h
    rename_i hnp
    split at h; swap; · cases h
    rename_i hni
    split at h; swap; · cases h
    rename_i hnc
    split at h; swap; · cases h
    rename_i hnn
    cases hget : st'.table.get? ty.name with
    | none => rw [hget] at h; simp at h
    | some b =>
      cases b with
      | ind pos' s' =>
        rw [hget] at h; dsimp only at h
        split at h; swap; · cases h
        rename_i hps
        simp only [Bool.and_eq_true, beq_iff_eq] at hps
        obtain ⟨rfl, rfl⟩ := hps
        cases hcns : checkSortCtorNamesPost st' pos' s' kI ctors 0 ty.ctors with
        | error _ => rw [hcns] at h; cases h
        | «ok» _ =>
          rw [hcns] at h; dsimp only at h
          intro i ty₀ hi
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            refine ⟨beq_iff_eq.mp hnp, by simpa using beq_iff_eq.mp hni,
              by simpa using beq_iff_eq.mp hnc, beq_iff_eq.mp hnn, by simpa using hget, ?_⟩
            intro c cn hcn
            simpa using checkSortCtorNamesPost_sound hcns c cn hcn
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih h i ty₀ hi
      | _ => rw [hget] at h; simp at h

theorem checkBoundRecsValid_sound {st' : RawState} {pos : Nat} {kI : KInductive}
    {boundRecs : List (Name × Sum Nat Nat)}
    (h : checkBoundRecsValid st' pos kI boundRecs = .ok ()) :
    ∀ p ∈ boundRecs,
      (∃ mo, st'.table.get? p.1 = some (.recr pos p.2 mo)) ∧
      match p.2 with
      | .inl s => s < kI.indices.size
      | .inr a => a < kI.auxSorts.size := by
  induction boundRecs with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨rn, sNat⟩
    unfold checkBoundRecsValid at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hget : st'.table.get? rn with
    | none => rw [hget] at h; simp at h
    | some b =>
      cases b with
      | recr pos' sNat' mo =>
        rw [hget] at h; dsimp only at h
        split at h; swap; · cases h
        rename_i heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        cases sNat' with
        | inl s =>
          simp only [decide_eq_true_eq] at h
          split at h; swap; · cases h
          rename_i hvs
          intro q hq
          cases hq with
          | head => exact ⟨⟨mo, hget⟩, hvs⟩
          | tail _ hq' => exact ih h q hq'
        | inr a =>
          simp only [decide_eq_true_eq] at h
          split at h; swap; · cases h
          rename_i hvs
          intro q hq
          cases hq with
          | head => exact ⟨⟨mo, hget⟩, hvs⟩
          | tail _ hq' => exact ih h q hq'
      | _ => rw [hget] at h; simp at h

private theorem eraseDupsBy_loop_len {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l bs : List α),
      (List.eraseDupsBy.loop (· == ·) l bs).length ≤ l.length + bs.length ∧
      ((List.eraseDupsBy.loop (· == ·) l bs).length = l.length + bs.length →
        l.Nodup ∧ ∀ a ∈ l, a ∉ bs)
  | [], bs => ⟨by simp [List.eraseDupsBy.loop], fun _ => ⟨.nil, fun _ h => by cases h⟩⟩
  | a :: as, bs => by
    unfold List.eraseDupsBy.loop
    split
    · have h1 := (eraseDupsBy_loop_len as bs).1
      exact ⟨by simp; omega, fun heq => by simp at heq; omega⟩
    · rename_i hno
      have ⟨h1, h2⟩ := eraseDupsBy_loop_len as (a :: bs)
      refine ⟨by simp at h1 ⊢; omega, fun heq => ?_⟩
      have heq' : (List.eraseDupsBy.loop (· == ·) as (a :: bs)).length = as.length + (a :: bs).length := by
        simp at heq ⊢; omega
      obtain ⟨hnd, hdisj⟩ := h2 heq'
      have haNotInBs : a ∉ bs := fun hmem =>
        Bool.false_ne_true (hno.symm.trans (List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩))
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hdisj a hmem List.mem_cons_self, hnd⟩, fun x hx => ?_⟩
      cases hx with
      | head => exact haNotInBs
      | tail _ hx' => exact fun hmem => hdisj x hx' (List.mem_cons_of_mem a hmem)

theorem nodup_of_eraseDups_length {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (h : l.eraseDups.length = l.length) : l.Nodup :=
  ((eraseDupsBy_loop_len l List.nil).2 (by simpa [List.eraseDups, List.eraseDupsBy] using h)).1

theorem checkLevelParamsUnique_sound {lps : List Name}
    (h : checkLevelParamsUnique lps = .ok ()) : lps.Nodup := by
  unfold checkLevelParamsUnique at h
  simp only [Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · cases h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    exact nodup_of_eraseDups_length hne

theorem checkNonQuotDeclName_sound {nm : Name}
    (h : checkNonQuotDeclName nm = .ok ()) :
    hasRootName "_nested" nm = false ∧ isReservedQuotName nm = false := by
  unfold checkNonQuotDeclName at h
  simp only [Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · cases h
  · rename_i hno
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hno
    exact hno

theorem checkFreshNames_nodup {table : Std.HashMap Name KBinding} {names : List Name}
    (h : checkFreshNames table names = .ok ()) : names.Nodup := by
  unfold checkFreshNames at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · cases h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    exact nodup_of_eraseDups_length hne

theorem mem_allIndBlockNames_of_mem_collectIndNames
    {types : List Export.InductiveType} {recs : List Export.Recursor}
    {boundRecs : List (Name × Sum Nat Nat)} {numNested : Nat}
    (hbr : boundRecs.map Prod.fst = recs.map (·.name))
    (hrsub : ∀ r ∈ recs, r.name ∈ genRecNames types numNested)
    {nm : Name} (hmem : nm ∈ collectIndNames types boundRecs) :
    nm ∈ allIndBlockNames types numNested := by
  rw [mem_collectIndNames] at hmem
  unfold allIndBlockNames
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases hmem with ⟨ty, hty, rfl | hcn⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl (Or.inl ⟨ty, hty, rfl⟩)
  · exact Or.inl (Or.inr ⟨ty, hty, hcn⟩)
  · have hmemFst : p.1 ∈ boundRecs.map Prod.fst := List.mem_map_of_mem hp
    rw [hbr, List.mem_map] at hmemFst
    obtain ⟨r, hr, hreq⟩ := hmemFst
    exact Or.inr (hreq ▸ hrsub r hr)

theorem checkStep1IndPre_sound {types : List Export.InductiveType}
    {ctors : List Export.Constructor} {recs : List Export.Recursor} {first : Export.InductiveType}
    (h : checkStep1IndPre types ctors recs = .ok first) :
    types.head? = some first ∧
    let lps := first.levelParams
    let sortNames := types.map (·.name)
    (∀ ty ∈ types, ty.isUnsafe = false) ∧
    (∀ c ∈ ctors, c.isUnsafe = false) ∧
    (∀ r ∈ recs, r.isUnsafe = false) ∧
    lps.Nodup ∧
    (∀ ty ∈ types,
      ty.levelParams = lps ∧
      ty.numParams = first.numParams ∧
      ty.all = sortNames ∧
      ty.isRec = first.isRec ∧
      ty.isReflexive = first.isReflexive) ∧
    (∀ c ∈ ctors,
      c.levelParams = lps ∧
      c.numParams = first.numParams) ∧
    (∀ r ∈ recs, r.levelParams.Nodup) ∧
    ctors.length = (types.flatMap (·.ctors)).length ∧
    (∀ ty ∈ types, ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
      ∃ ctor ∈ ctors, ctor.name = cn ∧ ctor.induct = ty.name ∧ ctor.cidx = cIdx) ∧
    (recs.map (·.name)).Nodup := by
  unfold checkStep1IndPre at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases types with
  | nil => cases h
  | cons hd tl =>
    dsimp only at h
    split at h
    · split at h <;> cases h
    · rename_i hnoUnsafe
      simp only [List.any_eq_true, List.mem_append, List.mem_map, id_eq, not_exists, not_and] at hnoUnsafe
      cases hlp : checkLevelParamsUnique hd.levelParams with
      | error _ => rw [hlp] at h; cases h
      | «ok» _ =>
        rw [hlp] at h; dsimp only at h
        split at h; swap; · cases h
        rename_i htys
        split at h; swap; · cases h
        rename_i hcts
        split at h; swap; · cases h
        rename_i hrcs
        split at h; swap; · cases h
        rename_i hclen
        split at h; swap; · cases h
        rename_i hbij
        split at h; swap; · cases h
        rename_i hrecNodup
        injection h with hfirst; subst hfirst
        refine ⟨rfl, ?_, ?_, ?_, checkLevelParamsUnique_sound hlp, ?_, ?_, ?_,
          beq_iff_eq.mp hclen, ?_, ?_⟩
        · intro ty hty
          cases hu : ty.isUnsafe with
          | false => rfl
          | true => exact absurd rfl (hnoUnsafe true (Or.inl (Or.inl ⟨ty, hty, hu⟩)))
        · intro c hc
          cases hu : c.isUnsafe with
          | false => rfl
          | true => exact absurd rfl (hnoUnsafe true (Or.inl (Or.inr ⟨c, hc, hu⟩)))
        · intro r hr
          cases hu : r.isUnsafe with
          | false => rfl
          | true => exact absurd rfl (hnoUnsafe true (Or.inr ⟨r, hr, hu⟩))
        · intro ty hty
          have h1 := List.all_eq_true.mp htys ty hty
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        · intro c hc
          have h1 := List.all_eq_true.mp hcts c hc
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨h1.1, h1.2⟩
        · intro r hr
          have h1 := List.all_eq_true.mp hrcs r hr
          exact nodup_of_eraseDups_length (beq_iff_eq.mp h1)
        · intro ty hty cIdx cn hcn
          have htyB := List.all_eq_true.mp hbij ty hty
          have hmemZip : (cn, cIdx) ∈ ty.ctors.zipIdx := by
            have hlt : cIdx < ty.ctors.length := by
              by_contra hge
              simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcn
            have hget : ty.ctors[cIdx] = cn := by
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcn; exact hcn
            have hzip : (ty.ctors.zipIdx)[cIdx]'(by simp; omega) = (cn, cIdx) := by
              simp [List.getElem_zipIdx, hget]
            rw [← hzip]
            exact List.getElem_mem _
          have hpair := List.all_eq_true.mp htyB (cn, cIdx) hmemZip
          cases hfind : ctors.find? (·.name == cn) with
          | none => rw [hfind] at hpair; cases hpair
          | some ctor =>
            rw [hfind] at hpair
            simp only [Bool.and_eq_true, beq_iff_eq] at hpair
            exact ⟨ctor, List.mem_of_find?_eq_some hfind,
              beq_iff_eq.mp (List.find?_some (p := fun (x : Export.Constructor) => x.name == cn) hfind), hpair.1, hpair.2⟩
        · have hlen : (recs.map (·.name)).eraseDups.length = (recs.map (·.name)).length := by
            simpa [List.length_map] using beq_iff_eq.mp hrecNodup
          exact nodup_of_eraseDups_length hlen

theorem checkStep1IndPost_sound {table : Std.HashMap Name KBinding} {first : Export.InductiveType}
    {kI : KInductive} {types : List Export.InductiveType} {recs : List Export.Recursor}
    {boundRecs : List (Name × Sum Nat Nat)}
    (h : checkStep1IndPost table first kI types recs boundRecs = .ok ()) :
    let numNested := kI.auxSorts.size
    let sortNames := types.map (·.name)
    let allNames := allIndBlockNames types numNested
    let genRecs := genRecNames types numNested
    let suppliedRecNames := recs.map (·.name)
    let omittedRecNames := genRecs.filter fun rn => !suppliedRecNames.contains rn
    allNames.Nodup ∧
    (∀ nm ∈ allNames,
      table.get? nm = none ∧
      hasRootName "_nested" nm = false ∧
      isReservedQuotName nm = false) ∧
    (∀ r ∈ recs,
      r.name ∈ genRecs ∧
      mentionsAnyName omittedRecNames r.type = false ∧
      ∀ rule ∈ r.rules, mentionsAnyName omittedRecNames rule.rhs = false) ∧
    (∀ p ∈ boundRecs, ∀ dep ∈ kI.recDirectDeps p.2,
      ∃ depName, recTargetName first sortNames dep = some depName ∧ depName ∈ suppliedRecNames) := by
  unfold checkStep1IndPost at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hfr : checkFreshNames table (allIndBlockNames types kI.auxSorts.size) with
  | error _ => rw [hfr] at h; cases h
  | «ok» _ =>
    rw [hfr] at h; dsimp only at h
    split at h; swap; · cases h
    rename_i hnamesOk
    split at h; swap; · cases h
    rename_i hrecsOk
    split at h; swap; · cases h
    rename_i hdepsOk
    refine ⟨checkFreshNames_nodup hfr, fun nm hnm => ?_, fun r hr => ?_, fun p hp dep hdep => ?_⟩
    · have h1 := List.all_eq_true.mp hnamesOk nm hnm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact ⟨checkFreshNames_sound hfr nm hnm, h1.1, h1.2⟩
    · have h1 := List.all_eq_true.mp hrecsOk r hr
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
        Bool.not_eq_true', List.all_eq_true] at h1
      exact ⟨h1.1.1, h1.1.2, fun rule hrule => h1.2 rule hrule⟩
    · have h1 := List.all_eq_true.mp hdepsOk p hp
      have h2 := List.all_eq_true.mp h1 dep hdep
      cases htn : recTargetName first (types.map (·.name)) dep with
      | none => rw [htn] at h2; cases h2
      | some depName =>
        rw [htn] at h2
        exact ⟨depName, rfl, by simpa [List.contains_eq_mem] using h2⟩

theorem extractFirstParams_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st : RawState}
    {sortNames : List Name} {first : Export.InductiveType} {kParams : Array KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (h : extractFirstParams st sortNames first = .ok kParams) :
    ∃ (firstParamExprs : Array Export.Expr) (firstRest : Export.Expr)
      (pTele' : Expr ζ₀ first.levelParams.length 0) (uP : Level first.levelParams.length),
      takeForallsDirect? first.numParams first.type = some (firstParamExprs, firstRest) ∧
      (∀ dom ∈ firstParamExprs.toList, hasOcc sortNames dom = false) ∧
      translateParamsInE st first.levelParams (some (KGadgets.detect st.table st.kE)) 0
        firstParamExprs.toList = .ok kParams.toList ∧
      KExpr.Denotes E₀ first.levelParams.length 0 (kPiTele kParams (.sort .zero)) pTele' ∧
      E₀[.nil] ⊢ pTele' : .sort uP := by
  unfold extractFirstParams takeForallsDirect at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases htf : takeForallsDirect? first.numParams first.type with
  | none => rw [htf] at h; cases h
  | some p =>
    rcases p with ⟨firstParamExprs, firstRest⟩
    rw [htf] at h; dsimp only at h
    split at h; swap; · cases h
    rename_i hnoOcc
    cases htr : translateParamsInE st first.levelParams (some (KGadgets.detect st.table st.kE)) 0
        firstParamExprs.toList with
    | error _ => rw [htr] at h; cases h
    | «ok» kParamsList =>
      rw [htr] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcl
      injection h with hkEq; subst hkEq
      obtain ⟨pTele', uP, hdp, hts⟩ := checkKClosedType_sound hE₀ hkE₀ hka₀ hcl
      refine ⟨firstParamExprs, firstRest, pTele', uP, rfl, ?_, by simpa using htr, hdp, hts⟩
      intro dom hdom
      have h1 := Array.all_eq_true_iff_forall_mem.mp hnoOcc dom (by simpa using hdom)
      simpa [Bool.not_eq_true'] using h1

theorem checkStep2CtorParams_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st : RawState}
    {sortNames lps : List Name} {nparams : Nat} {kParams : Array KExpr}
    {pTele' : Expr ζ₀ lps.length 0} {uP : Level lps.length}
    {ctors : List Export.Constructor}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (hdp : KExpr.Denotes E₀ lps.length 0 (kPiTele kParams (.sort .zero)) pTele')
    (hts : E₀[.nil] ⊢ pTele' : .sort uP)
    (h : checkStep2CtorParams st sortNames lps nparams kParams ctors = .ok ()) :
    ∀ c ∈ ctors,
      ∃ (cParamExprs : Array Export.Expr) (cRest : Export.Expr)
        (cParams : Array KExpr) (cTele' pTeleC' : Expr ζ₀ lps.length 0),
        takeForallsDirect? nparams c.type = some (cParamExprs, cRest) ∧
        (∀ dom ∈ cParamExprs.toList, hasOcc sortNames dom = false) ∧
        translateParamsInE st lps none 0 cParamExprs.toList = .ok cParams.toList ∧
        KExpr.Denotes E₀ lps.length 0 (kPiTele cParams (.sort .zero)) cTele' ∧
        KExpr.Denotes E₀ lps.length 0 (kPiTele kParams (.sort .zero)) pTeleC' ∧
        E₀[.nil] ⊢ cTele' ≡ pTeleC' typ := by
  induction ctors with
  | nil => intro _ hc; cases hc
  | cons ctor rest ih =>
    unfold checkStep2CtorParams takeForallsDirect at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases htf : takeForallsDirect? nparams ctor.type with
    | none => rw [htf] at h; cases h
    | some p =>
      rcases p with ⟨cParamExprs, cRest⟩
      rw [htf] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hnoOcc
      have hnoOcc' : ∀ dom ∈ cParamExprs.toList, hasOcc sortNames dom = false := by
        intro dom hdom
        simpa [Bool.not_eq_true'] using Array.all_eq_true_iff_forall_mem.mp hnoOcc dom (by simpa using hdom)
      cases htr : translateParamsInE st lps none 0 cParamExprs.toList with
      | error _ => rw [htr] at h; cases h
      | «ok» cParamsList =>
        rw [htr] at h; dsimp only at h
        by_cases hne : (cParamsList.toArray != kParams) = true
        · simp only [hne, ↓reduceIte] at h
          cases hinf1 : inferM st.kE st.ka lps.length st.fuel VCtx.empty (kPiTele cParamsList.toArray (.sort .zero))
              (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty with
          | none => rw [hinf1] at h; cases h
          | some p1 =>
            rcases p1 with ⟨s1V, st1⟩; rw [hinf1] at h; dsimp only at h
            cases hw1 : whnfM st.kE st.ka lps.length st.fuel true VCtx.empty s1V st1 with
            | none => rw [hw1] at h; cases h
            | some p2 =>
              rcases p2 with ⟨w1, st2⟩; rw [hw1] at h
              cases w1 with
              | sort _ =>
                dsimp only at h
                cases hinf2 : inferM st.kE st.ka lps.length st.fuel VCtx.empty (kPiTele kParams (.sort .zero))
                    (VEnv.mk (FLevel.params lps.length) List.nil) st2 with
                | none => rw [hinf2] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨s2V, st3⟩; rw [hinf2] at h; dsimp only at h
                  cases hw2 : whnfM st.kE st.ka lps.length st.fuel true VCtx.empty s2V st3 with
                  | none => rw [hw2] at h; cases h
                  | some p4 =>
                    rcases p4 with ⟨w2, st4⟩; rw [hw2] at h
                    cases w2 with
                    | sort _ =>
                      dsimp only at h
                      cases hev1 : evalM st.kE st.ka lps.length st.fuel (kPiTele cParamsList.toArray (.sort .zero))
                          (VEnv.mk (FLevel.params lps.length) List.nil) st4 with
                      | none => rw [hev1] at h; cases h
                      | some p5 =>
                        rcases p5 with ⟨v1, st5⟩; rw [hev1] at h; dsimp only at h
                        cases hev2 : evalM st.kE st.ka lps.length st.fuel (kPiTele kParams (.sort .zero))
                            (VEnv.mk (FLevel.params lps.length) List.nil) st5 with
                        | none => rw [hev2] at h; cases h
                        | some p6 =>
                          rcases p6 with ⟨v2, st6⟩; rw [hev2] at h; dsimp only at h
                          cases hcv : convM st.kE st.ka lps.length st.fuel VCtx.empty v1 v2 st6 with
                          | mk eqOk st7 =>
                            rw [hcv] at h; dsimp only at h
                            cases eqOk with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h
                            | true =>
                              simp only [↓reduceIte] at h
                              have hteq : checkKTypeEq st.fuel st.kE st.ka lps.length
                                  (kPiTele cParamsList.toArray (.sort .zero)) (kPiTele kParams (.sort .zero)) = true := by
                                unfold checkKTypeEq checkKTypeEqStore
                                simp only [hinf1, hw1, hinf2, hw2, hev1, hev2, hcv]
                              intro c hc
                              cases hc with
                              | head =>
                                obtain ⟨cTele', pTeleC', hdc, hdpC, htyEq⟩ := checkKTypeEq_sound hE₀ hkE₀ hka₀ hteq
                                exact ⟨cParamExprs, cRest, cParamsList.toArray, cTele', pTeleC',
                                  htf, hnoOcc', by simpa using htr, hdc, hdpC, htyEq⟩
                              | tail _ hc' => exact ih h c hc'
                    | _ => cases h
              | _ => cases h
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          have heq : cParamsList.toArray = kParams := by
            simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
          intro c hc
          cases hc with
          | head =>
            exact ⟨cParamExprs, cRest, kParams, pTele', pTele',
              htf, hnoOcc', by simpa [← heq] using htr, hdp, hdp, TypeEq.ofDefEq hts⟩
          | tail _ hc' => exact ih h c hc'

theorem checkStep3Uniformity_sound {sortNames lps : List Name} {nparams : Nat}
    {ctors : List Export.Constructor}
    (h : checkStep3Uniformity sortNames lps nparams ctors = .ok ()) :
    ∀ c ∈ ctors, checkUniform sortNames lps nparams 0 c.type = true := by
  unfold checkStep3Uniformity at h
  simp only [Pure.pure, Except.pure, throw_eq_error] at h
  split at h; swap; · cases h
  rename_i hall
  exact List.all_eq_true.mp hall

theorem checkStep4CtorShapes_sound {sortNames lps : List Name} {nparams : Nat}
    {types : List Export.InductiveType} {ctors : List Export.Constructor}
    (h : checkStep4CtorShapes sortNames lps nparams types ctors = .ok ()) :
    ∀ ty ∈ types, ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
      ∃ ctor ∈ ctors,
        ctor.name = cn ∧
        ctor.induct = ty.name ∧
        ctor.cidx = cIdx ∧
        ctor.numParams = nparams ∧
        ∃ (cParamExprs : Array Export.Expr) (ctorRest : Export.Expr),
          takeForallsDirect? nparams ctor.type = some (cParamExprs, ctorRest) ∧
          let (cFields, ctorCod) := peelForallsDirect ctorRest
          let (codHd, codArgs) := spineOfExport ctorCod
          cFields.size = ctor.numFields ∧
          codHd = .const ty.name (lps.map Export.Level.param) ∧
          codArgs.length = nparams + ty.numIndices ∧
          (∀ p < nparams, codArgs[p]? = some (.bvar (nparams + cFields.size - 1 - p))) ∧
          (∀ t ∈ codArgs.drop nparams, hasOcc sortNames t = false) := by
  unfold checkStep4CtorShapes at h
  simp only [Pure.pure, Except.pure, throw_eq_error] at h
  split at h; swap; · cases h
  rename_i hall
  intro ty hty cIdx cn hcn
  have htyB := List.all_eq_true.mp hall ty hty
  have hmemZip : (cn, cIdx) ∈ ty.ctors.zipIdx := by
    have hlt : cIdx < ty.ctors.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcn
    have hget : ty.ctors[cIdx] = cn := by
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcn; exact hcn
    have hzip : (ty.ctors.zipIdx)[cIdx]'(by simp; omega) = (cn, cIdx) := by
      simp [List.getElem_zipIdx, hget]
    rw [← hzip]
    exact List.getElem_mem _
  have hpair := List.all_eq_true.mp htyB (cn, cIdx) hmemZip
  cases hfind : ctors.find? (·.name == cn) with
  | none => rw [hfind] at hpair; cases hpair
  | some ctor =>
    rw [hfind] at hpair
    unfold checkStep4CtorShape at hpair
    simp only [Bool.and_eq_true, beq_iff_eq] at hpair
    obtain ⟨⟨⟨hind, hcidx⟩, hnp⟩, hrest⟩ := hpair
    cases htf : takeForallsDirect? nparams ctor.type with
    | none => rw [htf] at hrest; cases hrest
    | some p =>
      rcases p with ⟨cParamExprs, ctorRest⟩
      rw [htf] at hrest; dsimp only at hrest
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrest
      obtain ⟨⟨⟨⟨hnf, hhd⟩, hlen⟩, hpm⟩, hocc⟩ := hrest
      refine ⟨ctor, List.mem_of_find?_eq_some hfind,
        beq_iff_eq.mp (List.find?_some (p := fun (x : Export.Constructor) => x.name == cn) hfind), hind, hcidx, hnp,
        cParamExprs, ctorRest, htf, hnf, hhd, hlen, ?_, ?_⟩
      · intro p hp
        have h1 := List.all_eq_true.mp hpm p (List.mem_range.mpr hp)
        exact beq_iff_eq.mp h1
      · intro t ht
        cases ho : hasOcc sortNames t with
        | false => rfl
        | true =>
          have : ((spineOfExport (peelForallsDirect ctorRest).2).2.drop nparams).any (hasOcc sortNames) = true :=
            List.any_eq_true.mpr ⟨t, ht, ho⟩
          rw [this] at hocc; cases hocc

/-! ### Steps 5–7 & Staged Worlds `F` / `C` Soundness -/

/-- Structural invariant preserved across all steps of FIFO syntactic nested discovery (`§§6–7`). -/
private def DiscoveryInv (st : RawState) (queue : Array RawAuxKey) (groups : Array AuxGroup) : Prop :=
  queue.toList.Nodup ∧
  (∀ key ∈ queue.toList,
    ∃ src, st.indSources.get? key.containerPos = some src ∧
      key.sort < src.all.length ∧
      src.ctors.size = src.all.length ∧
      src.formerTypes.size = src.all.length ∧
      key.levels.length = src.levelParams.length ∧
      key.params.length = src.numParams ∧
      (∀ (s' : Nat) (fTy : Export.Expr), src.formerTypes[s']? = some fTy →
        (takeForallsDirect? src.numParams fTy).isSome = true) ∧
      (∀ (s' : Nat) (jName : Name) (sCtors : Array (Name × Export.Expr)),
        src.all[s']? = some jName → src.ctors[s']? = some sCtors →
        ∀ p ∈ sCtors.toList, nameHasPrefix jName p.1 = true) ∧
      (∀ s' < src.all.length, { key with sort := s' } ∈ queue.toList)) ∧
  (∀ g ∈ groups.toList,
    g.size > 0 ∧
    g.size = g.members.length ∧
    g.base + g.size ≤ queue.size ∧
    ∀ off < g.size,
      ∃ key, queue[g.base + off]? = some key ∧
        key.containerPos = g.containerPos ∧
        key.sort = off ∧
        key.levels = g.levels ∧
        key.params = g.params) ∧
  (∀ i < queue.size,
    ∃ g ∈ groups.toList, g.base ≤ i ∧ i < g.base + g.size) ∧
  (∀ (i j : Nat) (gi gj : AuxGroup), i < j →
    groups[i]? = some gi → groups[j]? = some gj →
    gi.base + gi.size ≤ gj.base)

private theorem discoveryInv_empty (st : RawState) : DiscoveryInv st #[] #[] :=
  ⟨by simp, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ hi => by simp at hi, fun _ _ _ _ _ hi _ => by simp at hi⟩

private theorem findOrEnqueueRawAuxGroup_inv {st : RawState} {src : StoredIndSource}
    {queue queue' : Array RawAuxKey} {groups groups' : Array AuxGroup} {key : RawAuxKey} {idx : Nat}
    (hsrc : st.indSources.get? key.containerPos = some src)
    (hlv : key.levels.length = src.levelParams.length)
    (hpm : key.params.length = src.numParams)
    (hinv : DiscoveryInv st queue groups)
    (h : findOrEnqueueRawAuxGroup src queue groups key = .ok (idx, queue', groups')) :
    DiscoveryInv st queue' groups' := by
  unfold findOrEnqueueRawAuxGroup at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hfi : queue.findIdx? (· == key) with
  | some i =>
    rw [hfi] at h; injection h with hp
    cases hp; exact hinv
  | none =>
    rw [hfi] at h; dsimp only at h
    split at h; swap; · cases h
    rename_i hbounds
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbounds
    obtain ⟨⟨hsortLt, hctorsSz⟩, hformersSz⟩ := hbounds
    split at h; swap; · cases h
    rename_i hprefAll
    injection h with hp
    have hq' : queue' = queue ++ Array.ofFn (fun s' : Fin src.all.length => { key with sort := s'.val }) := by
      simpa using (Prod.mk.inj (Prod.mk.inj hp).2).1.symm
    let newGrp : AuxGroup := {
      base := queue.size, size := src.all.length, containerPos := key.containerPos,
      isOrdinary := src.numNested == 0, members := src.all, levels := key.levels, params := key.params
    }
    have hg' : groups' = groups.push newGrp := by
      simpa [newGrp] using (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
    subst hq' hg'
    obtain ⟨hnd, hkeys, hgrps, hcov, hdisjG⟩ := hinv
    have hkeyNotMem : key ∉ queue.toList := by
      intro hmem
      have hnone := Array.findIdx?_eq_none_iff.mp hfi key (Array.mem_def.mpr hmem)
      simp at hnone
    have hnewList : (Array.ofFn (fun s' : Fin src.all.length => { key with sort := s'.val })).toList =
        (List.range src.all.length).map (fun s' => { key with sort := s' }) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    have hformerFn : ∀ (s' : Nat) (fTy : Export.Expr), src.formerTypes[s']? = some fTy →
        (takeForallsDirect? src.numParams fTy).isSome = true := by
      intro s' fTy hfTy
      have hsLt : s' < src.all.length := by
        by_contra hge
        have : src.formerTypes[s']? = none := Array.getElem?_eq_none (by omega)
        rw [this] at hfTy; cases hfTy
      have h1 := List.all_eq_true.mp hprefAll s' (List.mem_range.mpr hsLt)
      have ha : src.all[s']? = some (src.all[s']'hsLt) := List.getElem?_eq_getElem hsLt
      have hc : src.ctors[s']? = some (src.ctors[s']'(by omega)) := Array.getElem?_eq_getElem (by omega)
      rw [ha, hc, hfTy] at h1
      exact (Bool.and_eq_true _ _ |>.mp h1).2
    have hprefFn : ∀ (s' : Nat) (jName : Name) (sCtors : Array (Name × Export.Expr)),
        src.all[s']? = some jName → src.ctors[s']? = some sCtors →
        ∀ p ∈ sCtors.toList, nameHasPrefix jName p.1 = true := by
      intro s' jName sCtors ha hc p hp
      have hsLt : s' < src.all.length := by
        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
      have h1 := List.all_eq_true.mp hprefAll s' (List.mem_range.mpr hsLt)
      have hf : src.formerTypes[s']? = some (src.formerTypes[s']'(by omega)) :=
        Array.getElem?_eq_getElem (by omega)
      rw [ha, hc, hf] at h1
      exact Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true _ _ |>.mp h1).1 p (by simpa using hp)
    have hdisj : ∀ k ∈ queue.toList,
        k ∉ (Array.ofFn (fun s' : Fin src.all.length => { key with sort := s'.val })).toList := by
      intro k hk hmemNew
      rw [hnewList, List.mem_map] at hmemNew
      obtain ⟨s', hs'Range, rfl⟩ := hmemNew
      obtain ⟨src', hsrc', _, _, _, _, _, _, _, hsib⟩ := hkeys { key with sort := s' } hk
      rw [hsrc, Option.some.injEq] at hsrc'; subst hsrc'
      have hkeyIn := hsib key.sort hsortLt
      have hkeq : ({ { key with sort := s' } with sort := key.sort } : RawAuxKey) = key := by
        cases key; rfl
      rw [hkeq] at hkeyIn
      exact hkeyNotMem hkeyIn
    have hnewNd : (Array.ofFn (fun s' : Fin src.all.length => { key with sort := s'.val })).toList.Nodup := by
      rw [hnewList]
      exact (List.nodup_range).map fun a b heq => by
        have := congrArg RawAuxKey.sort heq; exact this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Array.toList_append]
      exact List.nodup_append.mpr ⟨hnd, hnewNd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    · intro k hk
      rw [Array.toList_append, List.mem_append] at hk
      rcases hk with hkOld | hkNew
      · obtain ⟨src', h1, h2, h3, h3b, h4, h5, h5b, h6, h7⟩ := hkeys k hkOld
        exact ⟨src', h1, h2, h3, h3b, h4, h5, h5b, h6, fun s' hs' => by
          rw [Array.toList_append, List.mem_append]; exact Or.inl (h7 s' hs')⟩
      · rw [hnewList, List.mem_map] at hkNew
        obtain ⟨s', hs'R, rfl⟩ := hkNew
        refine ⟨src, hsrc, List.mem_range.mp hs'R, hctorsSz, hformersSz, hlv, hpm,
          hformerFn, hprefFn, fun s'' hs'' => ?_⟩
        rw [Array.toList_append, List.mem_append]
        right; rw [hnewList, List.mem_map]
        exact ⟨s'', List.mem_range.mpr hs'', by cases key; rfl⟩
    · intro g hg
      rw [Array.toList_push, List.mem_append] at hg
      rcases hg with hgOld | hgNew
      · obtain ⟨hpos, hmemLen, hle, hslice⟩ := hgrps g hgOld
        refine ⟨hpos, hmemLen, by simp; omega, fun off hoff => ?_⟩
        obtain ⟨k, hkAt, h1, h2, h2b, h3⟩ := hslice off hoff
        have hlt : g.base + off < queue.size := by omega
        refine ⟨k, ?_, h1, h2, h2b, h3⟩
        rw [Array.getElem?_append_left hlt]
        exact hkAt
      · simp only [List.mem_singleton] at hgNew; subst hgNew
        refine ⟨by dsimp [newGrp]; omega, rfl, by simp [newGrp], fun off hoff => ?_⟩
        refine ⟨{ key with sort := off }, ?_, rfl, rfl, rfl, rfl⟩
        rw [Array.getElem?_append_right (Nat.le_add_right _ _)]
        simp [newGrp, hoff]
    · intro i hi
      simp only [Array.size_append, Array.size_ofFn] at hi
      by_cases hlt : i < queue.size
      · obtain ⟨g, hgMem, hlo, hhi⟩ := hcov i hlt
        exact ⟨g, by rw [Array.toList_push, List.mem_append]; exact Or.inl hgMem, hlo, hhi⟩
      · exact ⟨newGrp, by rw [Array.toList_push, List.mem_append]; exact Or.inr (List.mem_singleton.mpr rfl),
          by dsimp [newGrp]; omega, by dsimp [newGrp]; omega⟩
    · intro i j gi gj hij hi hj
      by_cases hjOld : j < groups.size
      · have hiOld : i < groups.size := by omega
        rw [Array.getElem?_push_lt hiOld] at hi
        rw [Array.getElem?_push_lt hjOld] at hj
        exact hdisjG i j gi gj hij (by rwa [Array.getElem?_eq_getElem hiOld])
          (by rwa [Array.getElem?_eq_getElem hjOld])
      · have hjEq : j = groups.size := by
          by_contra hne
          have hge : (groups.push newGrp).size ≤ j := by simp; omega
          rw [Array.getElem?_eq_none hge] at hj; cases hj
        subst hjEq
        rw [Array.getElem?_push_size, Option.some.injEq] at hj; subst hj
        rw [Array.getElem?_push_lt hij, Option.some.injEq] at hi
        have hgiMem : gi ∈ groups.toList := by
          rw [← hi]; exact Array.getElem_mem_toList hij
        exact (hgrps gi hgiMem).2.2.1

private theorem tryReplaceNestedHead_inv {st : RawState} {lps sortNames : List Name}
    {nparams shift : Nat} {e e' : Export.Expr} {q q' : Array RawAuxKey} {g g' : Array AuxGroup}
    (hinv : DiscoveryInv st q g)
    (h : tryReplaceNestedHead st lps sortNames nparams shift e q g = .ok (some (e', q', g'))) :
    DiscoveryInv st q' g' := by
  unfold tryReplaceNestedHead at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hsp : spineOfExport e with
  | mk hd args =>
    rw [hsp] at h; dsimp only at h
    cases hd with
    | const nm us =>
      dsimp only at h
      cases htb : st.table.get? nm with
      | none => rw [htb] at h; cases h
      | some b =>
        rw [htb] at h
        cases b with
        | ind cPos cSort =>
          dsimp only at h
          cases hsrc : st.indSources.get? cPos with
          | none => rw [hsrc] at h; cases h
          | some src =>
            rw [hsrc] at h; dsimp only at h
            cases hcond : (args.length ≥ src.numParams &&
                us.length == src.levelParams.length &&
                (args.take src.numParams).any (mentionsActive sortNames)) with
            | false => simp [hcond] at h
            | true =>
              simp only [hcond, ↓reduceIte] at h
              cases hloc : (args.take src.numParams).any (hasLocalBelow shift 0) with
              | true => simp [hloc] at h
              | false =>
                simp only [hloc, Bool.false_eq_true, ↓reduceIte] at h
                cases hfind : findOrEnqueueRawAuxGroup src q g
                    { containerPos := cPos, sort := cSort, levels := us,
                      params := (args.take src.numParams).map (lowerExportExpr shift 0) } with
                | error _ => rw [hfind] at h; cases h
                | «ok» r =>
                  rcases r with ⟨auxIdx, q1, g1⟩; rw [hfind] at h; injection h with hopt
                  injection hopt with hp
                  rcases Prod.mk.inj hp with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                  have hpm : ((args.take src.numParams).map (lowerExportExpr shift 0)).length = src.numParams := by
                    simp [List.length_take, Nat.min_eq_left hcond.1.1]
                  exact findOrEnqueueRawAuxGroup_inv hsrc hcond.1.2 hpm hinv hfind
        | _ => cases h
    | _ => cases h

private theorem replaceNestedBody_inv {st : RawState} {lps sortNames : List Name} {nparams : Nat} :
    ∀ {shift : Nat} {e e' : Export.Expr} {q q' : Array RawAuxKey} {g g' : Array AuxGroup},
      DiscoveryInv st q g →
      replaceNestedBody st lps sortNames nparams shift e q g = .ok (e', q', g') →
      DiscoveryInv st q' g' := by
  intro shift e
  induction e generalizing shift with
  | bvar _ | sort _ | const _ _ | natLit _ | stringLit _ =>
    intro e' q q' g g' hinv h
    unfold replaceNestedBody at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hhd : tryReplaceNestedHead st lps sortNames nparams shift _ q g with
    | error _ => rw [hhd] at h; cases h
    | «ok» opt =>
      rw [hhd] at h; dsimp only at h
      cases opt with
      | some res =>
        injection h with hres; subst hres
        exact tryReplaceNestedHead_inv hinv hhd
      | none =>
        injection h with hp
        rcases Prod.mk.inj hp with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hinv
  | app a b iha ihb =>
    intro e' q q' g g' hinv h
    unfold replaceNestedBody at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hhd : tryReplaceNestedHead st lps sortNames nparams shift (.app a b) q g with
    | error _ => rw [hhd] at h; cases h
    | «ok» opt =>
      rw [hhd] at h; dsimp only at h
      cases opt with
      | some res =>
        injection h with hres; subst hres
        exact tryReplaceNestedHead_inv hinv hhd
      | none =>
        cases ha : replaceNestedBody st lps sortNames nparams shift a q g with
        | error _ => rw [ha] at h; cases h
        | «ok» r1 =>
          rcases r1 with ⟨a', q1, g1⟩; rw [ha] at h; dsimp only at h
          cases hb : replaceNestedBody st lps sortNames nparams shift b q1 g1 with
          | error _ => rw [hb] at h; cases h
          | «ok» r2 =>
            rcases r2 with ⟨b', q2, g2⟩; rw [hb] at h; injection h with hp
            rcases Prod.mk.inj hp with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact ihb (iha hinv ha) hb
  | forallE t b iht ihb | lam t b iht ihb =>
    intro e' q q' g g' hinv h
    unfold replaceNestedBody at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, tryReplaceNestedHead, spineOfExport] at h
    cases ht : replaceNestedBody st lps sortNames nparams shift t q g with
    | error _ => rw [ht] at h; cases h
    | «ok» r1 =>
      rcases r1 with ⟨t', q1, g1⟩; rw [ht] at h; dsimp only at h
      cases hb : replaceNestedBody st lps sortNames nparams (shift + 1) b q1 g1 with
      | error _ => rw [hb] at h; cases h
      | «ok» r2 =>
        rcases r2 with ⟨b', q2, g2⟩; rw [hb] at h; injection h with hp; cases hp
        exact ihb (iht hinv ht) hb
  | letE t v b iht ihv ihb =>
    intro e' q q' g g' hinv h
    unfold replaceNestedBody at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, tryReplaceNestedHead, spineOfExport] at h
    cases ht : replaceNestedBody st lps sortNames nparams shift t q g with
    | error _ => rw [ht] at h; cases h
    | «ok» r1 =>
      rcases r1 with ⟨t', q1, g1⟩; rw [ht] at h; dsimp only at h
      cases hv : replaceNestedBody st lps sortNames nparams shift v q1 g1 with
      | error _ => rw [hv] at h; cases h
      | «ok» r2 =>
        rcases r2 with ⟨v', q2, g2⟩; rw [hv] at h; dsimp only at h
        cases hb : replaceNestedBody st lps sortNames nparams (shift + 1) b q2 g2 with
        | error _ => rw [hb] at h; cases h
        | «ok» r3 =>
          rcases r3 with ⟨b', q3, g3⟩; rw [hb] at h; injection h with hp; cases hp
          exact ihb (ihv (iht hinv ht) hv) hb
  | proj nm idx s ihs =>
    intro e' q q' g g' hinv h
    unfold replaceNestedBody at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, tryReplaceNestedHead, spineOfExport] at h
    cases hs : replaceNestedBody st lps sortNames nparams shift s q g with
    | error _ => rw [hs] at h; cases h
    | «ok» r1 =>
      rcases r1 with ⟨s', q1, g1⟩; rw [hs] at h; injection h with hp; cases hp
      exact ihs hinv hs

private theorem discoverPrimaryCtors_inv {st : RawState} {lps sortNames : List Name} {nparams : Nat}
    {ctors : List Export.Constructor} :
    ∀ {cnames : List Name} {q q' : Array RawAuxKey} {g g' : Array AuxGroup} {acc acc' : Array Export.Expr},
      DiscoveryInv st q g →
      discoverPrimaryCtors st lps sortNames nparams ctors cnames q g acc = .ok (acc', q', g') →
      DiscoveryInv st q' g'
  | List.nil, _, _, _, _, _, _, hinv, h => by
    unfold discoverPrimaryCtors at h; injection h with hp; cases hp; exact hinv
  | cn :: rest, q, q', g, g', acc, acc', hinv, h => by
    unfold discoverPrimaryCtors at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hfind : ctors.find? (·.name == cn) with
    | none => rw [hfind] at h; cases h
    | some ctor =>
      rw [hfind] at h; dsimp only at h
      cases htf : takeForallsDirect nparams ctor.type with
      | error _ => rw [htf] at h; cases h
      | «ok» p =>
        rcases p with ⟨_, ctorRest⟩; rw [htf] at h; dsimp only at h
        cases hr : replaceNestedBody st lps sortNames nparams 0 ctorRest q g with
        | error _ => rw [hr] at h; cases h
        | «ok» r1 =>
          rcases r1 with ⟨restRepl, q1, g1⟩; rw [hr] at h; dsimp only at h
          exact discoverPrimaryCtors_inv (replaceNestedBody_inv hinv hr) h

private theorem discoverPrimarySorts_inv {st : RawState} {lps sortNames : List Name} {nparams : Nat}
    {ctors : List Export.Constructor} :
    ∀ {types : List Export.InductiveType} {q q' : Array RawAuxKey} {g g' : Array AuxGroup}
      {acc acc' : Array (Array Export.Expr)},
      DiscoveryInv st q g →
      discoverPrimarySorts st lps sortNames nparams ctors types q g acc = .ok (acc', q', g') →
      DiscoveryInv st q' g'
  | List.nil, _, _, _, _, _, _, hinv, h => by
    unfold discoverPrimarySorts at h; injection h with hp; cases hp; exact hinv
  | ty :: rest, q, q', g, g', acc, acc', hinv, h => by
    unfold discoverPrimarySorts at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hc : discoverPrimaryCtors st lps sortNames nparams ctors ty.ctors q g #[] with
    | error _ => rw [hc] at h; cases h
    | «ok» r1 =>
      rcases r1 with ⟨sRepl, q1, g1⟩; rw [hc] at h; dsimp only at h
      exact discoverPrimarySorts_inv (discoverPrimaryCtors_inv hinv hc) h

private theorem discoverAuxCtors_inv {st : RawState} {lps sortNames : List Name} {nparams : Nat}
    {src : StoredIndSource} {key : RawAuxKey} :
    ∀ {sCtors : List (Name × Export.Expr)} {q q' : Array RawAuxKey} {g g' : Array AuxGroup}
      {acc acc' : Array Export.Expr},
      DiscoveryInv st q g →
      discoverAuxCtors st lps sortNames nparams src key sCtors q g acc = .ok (acc', q', g') →
      DiscoveryInv st q' g'
  | List.nil, _, _, _, _, _, _, hinv, h => by
    unfold discoverAuxCtors at h; injection h with hp; cases hp; exact hinv
  | (_, origTy) :: rest, q, q', g, g', acc, acc', hinv, h => by
    unfold discoverAuxCtors at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hs : specializeContainerCtor lps src key.levels key.params origTy with
    | error _ => rw [hs] at h; cases h
    | «ok» bodySpec =>
      rw [hs] at h; dsimp only at h
      cases hr : replaceNestedBody st lps sortNames nparams 0 bodySpec q g with
      | error _ => rw [hr] at h; cases h
      | «ok» r1 =>
        rcases r1 with ⟨bodyRepl, q1, g1⟩; rw [hr] at h; dsimp only at h
        exact discoverAuxCtors_inv (replaceNestedBody_inv hinv hr) h

private theorem drainAuxQueue_inv {st : RawState} {lps sortNames : List Name} {nparams : Nat} :
    ∀ (fuel : Nat) {cursor : Nat} {q q' : Array RawAuxKey} {g g' : Array AuxGroup}
      {auxRepl auxRepl' : Array (Array Export.Expr)},
      DiscoveryInv st q g →
      drainAuxQueue st lps sortNames nparams fuel cursor q g auxRepl = .ok (q', g', auxRepl') →
      DiscoveryInv st q' g' ∧ q'.size ≤ cursor + fuel
  | fuel, cursor, q, q', g, g', auxRepl, auxRepl', hinv, h => by
    unfold drainAuxQueue at h
    split at h
    · rename_i hlt
      cases fuel with
      | zero => cases h
      | succ fuel' =>
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
        cases hsrc : st.indSources.get? q[cursor].containerPos with
        | none => rw [hsrc] at h; cases h
        | some src =>
          rw [hsrc] at h; dsimp only at h
          cases hsc : src.ctors[q[cursor].sort]? with
          | none => rw [hsc] at h; cases h
          | some sCtors =>
            rw [hsc] at h; dsimp only at h
            cases hd : discoverAuxCtors st lps sortNames nparams src q[cursor] sCtors.toList q g #[] with
            | error _ => rw [hd] at h; cases h
            | «ok» r1 =>
              rcases r1 with ⟨aRepl, q1, g1⟩; rw [hd] at h; dsimp only at h
              obtain ⟨hinv', hle⟩ := drainAuxQueue_inv fuel' (discoverAuxCtors_inv hinv hd) h
              exact ⟨hinv', by omega⟩
    · rename_i hge
      injection h with hp; cases hp
      exact ⟨hinv, by omega⟩

theorem runNestedDiscovery_sound {st : RawState} {lps sortNames : List Name} {nparams : Nat}
    {types : List Export.InductiveType} {ctors : List Export.Constructor} {disc : DiscoveryResult}
    (h : runNestedDiscovery st lps sortNames nparams types ctors = .ok disc) :
    disc.auxQueue.size ≤ maxNestedViews ∧
    disc.auxQueue.toList.Nodup ∧
    (∀ key ∈ disc.auxQueue.toList,
      ∃ src, st.indSources.get? key.containerPos = some src ∧
        key.sort < src.all.length ∧
        src.ctors.size = src.all.length ∧
        src.formerTypes.size = src.all.length ∧
        key.levels.length = src.levelParams.length ∧
        key.params.length = src.numParams ∧
        (∀ (s' : Nat) (fTy : Export.Expr), src.formerTypes[s']? = some fTy →
          (takeForallsDirect? src.numParams fTy).isSome = true) ∧
        (∀ (s' : Nat) (jName : Name) (sCtors : Array (Name × Export.Expr)),
          src.all[s']? = some jName → src.ctors[s']? = some sCtors →
          ∀ p ∈ sCtors.toList, nameHasPrefix jName p.1 = true)) ∧
    (∀ g ∈ disc.groups.toList,
      g.size > 0 ∧
      g.size = g.members.length ∧
      g.base + g.size ≤ disc.auxQueue.size ∧
      ∀ off < g.size,
        ∃ key, disc.auxQueue[g.base + off]? = some key ∧
          key.containerPos = g.containerPos ∧
          key.sort = off ∧
          key.levels = g.levels ∧
          key.params = g.params) ∧
    (∀ i < disc.auxQueue.size,
      ∃ g ∈ disc.groups.toList, g.base ≤ i ∧ i < g.base + g.size) ∧
    (∀ (i j : Nat) (gi gj : AuxGroup), i < j →
      disc.groups[i]? = some gi → disc.groups[j]? = some gj →
      gi.base + gi.size ≤ gj.base) := by
  unfold runNestedDiscovery at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hp : discoverPrimarySorts st lps sortNames nparams ctors types #[] #[] #[] with
  | error _ => rw [hp] at h; cases h
  | «ok» r1 =>
    rcases r1 with ⟨primRepl, q0, g0⟩; rw [hp] at h; dsimp only at h
    cases hd : drainAuxQueue st lps sortNames nparams maxNestedViews 0 q0 g0 #[] with
    | error _ => rw [hd] at h; cases h
    | «ok» r2 =>
      rcases r2 with ⟨auxQueue, groups, auxRepl⟩; rw [hd] at h; injection h with hdisc; subst hdisc
      have hinv0 := discoverPrimarySorts_inv (discoveryInv_empty st) hp
      obtain ⟨⟨hnd, hkeys, hgrps, hcov, hdisjG⟩, hle⟩ := drainAuxQueue_inv maxNestedViews hinv0 hd
      exact ⟨by omega, hnd, fun k hk => by
        obtain ⟨src, h1, h2, h3, h3b, h4, h5, h5b, h6, _⟩ := hkeys k hk
        exact ⟨src, h1, h2, h3, h3b, h4, h5, h5b, h6⟩, hgrps, hcov, hdisjG⟩

theorem checkStep7NestedGuards_sound {groups : Array AuxGroup} {auxReplaced : Array (Array Export.Expr)}
    (h : checkStep7NestedGuards groups auxReplaced = .ok ()) :
    (∀ g ∈ groups.toList, groupHasOwnPrefix g = false) ∧
    ordinaryGroupsAcyclic groups auxReplaced = true := by
  unfold checkStep7NestedGuards at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · cases h
  · rename_i hnoPref
    split at h
    · cases h
    · rename_i hacyc
      refine ⟨fun g hg => ?_, by simpa [Bool.not_eq_true'] using hacyc⟩
      cases hp : groupHasOwnPrefix g with
      | false => rfl
      | true =>
        have h1 : groups.any groupHasOwnPrefix = true :=
          Array.any_eq_true.mpr (by
            obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hg
            exact ⟨i, hi, heq ▸ hp⟩)
        exact absurd h1 hnoPref

private theorem envTyped_id {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : EnvTyped E Γ Subst.id :=
  fun v => ⟨_, hΓ.var v⟩

private theorem envRep_params_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    EnvRep E (.nil : Ctx ζ ℓ 0 0) (VEnv.mk (FLevel.params ℓ) List.nil) RawLevel.param Subst.id :=
  .mk (by simp) (fun j => by simpa using FLevel.denotes_params j) rfl (fun _ hi => absurd hi (by omega))

private theorem envRep_snoc_fresh {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {vs : List Val}
    {rls : Fin ℓ → RawLevel ℓ} (t : Expr ζ ℓ n)
    (hρ : EnvRep E Γ (VEnv.mk fls vs) rls Subst.id) :
    EnvRep E (Γ.snoc t) (VEnv.mk fls (Val.neutral (.var n) List.nil :: vs)) rls Subst.id := by
  cases hρ with | mk hls hdls hvs hdvs =>
  simp only [VEnv.levels_mk, VEnv.values_mk] at hls hdls hvs hdvs
  refine .mk (by simpa [VEnv.levels_mk] using hls) (by simpa [VEnv.levels_mk] using hdls)
    (by simp [VEnv.values_mk, hvs]) fun idx hidx => ?_
  simp only [VEnv.values_mk]
  cases idx with
  | zero =>
    simp only [List.getElem_cons_zero]
    have hfin : (⟨n + 1 - 1 - 0, by omega⟩ : Var (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hfin]
    exact .neutral (sp' := List.nil) (.var (Nat.lt_succ_self n)) rfl (fun _ hi => absurd hi (by simp))
  | succ k =>
    simp only [List.getElem_cons_succ]
    have hk : k < n := by omega
    have hprev := (hdvs k hk).wk t
    have hlt : n - 1 - k < n := by omega
    have hpos : 0 < n := by omega
    have hidxEq : n - 1 - k = n - (k + 1) := by omega
    simpa [Subst.id, Expr.wk, Expr.wkFrom, Ren.wkFrom, Expr.rename, hlt, hpos, hidxEq] using hprev

private theorem expr_instL_param_subst_id {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (e.instL fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst Subst.id = e := by
  have heq : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = Level.param := funext fun _ => rfl
  rw [heq]
  change Expr.subst Subst.id (e{(Level.param : Param ℓ → Level ℓ)}) = e
  rw [Expr.instL_param, Expr.subst_id]

private theorem translateExportLevel_denotes {lps : List Name} {u : Export.Level} {fl : FLevel}
    (h : translateExportLevel lps u = .ok fl) :
    ∃ rl : RawLevel lps.length, FLevel.Denotes fl rl := by
  induction u generalizing fl with
  | zero =>
    unfold translateExportLevel at h; injection h with hf; subst hf
    exact ⟨.zero, .zero⟩
  | succ u ih =>
    unfold translateExportLevel at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h1 : translateExportLevel lps u with
    | error _ => rw [h1] at h; cases h
    | «ok» fl1 =>
      rw [h1] at h; injection h with hf; subst hf
      obtain ⟨rl1, hr1⟩ := ih h1
      exact ⟨.succ rl1, .succ hr1⟩
  | max u₁ u₂ ih₁ ih₂ =>
    unfold translateExportLevel at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h1 : translateExportLevel lps u₁ with
    | error _ => rw [h1] at h; cases h
    | «ok» fl1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : translateExportLevel lps u₂ with
      | error _ => rw [h2] at h; cases h
      | «ok» fl2 =>
        rw [h2] at h; injection h with hf; subst hf
        obtain ⟨rl1, hr1⟩ := ih₁ h1
        obtain ⟨rl2, hr2⟩ := ih₂ h2
        exact ⟨.max rl1 rl2, .max hr1 hr2⟩
  | imax u₁ u₂ ih₁ ih₂ =>
    unfold translateExportLevel at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases h1 : translateExportLevel lps u₁ with
    | error _ => rw [h1] at h; cases h
    | «ok» fl1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : translateExportLevel lps u₂ with
      | error _ => rw [h2] at h; cases h
      | «ok» fl2 =>
        rw [h2] at h; injection h with hf; subst hf
        obtain ⟨rl1, hr1⟩ := ih₁ h1
        obtain ⟨rl2, hr2⟩ := ih₂ h2
        exact ⟨.imax rl1 rl2, .imax hr1 hr2⟩
  | param nm =>
    unfold translateExportLevel at h
    cases hi : lps.idxOf? nm with
    | none => rw [hi] at h; cases h
    | some p =>
      rw [hi] at h; injection h with hf; subst hf
      have hlt : p < lps.length := by
        have := List.idxOf?_eq_some_iff.mp hi
        exact this.1
      exact ⟨.param ⟨p, hlt⟩, .param hlt⟩

private theorem translateExportLevels_denotes {lps : List Name} {us : List Export.Level}
    {fls : Array FLevel} (h : translateExportLevels lps us = .ok fls) :
    ∀ (j : Nat) (hj : j < fls.size), ∃ rl : RawLevel lps.length, FLevel.Denotes fls[j] rl := by
  unfold translateExportLevels at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hm : us.mapM (translateExportLevel lps) with
  | error _ => rw [hm] at h; cases h
  | «ok» rs =>
    rw [hm] at h; injection h with hf; subst hf
    have hmem : ∀ {xs : List Export.Level} {ys : List FLevel},
        xs.mapM (translateExportLevel lps) = .ok ys →
        ∀ fl ∈ ys, ∃ rl : RawLevel lps.length, FLevel.Denotes fl rl := by
      intro xs
      induction xs with
      | nil => intro ys h0; simp [List.mapM, List.mapM.loop, Pure.pure, Except.pure] at h0; subst h0; intro _ hm; cases hm
      | cons x xs ih =>
        intro ys h0
        simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h0
        cases h1 : translateExportLevel lps x with
        | error _ => rw [h1] at h0; cases h0
        | «ok» y =>
          rw [h1] at h0; dsimp only at h0
          cases h2 : xs.mapM (translateExportLevel lps) with
          | error _ => rw [h2] at h0; cases h0
          | «ok» ys' =>
            rw [h2] at h0; injection h0 with hy; subst hy
            intro fl hfl
            rcases List.mem_cons.mp hfl with rfl | hfl'
            · exact translateExportLevel_denotes h1
            · exact ih h2 fl hfl'
    intro j hj
    exact hmem hm (rs.toArray[j]'hj) (by simpa using Array.getElem_mem_toList hj)

private theorem tele_le {α : Nat → Type _} {a b : Nat} (T : Tele α a b) : a ≤ b := by
  induction T with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => omega

private theorem ctxWF_append_left {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ with
  | nil => exact h
  | snoc _ _ ih => cases h with | snoc h' _ => exact ih h'

private theorem kPiTele_eq_foldr (ts : Array KExpr) (body : KExpr) :
    kPiTele ts body = ts.toList.foldr KExpr.forallE body := by
  unfold kPiTele
  rcases ts with ⟨l⟩
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.size_toArray, List.length_cons, Fin.foldr_succ, List.foldr_cons]
    exact congrArg (KExpr.forallE x) ih

/-- Extract a well-formed denoting context `ΔP` from a well-typed `kPiTele kParams (.sort .zero)`. -/
private theorem kPiTele_sort_wf {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (hE : EnvWF E)
    {kParams : Array KExpr} {pTele' : Expr ζ ℓ 0} {uP : Level ℓ}
    (hd : KExpr.Denotes E ℓ 0 (kPiTele kParams (.sort .zero)) pTele')
    (ht : E[.nil] ⊢ pTele' : .sort uP) :
    ∃ ΔP : Ctx ζ ℓ 0 kParams.size,
      KTele.Denotes E ℓ 0 kParams.size kParams ΔP ∧ E[ΔP] ⊢ ok := by
  have hgen : ∀ (m : Nat) (ks : List KExpr) (Γ : Ctx ζ ℓ 0 m) (e' : Expr ζ ℓ m) (u : Level ℓ),
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ m (ks.foldr KExpr.forallE (.sort .zero)) e' →
      E[Γ] ⊢ e' : .sort u →
      ∃ Δ : Ctx ζ ℓ m (m + ks.length),
        KTele.Denotes E ℓ m (m + ks.length) ks.toArray Δ ∧ E[Γ ++ Δ] ⊢ ok := by
    intro m ks
    induction ks generalizing m with
    | nil =>
      intro Γ e' u hΓ _ _
      refine ⟨Tele.nil, ⟨by simp, fun _ hj => by simp at hj⟩, by simpa using hΓ⟩
    | cons k rest ih =>
      intro Γ e' u hΓ hd0 ht0
      simp only [List.foldr_cons] at hd0
      cases hd0 with | forallE hdK hdRest =>
      rename_i A' B'
      have ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := ht0.forallE_inv
      have hΓ1 : E[Γ.snoc A'] ⊢ ok := .snoc hΓ ⟨uA, hA⟩
      obtain ⟨Δrest, hΔden, hΓrest⟩ := ih (m + 1) (Γ.snoc A') B' uB hΓ1 hdRest hB
      have hcast : ∀ {b b' : Nat} (hb : b = b') (Δ : Ctx ζ ℓ m b) (ksA : Array KExpr),
          KTele.Denotes E ℓ m b ksA Δ → E[Γ ++ Δ] ⊢ ok →
          ∃ Δ' : Ctx ζ ℓ m b', KTele.Denotes E ℓ m b' ksA Δ' ∧ E[Γ ++ Δ'] ⊢ ok := by
        rintro b _ rfl Δ _ h1 h2; exact ⟨Δ, h1, h2⟩
      have hlenEq : m + 1 + rest.length = m + (k :: rest).length := by simp; omega
      let Δfull : Ctx ζ ℓ m (m + 1 + rest.length) := (Tele.nil.snoc A') ++ Δrest
      have hΓfull : E[Γ ++ Δfull] ⊢ ok := by
        change E[Γ ++ ((Tele.nil.snoc A') ++ Δrest)] ⊢ ok
        rw [← Tele.append_assoc]; exact hΓrest
      have hDenFull : KTele.Denotes E ℓ m (m + 1 + rest.length) (k :: rest).toArray Δfull := by
        refine ⟨by simp; omega, fun j hj => ?_⟩
        cases j with
        | zero =>
          have he : Δfull.entry (Nat.le_refl m) (by omega) = A' := by
            dsimp [Δfull]
            rw [Ctx.entry_append_left (Tele.nil.snoc A') Δrest (Nat.le_refl m) (Nat.lt_succ_self m) (by omega)]
            simp [Ctx.entry]
          simpa [he] using hdK
        | succ j' =>
          have hj' : j' < rest.length := by omega
          have hdj := hΔden.entries j' (by omega)
          have h1 := Ctx.entry_append_right (Tele.nil.snoc A') Δrest
            (by omega : m ≤ m + (j' + 1)) (by omega : m + 1 ≤ m + (j' + 1)) (by omega)
          have htr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1' : m + 1 ≤ m₁) (h2' : m₁ < m + 1 + rest.length),
              KExpr.Denotes E ℓ m₁ (rest[j']'hj') (Δrest.entry h1' h2') →
              KExpr.Denotes E ℓ m₂ (rest[j']'hj') (Δrest.entry (hm ▸ h1') (hm ▸ h2')) := by
            rintro _ _ rfl _ _ hx; exact hx
          dsimp only [Δfull]
          rw [h1]
          exact htr (m₁ := (m + 1) + j') (m₂ := m + (j' + 1)) (by omega) (by omega) (by omega) (by simpa using hdj)
      exact hcast hlenEq Δfull (k :: rest).toArray hDenFull hΓfull
  rw [kPiTele_eq_foldr] at hd
  obtain ⟨Δ, hden, hwf⟩ := hgen 0 kParams.toList .nil pTele' uP .nil hd ht
  have hsz : 0 + kParams.toList.length = kParams.size := by simp
  have hcast0 : ∀ {b b' : Nat} (hb : b = b') (Δ : Ctx ζ ℓ 0 b),
      KTele.Denotes E ℓ 0 b kParams Δ → E[(.nil : Ctx ζ ℓ 0 0) ++ Δ] ⊢ ok →
      ∃ Δ' : Ctx ζ ℓ 0 b', KTele.Denotes E ℓ 0 b' kParams Δ' ∧ E[Δ'] ⊢ ok := by
    rintro _ _ rfl Δ h1 h2; exact ⟨Δ, h1, by simpa using h2⟩
  exact hcast0 hsz Δ (by simpa using hden) hwf

/-- Soundness of `evalParamTeleInEnv` on a well-formed denoting parameter telescope `kParams`. -/
private theorem evalParamTeleInEnv_sound {ζ : Sigs} {E : Env ζ} {kE : KEnv} {ka : KAccel}
    {ℓ fuel : Nat} (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) :
    ∀ {p : Nat} {ks : List KExpr} {Γ_syn Γ_val : Ctx ζ ℓ 0 p} {Δ : Ctx ζ ℓ p (p + ks.length)}
      {ctx ctxOut : VCtx} {vs vsOut : List Val} {s sOut : Store},
      StoreInv E ℓ s →
      E[Γ_syn] ⊢ ok → E[Γ_val] ⊢ ok →
      VCtxRep E Γ_val ctx → CtxConv E Γ_syn Γ_val →
      EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) vs) RawLevel.param Subst.id →
      KTele.Denotes E ℓ p (p + ks.length) ks.toArray Δ →
      E[Γ_syn ++ Δ] ⊢ ok →
      evalParamTeleInEnv kE ka ℓ fuel p ks ctx vs s = .ok (ctxOut, vsOut, sOut) →
      StoreInv E ℓ sOut ∧
      ∃ Γ_val' : Ctx ζ ℓ 0 (p + ks.length),
        E[Γ_val'] ⊢ ok ∧
        VCtxRep E Γ_val' ctxOut ∧
        CtxConv E (Γ_syn ++ Δ) Γ_val' ∧
        EnvRep E Γ_val' (VEnv.mk (FLevel.params ℓ) vsOut) RawLevel.param Subst.id
  | p, List.nil, Γ_syn, Γ_val, Δ, ctx, ctxOut, vs, vsOut, s, sOut,
      hs, _, hΓv, hctx, hcv, hρ, _, _, h => by
    unfold evalParamTeleInEnv at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    have hΔnil : ∀ {b : Nat} (hb : b = p) (Δ0 : Ctx ζ ℓ p b),
        ∃ Γ_val' : Ctx ζ ℓ 0 b,
          E[Γ_val'] ⊢ ok ∧ VCtxRep E Γ_val' ctx ∧ CtxConv E (Γ_syn ++ Δ0) Γ_val' ∧
          EnvRep E Γ_val' (VEnv.mk (FLevel.params ℓ) vs) RawLevel.param Subst.id := by
      rintro _ rfl Δ0
      cases Δ0 with
      | nil => exact ⟨Γ_val, hΓv, hctx, hcv, hρ⟩
      | snoc Δ' _ => have := tele_le Δ'; omega
    exact ⟨hs, hΔnil (by simp) Δ⟩
  | p, k :: rest, Γ_syn, Γ_val, Δ, ctx, ctxOut, vs, vsOut, s, sOut,
      hs, hΓs, hΓv, hctx, hcv, hρ, hΔden, hΓΔ, h => by
    unfold evalParamTeleInEnv at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hev : evalM kE ka ℓ fuel k (VEnv.mk (FLevel.params ℓ) vs) s with
    | none => rw [hev] at h; cases h
    | some p1 =>
      rcases p1 with ⟨vpty, s1⟩; rw [hev] at h; dsimp only at h
      -- Split `Δ : Ctx ζ ℓ p (p + (rest.length + 1))` into first entry `A` and tail `Δrest`
      have hsplit : ∀ {a b : Nat} (Δ₀ : Ctx ζ ℓ a b) (hlt : a < b),
          ∃ (A : Expr ζ ℓ a) (Δ₁ : Ctx ζ ℓ (a + 1) b),
            Δ₀ = (Tele.nil.snoc A) ++ Δ₁ ∧ A = Δ₀.entry (Nat.le_refl a) hlt := by
        intro a b Δ₀
        induction Δ₀ with
        | nil => intro hlt; omega
        | snoc Δ' t ih =>
          rename_i b'
          intro hlt
          by_cases heq : a = b'
          · subst heq
            cases Δ' with
            | nil => exact ⟨t, Tele.nil, rfl, by simp [Ctx.entry]⟩
            | snoc Δ'' _ => have := tele_le Δ''; omega
          · obtain ⟨A, Δ₁, hΔeq, hAeq⟩ := ih (by have := tele_le Δ'; omega)
            refine ⟨A, Δ₁.snoc t, by rw [hΔeq]; rfl, ?_⟩
            rw [hAeq, Ctx.entry_snoc_of_lt _ _ _ (by have := tele_le Δ'; omega)]
      obtain ⟨A, Δrest, hΔeq, hAeq⟩ := hsplit Δ (by simp)
      have hdK : KExpr.Denotes E ℓ p k A := by
        have h0 := hΔden.entries 0 (by simp)
        simpa [hAeq] using h0
      have hΓΔ1 : E[(Γ_syn.snoc A) ++ Δrest] ⊢ ok := by
        rw [hΔeq, ← Tele.append_assoc] at hΓΔ; exact hΓΔ
      have hΓs1 : E[Γ_syn.snoc A] ⊢ ok := ctxWF_append_left hΓΔ1
      have hAsort_s : ∃ u, E[Γ_syn] ⊢ A : .sort u := by cases hΓs1 with | snoc _ hA => exact hA
      obtain ⟨uA, hA_s⟩ := hAsort_s
      have hA_v : E[Γ_val] ⊢ A : .sort uA := hcv.toRight hA_s
      obtain ⟨hs1, rA, hrARep, hdefA⟩ := evalM_sound hE hkE hka hs hΓv hdK hρ hev
      rw [expr_instL_param_subst_id] at hdefA
      have hrAEq_v : E[Γ_val] ⊢ A ≡ rA : .sort uA := hdefA _ hA_v
      have hrAEq_s : E[Γ_syn] ⊢ A ≡ rA : .sort uA := hcv.toLeft hrAEq_v
      have hΓv1 : E[Γ_val.snoc rA] ⊢ ok := .snoc hΓv ⟨uA, hrAEq_v.right⟩
      have hctx1 : VCtxRep E (Γ_val.snoc rA) (ctx.push vpty) := hctx.push hΓv1 hrARep
      have hcv1 : CtxConv E (Γ_syn.snoc A) (Γ_val.snoc rA) := .snoc hcv (.ofDefEq hrAEq_s)
      have hρ1 : EnvRep E (Γ_val.snoc rA)
          (VEnv.mk (FLevel.params ℓ) (Val.neutral (.var p) List.nil :: vs))
          RawLevel.param Subst.id := envRep_snoc_fresh rA hρ
      have hlenEq : p + (k :: rest).length = (p + 1) + rest.length := by simp; omega
      have hcastRes : ∀ {b : Nat} (hb : b = (p + 1) + rest.length) (Δr : Ctx ζ ℓ (p + 1) b),
          KTele.Denotes E ℓ (p + 1) b rest.toArray Δr →
          E[(Γ_syn.snoc A) ++ Δr] ⊢ ok →
          StoreInv E ℓ sOut ∧
          ∃ Γ_val' : Ctx ζ ℓ 0 b,
            E[Γ_val'] ⊢ ok ∧
            VCtxRep E Γ_val' ctxOut ∧
            CtxConv E ((Γ_syn.snoc A) ++ Δr) Γ_val' ∧
            EnvRep E Γ_val' (VEnv.mk (FLevel.params ℓ) vsOut) RawLevel.param Subst.id := by
        rintro _ rfl Δr hdenR hwfR
        exact evalParamTeleInEnv_sound hE hkE hka hs1 hΓs1 hΓv1 hctx1 hcv1 hρ1 hdenR hwfR h
      have hDenRest : KTele.Denotes E ℓ (p + 1) (p + (k :: rest).length) rest.toArray Δrest := by
        refine ⟨by simp; omega, fun j hj => ?_⟩
        have hj' : j < rest.toArray.size := by simp at hj ⊢; omega
        have h1 := hΔden.entries (j + 1) (by simp at hj ⊢; omega)
        have h2 := Ctx.entry_append_right (Tele.nil.snoc A) Δrest
          (by omega : p ≤ p + (j + 1)) (by omega : p + 1 ≤ p + (j + 1)) (by omega)
        have htr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1' : p + 1 ≤ m₁) (h2' : m₁ < p + (k :: rest).length),
            KExpr.Denotes E ℓ m₁ (rest.toArray[j]'hj') (Δrest.entry h1' h2') →
            KExpr.Denotes E ℓ m₂ (rest.toArray[j]'hj') (Δrest.entry (hm ▸ h1') (hm ▸ h2')) := by
          rintro _ _ rfl _ _ hx; exact hx
        have h1' : KExpr.Denotes E ℓ (p + (j + 1)) (rest.toArray[j]'hj')
            (((Tele.nil.snoc A) ++ Δrest).entry (by omega : p ≤ p + (j + 1)) (by omega)) := by
          simpa [hΔeq] using h1
        rw [h2] at h1'
        exact htr (by omega) _ _ h1'
      obtain ⟨hsOut, Γ_val', h1, h2, h3, h4⟩ := hcastRes hlenEq Δrest hDenRest hΓΔ1
      refine ⟨hsOut, Γ_val', h1, h2, ?_, h4⟩
      rw [hΔeq, ← Tele.append_assoc]; exact h3

/-- Soundness of `checkDroppedArgsInF` on a well-formed container parameter telescope in `E_F`:
produces actual `E_F[ΔP] ⊢ d_j' : A_j{auxLs}[d_{<j}']` typing judgments (`DroppedArgsTypedInF`). -/
private theorem checkDroppedArgsInF_sound {ζF : Sigs} {E_F : Env ζF} {kE : KEnv} {ka : KAccel}
    {ℓ fuel np ℓC : Nat} {ΔP_syn ΔP_val : Ctx ζF ℓ 0 np}
    {pCtxF : VCtx} {pVsF : List Val} {auxFls : Array FLevel} {rlsAux : Fin ℓC → RawLevel ℓ}
    (hE : EnvWF E_F) (hkE : KEnv.Denotes kE E_F) (hka : ka.Valid E_F)
    (hΔPs : E_F[ΔP_syn] ⊢ ok) (hΔPv : E_F[ΔP_val] ⊢ ok)
    (hctx : VCtxRep E_F ΔP_val pCtxF) (hcv : CtxConv E_F ΔP_syn ΔP_val)
    (hρP : EnvRep E_F ΔP_val (VEnv.mk (FLevel.params ℓ) pVsF) RawLevel.param Subst.id)
    (hauxSz : auxFls.size = ℓC)
    (hauxDen : ∀ j : Fin ℓC, FLevel.Denotes (auxFls[j.val]'(hauxSz.symm ▸ j.isLt)) (rlsAux j)) :
    ∀ {k : Nat} {Δpref : Ctx ζF ℓC 0 k} {kParamsRest kArgsRest : List KExpr}
      {Δrest : Ctx ζF ℓC k (k + kParamsRest.length)}
      {σ_syn σ_val : Fin k → Expr ζF ℓ np} {vDs : List Val} {s s' : Store},
      StoreInv E_F ℓ s →
      kParamsRest.length = kArgsRest.length →
      KTele.Denotes E_F ℓC k (k + kParamsRest.length) kParamsRest.toArray Δrest →
      E_F[Δpref ++ Δrest] ⊢ ok →
      (E_F[ΔP_syn] ⊢ σ_syn ⊣ Δpref{fun j => (⟦rlsAux j⟧ : Level ℓ)}) →
      (E_F[ΔP_val] ⊢ σ_val ⊣ Δpref{fun j => (⟦rlsAux j⟧ : Level ℓ)}) →
      (∀ v : Var k, E_F[ΔP_val] ⊢ σ_syn v ≡ σ_val v : ((Δpref.get v){fun j => (⟦rlsAux j⟧ : Level ℓ)} : Expr ζF ℓ k).subst σ_val) →
      EnvRep E_F ΔP_val (VEnv.mk auxFls vDs) rlsAux σ_val →
      checkDroppedArgsInF kE ka ℓ fuel pCtxF pVsF auxFls (kParamsRest.zip kArgsRest) vDs s = .ok s' →
      StoreInv E_F ℓ s' ∧
      DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rlsAux j⟧) σ_syn (kParamsRest.zip kArgsRest)
  | _, _, List.nil, List.nil, _, _, _, _, _, _, hs, _, _, _, _, _, _, _, h => by
    unfold checkDroppedArgsInF at h
    simp only [List.zip_nil_left, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hs, trivial⟩
  | _, _, List.nil, _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _, _, _ :: _, List.nil, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | k, Δpref, kExp :: kRest, kArg :: aRest, Δrest, σ_syn, σ_val, vDs, s, s',
      hs, hlen, hΔden, hwfPrefRest, hσs, hσv, hσEq, hρDs, h => by
    simp only [List.zip_cons_cons] at h ⊢
    unfold checkDroppedArgsInF at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hi0 : inferM kE ka ℓ fuel pCtxF kExp (VEnv.mk auxFls vDs) s with
    | none => rw [hi0] at h; cases h
    | some p0 =>
      rcases p0 with ⟨vExpSort, s0⟩; rw [hi0] at h; dsimp only at h
      cases hw0 : whnfM kE ka ℓ fuel true pCtxF vExpSort s0 with
      | none => rw [hw0] at h; cases h
      | some p0b =>
        rcases p0b with ⟨wSort, s0b⟩; rw [hw0] at h
        cases wSort with
        | sort _ =>
          dsimp only at h
          cases he1 : evalM kE ka ℓ fuel kExp (VEnv.mk auxFls vDs) s0b with
          | none => rw [he1] at h; cases h
          | some p1 =>
            rcases p1 with ⟨vExpTy, s1⟩; rw [he1] at h; dsimp only at h
            cases hi2 : inferM kE ka ℓ fuel pCtxF kArg (VEnv.mk (FLevel.params ℓ) pVsF) s1 with
            | none => rw [hi2] at h; cases h
            | some p2 =>
              rcases p2 with ⟨vInfTy, s2⟩; rw [hi2] at h; dsimp only at h
              cases hc3 : convM kE ka ℓ fuel pCtxF vInfTy vExpTy s2 with
              | mk eqOk s3 =>
                rw [hc3] at h
                cases eqOk with
                | false => cases hhf : s3.hitFuel <;> simp [hhf] at h
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases he4 : evalM kE ka ℓ fuel kArg (VEnv.mk (FLevel.params ℓ) pVsF) s3 with
                  | none => rw [he4] at h; cases h
                  | some p4 =>
                    rcases p4 with ⟨vArg, s4⟩; rw [he4] at h; dsimp only at h
                    -- Split `Δrest` into head `A : Expr ζF ℓC k` and tail `Δtail`
                    have hsplit : ∀ {a b : Nat} (Δ₀ : Ctx ζF ℓC a b) (hlt : a < b),
                        ∃ (A : Expr ζF ℓC a) (Δ₁ : Ctx ζF ℓC (a + 1) b),
                          Δ₀ = (Tele.nil.snoc A) ++ Δ₁ ∧ A = Δ₀.entry (Nat.le_refl a) hlt := by
                      intro a b Δ₀
                      induction Δ₀ with
                      | nil => intro hlt; omega
                      | snoc Δ' t ih =>
                        rename_i b'
                        intro hlt
                        by_cases heq : a = b'
                        · subst heq
                          cases Δ' with
                          | nil => exact ⟨t, Tele.nil, rfl, by simp [Ctx.entry]⟩
                          | snoc Δ'' _ => have := tele_le Δ''; omega
                        · obtain ⟨A, Δ₁, hΔeq, hAeq⟩ := ih (by have := tele_le Δ'; omega)
                          refine ⟨A, Δ₁.snoc t, by rw [hΔeq]; rfl, ?_⟩
                          rw [hAeq, Ctx.entry_snoc_of_lt _ _ _ (by have := tele_le Δ'; omega)]
                    obtain ⟨A, Δtail, hΔeq, hAeq⟩ := hsplit Δrest (by simp)
                    have hdExp : KExpr.Denotes E_F ℓC k kExp A := by
                      have h0 := hΔden.entries 0 (by simp)
                      simpa [hAeq] using h0
                    have hwfPrefA : E_F[(Δpref.snoc A) ++ Δtail] ⊢ ok := by
                      rw [hΔeq, ← Tele.append_assoc] at hwfPrefRest; exact hwfPrefRest
                    have hA_ctx : E_F[Δpref.snoc A] ⊢ ok := ctxWF_append_left hwfPrefA
                    have hprefWF : E_F[Δpref] ⊢ ok := by cases hA_ctx with | snoc h' _ => exact h'
                    have ⟨uA, hA_ty⟩ : ∃ u, E_F[Δpref] ⊢ A : .sort u := by
                      cases hA_ctx with | snoc _ hA => exact hA
                    let lsAux : Fin ℓC → Level ℓ := fun j => ⟦rlsAux j⟧
                    have hA_inst : E_F[Δpref{lsAux}] ⊢ A{lsAux} : .sort uA{lsAux} :=
                      hA_ty.instLevel lsAux
                    have hA_val : E_F[ΔP_val] ⊢ (A{lsAux}).subst σ_val : .sort uA{lsAux} :=
                      hA_inst.substitution hσv
                    have hA_syn_v : E_F[ΔP_val] ⊢ (A{lsAux}).subst σ_syn ≡
                        (A{lsAux}).subst σ_val : .sort uA{lsAux} := by
                      have hσEqRev : E_F[ΔP_val] ⊢ σ_val ≡ σ_syn ⊣ Δpref{lsAux} := by
                        intro v; rw [← Ctx.get_instL]; exact (hσEq v).symm
                      exact (Defeq.substitution_congr (hprefWF.instLevel lsAux) hσEqRev hA_inst).symm
                    -- Store invariants through `inferM` + `whnfM` on `kExp`
                    have hs0 : StoreInv E_F ℓ s0 := inferM_inv hE hkE hka hs hi0
                    have hs0b : StoreInv E_F ℓ s0b := whnfM_inv hE hkE hka hs0 hw0
                    -- Evaluate `kExp` to `vExpTy` representing `rExp`
                    obtain ⟨hs1, rExp, hrExpRep, hdefExp⟩ := evalM_sound hE hkE hka hs0b hΔPv hdExp hρDs he1
                    have hrExpEq : E_F[ΔP_val] ⊢ (A{lsAux}).subst σ_val ≡ rExp : .sort uA{lsAux} :=
                      hdefExp _ hA_val
                    -- Infer `kArg` in `ΔP_val`
                    obtain ⟨hs2, arg', infTy', hdArg, hinfRep, hargTy⟩ :=
                      inferM_sound hE hkE hka hs1 hΔPv hctx hρP (envTyped_id hΔPv) hi2 rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                    rw [expr_instL_param_subst_id] at hargTy
                    have ⟨uInf, hinfSort⟩ := hargTy.regular
                    -- Convert `vInfTy ≡ vExpTy`
                    obtain ⟨hs3, hconvPost⟩ := convM_sound hE hkE hka hs2 hc3
                    have hconvDef := hconvPost rfl hΔPv hctx hinfRep hrExpRep hinfSort hrExpEq.right
                    have hargAtVal : E_F[ΔP_val] ⊢ arg' : (A{lsAux}).subst σ_val :=
                      (TypeEq.ofDefEq hconvDef |>.trans (.ofDefEq hrExpEq.symm)).conv hargTy
                    have hargAtSyn_v : E_F[ΔP_val] ⊢ arg' : (A{lsAux}).subst σ_syn :=
                      (TypeEq.ofDefEq hA_syn_v.symm).conv hargAtVal
                    have hargAtSyn : E_F[ΔP_syn] ⊢ arg' : (A{lsAux}).subst σ_syn :=
                      hcv.toLeft hargAtSyn_v
                    -- Evaluate `kArg` to `vArg` representing `arg_v'`
                    obtain ⟨hs4, argV', hargVRep, hdefArg⟩ := evalM_sound hE hkE hka hs3 hΔPv hdArg hρP he4
                    rw [expr_instL_param_subst_id] at hdefArg
                    have hargEqV : E_F[ΔP_val] ⊢ arg' ≡ argV' : (A{lsAux}).subst σ_val :=
                      hdefArg _ hargAtVal
                    -- Extend `σ_syn`, `σ_val`, and `EnvRep` for the recursive call
                    have hwkSnocS : Subst.wk.comp (Fin.snoc σ_syn arg' : Subst ζF ℓ (k + 1) np) = σ_syn :=
                      funext fun u => by simp [Fin.snoc_castSucc]
                    have hwkSnocV : Subst.wk.comp (Fin.snoc σ_val argV' : Subst ζF ℓ (k + 1) np) = σ_val :=
                      funext fun u => by simp [Fin.snoc_castSucc]
                    have hσs' : E_F[ΔP_syn] ⊢ (Fin.snoc σ_syn arg' : Subst ζF ℓ (k + 1) np) ⊣ (Δpref.snoc A){lsAux} := by
                      intro v
                      cases v using Fin.lastCases with
                      | last =>
                        rw [← Ctx.get_instL, Ctx.get_last, Expr.instL_wk, Expr.wk_subst, hwkSnocS, Fin.snoc_last]
                        exact hargAtSyn
                      | cast w =>
                        have hget : (Δpref.snoc A).get w.castSucc = (Δpref.get w).wk := by
                          simp [Ctx.get, Nat.ne_of_lt w.isLt]
                        rw [← Ctx.get_instL, hget, Expr.instL_wk, Expr.wk_subst, hwkSnocS, Ctx.get_instL, Fin.snoc_castSucc]
                        exact hσs w
                    have hσv' : E_F[ΔP_val] ⊢ (Fin.snoc σ_val argV' : Subst ζF ℓ (k + 1) np) ⊣ (Δpref.snoc A){lsAux} := by
                      intro v
                      cases v using Fin.lastCases with
                      | last =>
                        rw [← Ctx.get_instL, Ctx.get_last, Expr.instL_wk, Expr.wk_subst, hwkSnocV, Fin.snoc_last]
                        exact hargEqV.right
                      | cast w =>
                        have hget : (Δpref.snoc A).get w.castSucc = (Δpref.get w).wk := by
                          simp [Ctx.get, Nat.ne_of_lt w.isLt]
                        rw [← Ctx.get_instL, hget, Expr.instL_wk, Expr.wk_subst, hwkSnocV, Ctx.get_instL, Fin.snoc_castSucc]
                        exact hσv w
                    have hσEq' : ∀ v : Var (k + 1),
                        E_F[ΔP_val] ⊢ (Fin.snoc σ_syn arg' : Subst ζF ℓ (k + 1) np) v ≡
                          (Fin.snoc σ_val argV' : Subst ζF ℓ (k + 1) np) v :
                          (((Δpref.snoc A).get v){lsAux}).subst (Fin.snoc σ_val argV' : Subst ζF ℓ (k + 1) np) := by
                      intro v
                      cases v using Fin.lastCases with
                      | last =>
                        rw [Ctx.get_last, Expr.instL_wk, Expr.wk_subst, hwkSnocV, Fin.snoc_last, Fin.snoc_last]
                        exact hargEqV
                      | cast w =>
                        have hget : (Δpref.snoc A).get w.castSucc = (Δpref.get w).wk := by
                          simp [Ctx.get, Nat.ne_of_lt w.isLt]
                        rw [hget, Expr.instL_wk, Expr.wk_subst, hwkSnocV, Fin.snoc_castSucc, Fin.snoc_castSucc]
                        exact hσEq w
                    have hρDs' : EnvRep E_F ΔP_val (VEnv.mk auxFls (vArg :: vDs)) rlsAux (Fin.snoc σ_val argV') := by
                      cases hρDs with | mk hls hdls hvs hdvs =>
                      refine .mk (by simpa [VEnv.levels_mk] using hls)
                        (fun i => by simpa [VEnv.levels_mk] using hdls i)
                        (by simp [VEnv.values_mk] at hvs ⊢; omega) fun idx hidx => ?_
                      simp only [VEnv.values_mk]
                      cases idx with
                      | zero =>
                        simp only [List.getElem_cons_zero]
                        have hfin : (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp)
                        rw [hfin, Fin.snoc_last]; exact hargVRep
                      | succ j =>
                        simp only [List.getElem_cons_succ]
                        have hj : j < k := by omega
                        have hfin : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Var (k + 1)) =
                            (⟨k - 1 - j, by omega⟩ : Var k).castSucc := Fin.ext (by simp; omega)
                        rw [hfin, Fin.snoc_castSucc]
                        simpa [VEnv.values_mk] using hdvs j hj
                    have hlenEq : k + (kExp :: kRest).length = (k + 1) + kRest.length := by simp; omega
                    have hDenTail : KTele.Denotes E_F ℓC (k + 1) (k + (kExp :: kRest).length) kRest.toArray Δtail := by
                      refine ⟨by simp; omega, fun j hj => ?_⟩
                      have hj' : j < kRest.toArray.size := by simp at hj ⊢; omega
                      have h1 := hΔden.entries (j + 1) (by simp at hj ⊢; omega)
                      have h2 := Ctx.entry_append_right (Tele.nil.snoc A) Δtail
                        (by omega : k ≤ k + (j + 1)) (by omega : k + 1 ≤ k + (j + 1)) (by omega)
                      have htr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1' : k + 1 ≤ m₁) (h2' : m₁ < k + (kExp :: kRest).length),
                          KExpr.Denotes E_F ℓC m₁ (kRest.toArray[j]'hj') (Δtail.entry h1' h2') →
                          KExpr.Denotes E_F ℓC m₂ (kRest.toArray[j]'hj') (Δtail.entry (hm ▸ h1') (hm ▸ h2')) := by
                        rintro _ _ rfl _ _ hx; exact hx
                      have h1' : KExpr.Denotes E_F ℓC (k + (j + 1)) (kRest.toArray[j]'hj')
                          (((Tele.nil.snoc A) ++ Δtail).entry (by omega : k ≤ k + (j + 1)) (by omega)) := by
                        simpa [hΔeq] using h1
                      rw [h2] at h1'
                      exact htr (by omega) _ _ h1'
                    have hcastTail : ∀ {b : Nat} (hb : b = (k + 1) + kRest.length) (Δt : Ctx ζF ℓC (k + 1) b),
                        KTele.Denotes E_F ℓC (k + 1) b kRest.toArray Δt →
                        E_F[(Δpref.snoc A) ++ Δt] ⊢ ok →
                        StoreInv E_F ℓ s' ∧
                        DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rlsAux j⟧) (Fin.snoc σ_syn arg') (kRest.zip aRest) := by
                      rintro _ rfl Δt hdt hwft
                      exact checkDroppedArgsInF_sound hE hkE hka hΔPs hΔPv hctx hcv hρP hauxSz hauxDen
                        hs4 (by simp at hlen; omega) hdt hwft hσs' hσv' hσEq' hρDs' h
                    obtain ⟨hs', hdropRest⟩ := hcastTail hlenEq Δtail hDenTail hwfPrefA
                    exact ⟨hs', A, arg', hdExp, hdArg, hargAtSyn, hdropRest⟩
        | _ => cases h

private theorem pushPrimaryFormersF_sound {ζ : Sigs} {E : Env ζ} {ka : KAccel}
    {fuel ℓ p0 : Nat} {kParams : Array KExpr} {kIndices : Array (Array KExpr)}
    {blockLevel : FLevel} :
    ∀ {s : Nat} {types : List Export.InductiveType} {kECur kEF : KEnv}
      {tabCur tabF : Std.HashMap Name KBinding},
      kECur.size = p0 + s →
      EnvWF E → KEnv.Denotes kECur E → ka.Valid E →
      (types.map (·.name)).Nodup →
      pushPrimaryFormersF fuel ka ℓ kParams kIndices blockLevel p0 s types kECur tabCur = .ok (kEF, tabF) →
      ∃ (ζF : Sigs) (E_F : Env ζF) (_ : Env.Prefix E E_F),
        EnvWF E_F ∧ KEnv.Denotes kEF E_F ∧ ka.Valid E_F ∧
        kEF.size = p0 + s + types.length ∧
        (∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
          tabF.get? ty.name = some (.const (p0 + s + i) ℓ))
  | s, List.nil, kECur, kEF, tabCur, tabF, hsz, hE, hkE, hka, _, h => by
    unfold pushPrimaryFormersF at h; injection h with hp; cases hp
    exact ⟨ζ, E, .refl, hE, hkE, hka, by omega, fun _ _ hi => by cases hi⟩
  | s, ty :: rest, kECur, kEF, tabCur, tabF, hsz, hE, hkE, hka, hnd, h => by
    unfold pushPrimaryFormersF at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hidx : kIndices[s]? with
    | none => rw [hidx] at h; cases h
    | some idxTele =>
      rw [hidx] at h; dsimp only at h
      cases hck : checkDecl fuel kECur (KDecl.axiom ℓ (kPiTele kParams (kPiTele idxTele (.sort blockLevel)))) ka with
      | none => rw [hck] at h; cases h
      | some kENext =>
        rw [hck] at h; dsimp only at h
        obtain ⟨_, entry, ke, hpush, _, _, hwf1, hden1, _⟩ := checkDecl_sound hE hkE hka hck
        have hka1 : ka.Valid (E.snoc entry) := hka.map (.step .refl)
        have hsz1 : kENext.size = p0 + (s + 1) := by rw [hpush, Array.size_push]; omega
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnotInRest, hrestNd⟩ := hnd
        obtain ⟨ζF, E_F, hpreF, hwfF, hdenF, hkaF, hszF, htabF⟩ :=
          pushPrimaryFormersF_sound hsz1 hwf1 hden1 hka1 hrestNd h
        refine ⟨ζF, E_F, (Env.Prefix.step Env.Prefix.refl).trans hpreF, hwfF, hdenF, hkaF, by simp; omega, fun i ty0 hi => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          have hpres : ∀ {s' : Nat} {ts : List Export.InductiveType} {kE0 kE1 : KEnv}
              {t0 t1 : Std.HashMap Name KBinding},
              ty.name ∉ ts.map (·.name) →
              pushPrimaryFormersF fuel ka ℓ kParams kIndices blockLevel p0 s' ts kE0 t0 = .ok (kE1, t1) →
              t1.get? ty.name = t0.get? ty.name := by
            intro s' ts
            induction ts generalizing s' with
            | nil => intro _ _ _ _ _ hp; unfold pushPrimaryFormersF at hp; injection hp with hp'; cases hp'; rfl
            | cons t' rs ih =>
              intro kE0 kE1 t0 t1 hnot hp
              unfold pushPrimaryFormersF at hp
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at hp
              cases hi' : kIndices[s']? with
              | none => rw [hi'] at hp; cases hp
              | some _ =>
                rw [hi'] at hp; dsimp only at hp
                cases hc' : checkDecl fuel kE0 _ ka with
                | none => rw [hc'] at hp; cases hp
                | some kE' =>
                  rw [hc'] at hp; dsimp only at hp
                  simp only [List.map_cons, List.mem_cons, not_or] at hnot
                  rw [ih hnot.2 hp, hashMap_get?_insert_ne t0 (Ne.symm hnot.1)]
          rw [hpres hnotInRest h, hashMap_get?_insert_self]
          simp
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using htabF i ty0 hi

private theorem translateAuxParams_sound {st stFPrimary : RawState} {lps : List Name}
    {selfSorts : List (Name × Nat × Nat)} {p0 nparams : Nat} {nindicesArr : Array Nat} :
    ∀ {ds : List Export.Expr} {accF accKI paramsF paramsKI : Array KExpr},
      translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr ds accF accKI =
        .ok (paramsF, paramsKI) →
      paramsF.size = accF.size + ds.length ∧
      (∀ (j : Nat) (hj : j < ds.length),
        ∃ kdF, paramsF[accF.size + j]? = some kdF ∧
          translateExportExpr stFPrimary lps List.nil false none nparams ds[j] = .ok kdF)
  | List.nil, accF, _, paramsF, _, h => by
    unfold translateAuxParams at h; injection h with hp; cases hp
    exact ⟨by simp, fun _ hj => by cases hj⟩
  | d :: rest, accF, accKI, paramsF, paramsKI, h => by
    unfold translateAuxParams at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases h1 : translateExportExpr stFPrimary lps List.nil false none nparams d with
    | error _ => rw [h1] at h; cases h
    | «ok» kdF =>
      rw [h1] at h; dsimp only at h
      cases h2 : translateExportExpr st lps selfSorts true none nparams d with
      | error _ => rw [h2] at h; cases h
      | «ok» kdKI0 =>
        rw [h2] at h; dsimp only at h
        cases h3 : saturateAllInds st.kE p0 nparams nindicesArr kdKI0 with
        | error _ => rw [h3] at h; cases h
        | «ok» kdKI =>
          rw [h3] at h; dsimp only at h
          obtain ⟨hsz, hrest⟩ := translateAuxParams_sound h
          have hmono : ∀ {ds' : List Export.Expr} {aF aKI pF pKI : Array KExpr},
              translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr ds' aF aKI = .ok (pF, pKI) →
              ∀ (i : Nat) (x : KExpr), aF[i]? = some x → pF[i]? = some x := by
            intro ds'
            induction ds' with
            | nil => intro _ _ _ _ hp i x hx; unfold translateAuxParams at hp; injection hp with hp'; cases hp'; exact hx
            | cons d' rs ih =>
              intro aF aKI pF pKI hp i x hx
              unfold translateAuxParams at hp
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at hp
              cases ht1 : translateExportExpr stFPrimary lps List.nil false none nparams d' with
              | error _ => rw [ht1] at hp; cases hp
              | «ok» _ =>
                rw [ht1] at hp; dsimp only at hp
                cases ht2 : translateExportExpr st lps selfSorts true none nparams d' with
                | error _ => rw [ht2] at hp; cases hp
                | «ok» _ =>
                  rw [ht2] at hp; dsimp only at hp
                  cases ht3 : saturateAllInds st.kE p0 nparams nindicesArr _ with
                  | error _ => rw [ht3] at hp; cases hp
                  | «ok» _ =>
                    rw [ht3] at hp; dsimp only at hp
                    exact ih hp i x (array_getElem?_push_of_some hx)
          refine ⟨by simp at hsz ⊢; omega, fun j hj => ?_⟩
          cases j with
          | zero =>
            refine ⟨kdF, ?_, h1⟩
            exact hmono h accF.size kdF (by simp)
          | succ j =>
            simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 j] using hrest j (Nat.lt_of_succ_lt_succ hj)

private theorem pushAuxFormersFTemp_sound {ζ₀ ζF : Sigs} {E₀ : Env ζ₀} {E_F : Env ζF}
    {st stFPrimary : RawState} {lps : List Name} {selfSorts : List (Name × Nat × Nat)}
    {p0 numPrim nparams : Nat} {kParams : Array KExpr} {nindicesArr : Array Nat}
    {ΔP_syn ΔP_val : Ctx ζF lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀)
    (hpre0F : Env.Prefix E₀ E_F)
    (hEF : EnvWF E_F) (hkEF : KEnv.Denotes stFPrimary.kE E_F) (hkaF : stFPrimary.ka.Valid E_F)
    (hΔPs : E_F[ΔP_syn] ⊢ ok) (hΔPv : E_F[ΔP_val] ⊢ ok)
    (hctxF : VCtxRep E_F ΔP_val pCtxF) (hcvF : CtxConv E_F ΔP_syn ΔP_val)
    (hρPF : EnvRep E_F ΔP_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id) :
    ∀ {ζ : Sigs} {E : Env ζ} {a : Nat} {keys : List RawAuxKey} {kECur : KEnv}
      {tabCur : Std.HashMap Name KBinding}
      {fSt : Store} {specsAcc specsOut : Array AuxKSpec} {stFtemp : RawState},
      EnvWF E → KEnv.Denotes kECur E → st.ka.Valid E → StoreInv E_F lps.length fSt →
      pushAuxFormersFTemp st stFPrimary lps selfSorts p0 numPrim nparams kParams nindicesArr
        pCtxF pVsF a keys kECur tabCur fSt specsAcc = .ok (stFtemp, specsOut) →
      ∃ (ζFt : Sigs) (E_Ft : Env ζFt) (_ : Env.Prefix E E_Ft),
        EnvWF E_Ft ∧ KEnv.Denotes stFtemp.kE E_Ft ∧ st.ka.Valid E_Ft ∧
        stFtemp.ka = st.ka ∧
        stFtemp.kE.size = kECur.size + keys.length ∧
        specsOut.size = specsAcc.size + keys.length ∧
        (∀ (i : Nat) (hi : i < keys.length),
          let key := keys[i]
          ∃ (kIa : KInductive) (spec : AuxKSpec)
            (rlsAux : Fin kIa.nlevels → RawLevel lps.length) (hlsSz : spec.levels.size = kIa.nlevels),
            st.kE[key.containerPos]? = some (.inductive kIa) ∧
            specsOut[specsAcc.size + i]? = some spec ∧
            spec.containerPos = key.containerPos ∧
            spec.sort = key.sort ∧
            (∀ j : Fin kIa.nlevels, FLevel.Denotes (spec.levels[j.val]'(hlsSz.symm ▸ j.isLt)) (rlsAux j)) ∧
            spec.paramsInF.size = kIa.params.size ∧
            (∀ j (hj : j < key.params.length),
              ∃ kdF, spec.paramsInF[j]? = some kdF ∧
                translateExportExpr stFPrimary lps List.nil false none nparams (key.params[j]) = .ok kdF) ∧
            DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rlsAux j⟧) Fin.elim0
              (kIa.params.toList.zip spec.paramsInF.toList))
  | ζ, E, _, List.nil, kECur, tabCur, _, specsAcc, specsOut, stFtemp, hE, hkE, hka, _, h => by
    unfold pushAuxFormersFTemp at h; injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨ζ, E, .refl, hE, hkE, hka, rfl, by simp, by simp, fun _ hi => by cases hi⟩
  | ζ, E, a, key :: rest, kECur, tabCur, fSt, specsAcc, specsOut, stFtemp, hE, hkE, hka, hfSt, h => by
    unfold pushAuxFormersFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hkIa : st.kE[key.containerPos]? with
    | none => rw [hkIa] at h; cases h
    | some ent =>
      cases ent with
      | «inductive» kIa =>
        rw [hkIa] at h; dsimp only at h
        cases hidxA : kIa.indices[key.sort]? with
        | none => rw [hidxA] at h; cases h
        | some idxTeleA =>
          rw [hidxA] at h; dsimp only at h
          cases hfls : translateExportLevels lps key.levels with
          | error _ => rw [hfls] at h; cases h
          | «ok» auxFls =>
            rw [hfls] at h; dsimp only at h
            split at h; swap; · cases h
            rename_i harity
            simp only [Bool.and_eq_true, beq_iff_eq] at harity
            obtain ⟨hflsSz, hpmLen⟩ := harity
            cases htr : translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr key.params #[] #[] with
            | error _ => rw [htr] at h; cases h
            | «ok» trPair =>
              rcases trPair with ⟨paramsInF, paramsForKI⟩
              rw [htr] at h; dsimp only at h
              cases hdrop : checkDroppedArgsInF stFPrimary.kE stFPrimary.ka lps.length st.fuel pCtxF pVsF auxFls
                  (kIa.params.toList.zip paramsInF.toList) List.nil fSt with
              | error _ => rw [hdrop] at h; cases h
              | «ok» fSt' =>
                rw [hdrop] at h; dsimp only at h
                cases hck : checkDecl st.fuel kECur (KDecl.axiom lps.length _) st.ka with
                | none => rw [hck] at h; cases h
                | some kENext =>
                  rw [hck] at h; dsimp only at h
                  obtain ⟨_, entry, ke, hpush, _, _, hwf1, hden1, _⟩ := checkDecl_sound hE hkE hka hck
                  have hka1 : st.ka.Valid (E.snoc entry) := hka.map (.step .refl)
                  obtain ⟨hpfSz, hpfTr⟩ := translateAuxParams_sound htr
                  -- Extract `rlsAux` from `translateExportLevels` and `DroppedArgsTypedInF` from `checkDroppedArgsInF_sound`
                  have hflDenAll := translateExportLevels_denotes hfls
                  choose rlsAux hrlsAux using fun j : Fin kIa.nlevels =>
                    hflDenAll j.val (hflsSz.symm ▸ j.isLt)
                  obtain ⟨ιa, ηa, hlua, hdena⟩ := hkE₀.getInd hkIa
                  have hnlEq : kIa.nlevels = ιa.nlevels := hdena.nlevelsEq
                  have hnpEq : kIa.params.size = ιa.nparams := by have := hdena.params.size; omega
                  have hParamWF0 : E₀[(E₀.get ηa).block.params] ⊢ ok := by
                    simpa using (hE₀.inductiveWF ηa).params.appendCtxWF .nil
                  have hParamWFF : E_F[(E₀.get ηa).block.params.map hpre0F.sigs] ⊢ ok :=
                    CtxWF.map hpre0F hParamWF0
                  have hParamDenF : KTele.Denotes E_F ιa.nlevels 0 ιa.nparams kIa.params
                      ((E₀.get ηa).block.params.map hpre0F.sigs) := hdena.params.map hpre0F
                  have hdropPair : StoreInv E_F lps.length fSt' ∧
                      DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rlsAux j⟧) Fin.elim0
                        (kIa.params.toList.zip paramsInF.toList) := by
                    have hcast : ∀ {ℓ₁ ℓ₂ np₁ np₂ : Nat} (hℓ : ℓ₁ = ℓ₂) (hnp : np₁ = np₂)
                        (rls1 : Fin ℓ₁ → RawLevel lps.length)
                        (rls2 : Fin ℓ₂ → RawLevel lps.length)
                        (hrEq : ∀ j : Fin ℓ₁, rls1 j = rls2 (j.cast hℓ))
                        (Δa : Ctx ζF ℓ₁ 0 np₁) (hsz1 : auxFls.size = ℓ₁),
                        (∀ j : Fin ℓ₁, FLevel.Denotes (auxFls[j.val]'(hsz1.symm ▸ j.isLt)) (rls1 j)) →
                        KTele.Denotes E_F ℓ₁ 0 np₁ kIa.params Δa →
                        E_F[Δa] ⊢ ok →
                        np₁ = kIa.params.toList.length →
                        StoreInv E_F lps.length fSt' ∧
                        DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rls2 j⟧) Fin.elim0
                          (kIa.params.toList.zip paramsInF.toList) := by
                      rintro ℓ₁ _ np₁ _ rfl rfl rls1 rls2 hrEq Δa hsz1 hdn1 htd hwf hnpl
                      have hrFun : rls1 = rls2 := funext fun j => hrEq j
                      subst hrFun
                      have hcastL : ∀ {n' : Nat} (hn' : n' = 0 + kIa.params.toList.length)
                          (Δ0 : Ctx ζF ℓ₁ 0 n'),
                          KTele.Denotes E_F ℓ₁ 0 n' kIa.params Δ0 → E_F[Δ0] ⊢ ok →
                          StoreInv E_F lps.length fSt' ∧
                          DroppedArgsTypedInF E_F ΔP_syn (fun j => ⟦rls1 j⟧) Fin.elim0
                            (kIa.params.toList.zip paramsInF.toList) := by
                        rintro _ rfl Δ0 htd0 hwf0
                        have hρ0 : EnvRep E_F ΔP_val (VEnv.mk auxFls List.nil) rls1 Fin.elim0 :=
                          .mk hsz1 hdn1 rfl (fun _ hi => absurd hi (by omega))
                        exact checkDroppedArgsInF_sound hEF hkEF hkaF hΔPs hΔPv hctxF hcvF hρPF
                          hsz1 hdn1 (Δpref := .nil) hfSt (by simp at hpfSz ⊢; omega) (by simpa using htd0)
                          (by simpa using hwf0) (fun v => v.elim0) (fun v => v.elim0)
                          (fun v => v.elim0) hρ0 hdrop
                      exact hcastL (by omega) Δa htd hwf
                    exact hcast hnlEq.symm hnpEq.symm
                      (fun j => rlsAux (j.cast hnlEq.symm)) rlsAux (fun j => by simp)
                      ((E₀.get ηa).block.params.map hpre0F.sigs)
                      (hflsSz.trans hnlEq) (fun j => by simpa using hrlsAux (j.cast hnlEq.symm))
                      hParamDenF hParamWFF (by simp [hnpEq])
                  obtain ⟨hfSt', hDropped⟩ := hdropPair
                  obtain ⟨ζFt, E_Ft, hpreFt, hwfFt, hdenFt, hkaFt, hkaEqFt, hszFt, hspSz, hrest⟩ :=
                    pushAuxFormersFTemp_sound hE₀ hkE₀ hpre0F hEF hkEF hkaF hΔPs hΔPv hctxF hcvF hρPF
                      hwf1 hden1 hka1 hfSt' h
                  have hspecMono : ∀ {a' : Nat} {ks : List RawAuxKey} {kE0 : KEnv} {t0 : Std.HashMap Name KBinding}
                      {fs0 : Store} {sp0 sp1 : Array AuxKSpec} {stOut : RawState},
                      pushAuxFormersFTemp st stFPrimary lps selfSorts p0 numPrim nparams kParams nindicesArr
                        pCtxF pVsF a' ks kE0 t0 fs0 sp0 = .ok (stOut, sp1) →
                      ∀ (i : Nat) (x : AuxKSpec), sp0[i]? = some x → sp1[i]? = some x := by
                    intro a' ks
                    induction ks generalizing a' with
                    | nil =>
                      intro _ _ _ _ _ _ hp i x hx
                      unfold pushAuxFormersFTemp at hp; injection hp with hp'
                      obtain ⟨_, rfl⟩ := Prod.mk.inj hp'; exact hx
                    | cons k' rs ih =>
                      intro kE0 t0 fs0 sp0 sp1 stOut hp i x hx
                      unfold pushAuxFormersFTemp at hp
                      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at hp
                      cases hk' : st.kE[k'.containerPos]? with
                      | none => rw [hk'] at hp; cases hp
                      | some ent' =>
                        cases ent' with
                        | «inductive» kIa' =>
                          rw [hk'] at hp; dsimp only at hp
                          cases hix' : kIa'.indices[k'.sort]? with
                          | none => rw [hix'] at hp; cases hp
                          | some _ =>
                            rw [hix'] at hp; dsimp only at hp
                            cases hfls' : translateExportLevels lps k'.levels with
                            | error _ => rw [hfls'] at hp; cases hp
                            | «ok» _ =>
                              rw [hfls'] at hp; dsimp only at hp
                              split at hp; swap; · cases hp
                              cases htr' : translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr k'.params #[] #[] with
                              | error _ => rw [htr'] at hp; cases hp
                              | «ok» _ =>
                                rw [htr'] at hp; dsimp only at hp
                                cases hd' : checkDroppedArgsInF stFPrimary.kE stFPrimary.ka lps.length st.fuel pCtxF pVsF _ _ List.nil fs0 with
                                | error _ => rw [hd'] at hp; cases hp
                                | «ok» _ =>
                                  rw [hd'] at hp; dsimp only at hp
                                  cases hc' : checkDecl st.fuel kE0 (KDecl.axiom lps.length _) st.ka with
                                  | none => rw [hc'] at hp; cases hp
                                  | some _ =>
                                    rw [hc'] at hp; dsimp only at hp
                                    exact ih hp i x (array_getElem?_push_of_some hx)
                        | _ => rw [hk'] at hp; cases hp
                  refine ⟨ζFt, E_Ft, (Env.Prefix.step Env.Prefix.refl).trans hpreFt, hwfFt, hdenFt, hkaFt, hkaEqFt,
                    by rw [hpush, Array.size_push] at hszFt; simp; omega,
                    by simp at hspSz ⊢; omega, fun i hi => ?_⟩
                  cases i with
                  | zero =>
                    let sp0 : AuxKSpec := {
                      containerPos := key.containerPos, sort := key.sort, levels := auxFls,
                      paramsInF := paramsInF, paramsForKI := paramsForKI, nindices := idxTeleA.size,
                      level := kIa.level.inst auxFls
                    }
                    refine ⟨kIa, sp0, rlsAux, hflsSz, hkIa, ?_, rfl, rfl, hrlsAux,
                      by simp [sp0] at hpfSz ⊢; omega,
                      fun j hj => by simpa [sp0] using hpfTr j hj, hDropped⟩
                    exact hspecMono h specsAcc.size sp0 (by simp [sp0])
                  | succ i =>
                    simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i] using hrest i (Nat.lt_of_succ_lt_succ hi)
      | _ => rw [hkIa] at h; cases h

theorem buildFTempEnv_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st : RawState}
    {first : Export.InductiveType} {kParams : Array KExpr} {kIndices : Array (Array KExpr)}
    {blockLevel : FLevel} {types : List Export.InductiveType} {auxQueue : Array RawAuxKey}
    {stFPrimary stFtemp : RawState} {auxKSpecs : Array AuxKSpec}
    {ΔP₀ : Ctx ζ₀ first.levelParams.length 0 first.numParams}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (hsortNd : (types.map (·.name)).Nodup)
    (hnp : kParams.size = first.numParams)
    (hΔP₀den : KTele.Denotes E₀ first.levelParams.length 0 first.numParams kParams ΔP₀)
    (hΔP₀wf : E₀[ΔP₀] ⊢ ok)
    (h : buildFTempEnv st first kParams kIndices blockLevel types auxQueue = .ok (stFPrimary, stFtemp, auxKSpecs)) :
    ∃ (ζF : Sigs) (E_F : Env ζF) (ζFt : Sigs) (E_Ft : Env ζFt)
      (ΔP_F : Ctx ζF first.levelParams.length 0 first.numParams)
      (_ : Env.Prefix E₀ E_F) (_ : Env.Prefix E_F E_Ft),
      EnvWF E_F ∧ KEnv.Denotes stFPrimary.kE E_F ∧ st.ka.Valid E_F ∧
      stFPrimary.ka = st.ka ∧
      stFPrimary.kE.size = st.kE.size + types.length ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        stFPrimary.table.get? ty.name = some (.const (st.kE.size + s) first.levelParams.length)) ∧
      KTele.Denotes E_F first.levelParams.length 0 first.numParams kParams ΔP_F ∧
      E_F[ΔP_F] ⊢ ok ∧
      EnvWF E_Ft ∧ KEnv.Denotes stFtemp.kE E_Ft ∧ st.ka.Valid E_Ft ∧
      stFtemp.ka = st.ka ∧
      stFtemp.kE.size = st.kE.size + types.length + auxQueue.size ∧
      auxKSpecs.size = auxQueue.size ∧
      (∀ (a : Nat) (ha : a < auxQueue.size),
        let key := auxQueue[a]
        ∃ (kIa : KInductive) (spec : AuxKSpec)
          (rlsAux : Fin kIa.nlevels → RawLevel first.levelParams.length) (hlsSz : spec.levels.size = kIa.nlevels),
          st.kE[key.containerPos]? = some (.inductive kIa) ∧
          auxKSpecs[a]? = some spec ∧
          spec.containerPos = key.containerPos ∧
          spec.sort = key.sort ∧
          (∀ j : Fin kIa.nlevels, FLevel.Denotes (spec.levels[j.val]'(hlsSz.symm ▸ j.isLt)) (rlsAux j)) ∧
          spec.paramsInF.size = kIa.params.size ∧
          (∀ j (hj : j < key.params.length),
            ∃ kdF, spec.paramsInF[j]? = some kdF ∧
              translateExportExpr stFPrimary first.levelParams List.nil false none first.numParams (key.params[j]) = .ok kdF) ∧
          DroppedArgsTypedInF E_F ΔP_F (fun j => ⟦rlsAux j⟧) Fin.elim0
            (kIa.params.toList.zip spec.paramsInF.toList)) := by
  unfold buildFTempEnv at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hp : pushPrimaryFormersF st.fuel st.ka first.levelParams.length kParams kIndices blockLevel
      st.kE.size 0 types st.kE st.table with
  | error _ => rw [hp] at h; cases h
  | «ok» pF =>
    rcases pF with ⟨kEF, tabF⟩; rw [hp] at h; dsimp only at h
    cases hev : evalParamTeleInEnv kEF st.ka first.levelParams.length st.fuel 0 kParams.toList VCtx.empty List.nil Store.empty with
    | error _ => rw [hev] at h; cases h
    | «ok» evP =>
      rcases evP with ⟨pCtxF, pVsF, fSt⟩; rw [hev] at h; dsimp only at h
      cases haux : pushAuxFormersFTemp st { st with kE := kEF, table := tabF } first.levelParams
          ((types.map (·.name)).zipIdx.map fun (nm, s) => (nm, st.kE.size, s))
          st.kE.size types.length first.numParams kParams (kIndices.map Array.size)
          pCtxF pVsF 0 auxQueue.toList kEF tabF fSt #[] with
      | error _ => rw [haux] at h; cases h
      | «ok» auxP =>
        rcases auxP with ⟨stFt, specs⟩; rw [haux] at h
        injection h with hres
        rcases Prod.mk.inj hres with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨h3, h4⟩
        subst h1; subst h3; subst h4
        obtain ⟨ζF, E_F, hpre0F, hwfF, hdenF, hkaF, hszF, htabF⟩ :=
          pushPrimaryFormersF_sound (by omega) hE₀ hkE₀ hka₀ hsortNd hp
        let ΔP_F : Ctx ζF first.levelParams.length 0 first.numParams := ΔP₀.map hpre0F.sigs
        have hΔPFden : KTele.Denotes E_F first.levelParams.length 0 first.numParams kParams ΔP_F :=
          hΔP₀den.map hpre0F
        have hΔPFwf : E_F[ΔP_F] ⊢ ok := CtxWF.map hpre0F hΔP₀wf
        have hEvP : StoreInv E_F first.levelParams.length fSt ∧
            ∃ ΔP_val : Ctx ζF first.levelParams.length 0 first.numParams,
              E_F[ΔP_val] ⊢ ok ∧
              VCtxRep E_F ΔP_val pCtxF ∧
              CtxConv E_F ΔP_F ΔP_val ∧
              EnvRep E_F ΔP_val (VEnv.mk (FLevel.params first.levelParams.length) pVsF) RawLevel.param Subst.id := by
          have hcast : ∀ {n' : Nat} (hn' : n' = 0 + kParams.toList.length)
              (Δs : Ctx ζF first.levelParams.length 0 n'),
              KTele.Denotes E_F first.levelParams.length 0 n' kParams Δs →
              E_F[Δs] ⊢ ok →
              StoreInv E_F first.levelParams.length fSt ∧
              ∃ Δv : Ctx ζF first.levelParams.length 0 n',
                E_F[Δv] ⊢ ok ∧
                VCtxRep E_F Δv pCtxF ∧
                CtxConv E_F Δs Δv ∧
                EnvRep E_F Δv (VEnv.mk (FLevel.params first.levelParams.length) pVsF) RawLevel.param Subst.id := by
            rintro _ rfl Δs htd hwf
            obtain ⟨hs1, Γv, h1, h2, h3, h4⟩ := evalParamTeleInEnv_sound hwfF hdenF hkaF
              (StoreInv.empty E_F _) .nil .nil .empty .nil envRep_params_nil
              (by simpa using htd) (by simpa using hwf) hev
            exact ⟨hs1, Γv, h1, h2, by simpa using h3, h4⟩
          exact hcast (by simp; omega) ΔP_F hΔPFden hΔPFwf
        obtain ⟨hfSt, ΔP_val, hΔPv, hctxF, hcvF, hρPF⟩ := hEvP
        obtain ⟨ζFt, E_Ft, hpreFFt, hwfFt, hdenFt, hkaFt, hkaEqFt, hszFt, hspSz, hspecs⟩ :=
          pushAuxFormersFTemp_sound (stFPrimary := { st with kE := kEF, table := tabF })
            hE₀ hkE₀ hpre0F hwfF hdenF hkaF hΔPFwf hΔPv hctxF hcvF hρPF
            hwfF hdenF hkaF hfSt haux
        refine ⟨ζF, E_F, ζFt, E_Ft, ΔP_F, hpre0F, hpreFFt, hwfF, hdenF, hkaF, rfl, by omega,
          fun s ty hs => by simpa using htabF s ty hs,
          hΔPFden, hΔPFwf,
          hwfFt, hdenFt, hkaFt, hkaEqFt, by simp at hszFt ⊢; omega, by simp at hspSz ⊢; omega,
          fun a ha => by simpa using hspecs a ha⟩

theorem checkCtorsInF_sound {ζF : Sigs} {E_F : Env ζF} {stFPrimary : RawState} {ℓ : Nat}
    {ctors : List Export.Constructor}
    (hEF : EnvWF E_F) (hkEF : KEnv.Denotes stFPrimary.kE E_F) (hkaF : stFPrimary.ka.Valid E_F)
    (h : checkCtorsInF stFPrimary ℓ ctors = .ok ()) :
    ∀ c ∈ ctors,
      ∃ (kctyF : KExpr) (ctyF : Expr ζF ℓ 0) (uF : Level ℓ),
        translateExportExpr stFPrimary c.levelParams List.nil false none 0 c.type = .ok kctyF ∧
        KExpr.Denotes E_F ℓ 0 kctyF ctyF ∧
        E_F[.nil] ⊢ ctyF : .sort uF := by
  induction ctors with
  | nil => intro _ hc; cases hc
  | cons ctor rest ih =>
    unfold checkCtorsInF at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases htr : translateExportExpr stFPrimary ctor.levelParams List.nil false none 0 ctor.type with
    | error _ => rw [htr] at h; cases h
    | «ok» kctyF =>
      rw [htr] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcl
      intro c hc
      cases hc with
      | head =>
        obtain ⟨ctyF, uF, hd, hts⟩ := checkKClosedType_sound hEF hkEF hkaF hcl
        exact ⟨kctyF, ctyF, uF, htr, hd, hts⟩
      | tail _ hc' => exact ih h c hc'

private theorem pushSortCtorsInC_sound {ζ : Sigs} {E : Env ζ} {stFPrimary : RawState}
    {ctors : List Export.Constructor} {ℓ s : Nat} :
    ∀ {c : Nat} {cnames : List Name} {kECur kEOut : KEnv}
      {tabCur tabOut : Std.HashMap Name KBinding} {fmCur fmOut : Std.HashMap (Nat × Nat) Nat},
      EnvWF E → KEnv.Denotes kECur E → stFPrimary.ka.Valid E →
      cnames.Nodup →
      pushSortCtorsInC stFPrimary ctors ℓ s c cnames kECur tabCur fmCur = .ok (kEOut, tabOut, fmOut) →
      ∃ (ζ' : Sigs) (E' : Env ζ'),
        EnvWF E' ∧ KEnv.Denotes kEOut E' ∧ stFPrimary.ka.Valid E' ∧
        (∀ nm, nm ∉ cnames → tabOut.get? nm = tabCur.get? nm) ∧
        (∀ (s' c' : Nat), s' ≠ s → fmOut.get? (s', c') = fmCur.get? (s', c')) ∧
        (∀ (i : Nat) (cn : Name), cnames[i]? = some cn →
          ∃ cPos, fmOut.get? (s, c + i) = some cPos ∧ tabOut.get? cn = some (.const cPos ℓ))
  | _, List.nil, kECur, kEOut, tabCur, tabOut, fmCur, fmOut, hE, hkE, hka, _, h => by
    unfold pushSortCtorsInC at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h3, h4⟩
    subst h1; subst h3; subst h4
    exact ⟨ζ, E, hE, hkE, hka, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ hi => by cases hi⟩
  | c, cn :: rest, kECur, kEOut, tabCur, tabOut, fmCur, fmOut, hE, hkE, hka, hnd, h => by
    unfold pushSortCtorsInC at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hfind : ctors.find? (·.name == cn) with
    | none => rw [hfind] at h; cases h
    | some ctor =>
      rw [hfind] at h; dsimp only at h
      cases htr : translateExportExpr stFPrimary ctor.levelParams List.nil false none 0 ctor.type with
      | error _ => rw [htr] at h; cases h
      | «ok» kctyF =>
        rw [htr] at h; dsimp only at h
        cases hck : checkDecl stFPrimary.fuel kECur (KDecl.axiom ℓ kctyF) stFPrimary.ka with
        | none => rw [hck] at h; cases h
        | some kENext =>
          rw [hck] at h; dsimp only at h
          obtain ⟨_, entry, _, _, _, _, hwf1, hden1, _⟩ := checkDecl_sound hE hkE hka hck
          have hka1 : stFPrimary.ka.Valid (E.snoc entry) := hka.map (.step .refl)
          rw [List.nodup_cons] at hnd
          obtain ⟨hnotInRest, hrestNd⟩ := hnd
          obtain ⟨ζ', E', hwf', hden', hka', htabPres, hfmPres, hrows⟩ :=
            pushSortCtorsInC_sound hwf1 hden1 hka1 hrestNd h
          have hfmLt : ∀ {c₀ : Nat} {cs : List Name} {k0 k1 : KEnv} {t0 t1 : Std.HashMap Name KBinding}
              {f0 f1 : Std.HashMap (Nat × Nat) Nat} {c' : Nat},
              c' < c₀ →
              pushSortCtorsInC stFPrimary ctors ℓ s c₀ cs k0 t0 f0 = .ok (k1, t1, f1) →
              f1.get? (s, c') = f0.get? (s, c') := by
            intro c₀ cs
            induction cs generalizing c₀ with
            | nil =>
              intro _ _ _ _ _ _ _ _ hp; unfold pushSortCtorsInC at hp; injection hp with hp'
              have h2 := Prod.mk.inj (Prod.mk.inj hp').2; rw [h2.2]
            | cons x xs ih =>
              intro k0 k1 t0 t1 f0 f1 c' hlt hp
              unfold pushSortCtorsInC at hp
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at hp
              cases hf' : ctors.find? (·.name == x) with
              | none => rw [hf'] at hp; cases hp
              | some _ =>
                rw [hf'] at hp; dsimp only at hp
                cases ht' : translateExportExpr stFPrimary _ List.nil false none 0 _ with
                | error _ => rw [ht'] at hp; cases hp
                | «ok» _ =>
                  rw [ht'] at hp; dsimp only at hp
                  cases hc' : checkDecl stFPrimary.fuel k0 _ stFPrimary.ka with
                  | none => rw [hc'] at hp; cases hp
                  | some _ =>
                    rw [hc'] at hp; dsimp only at hp
                    rw [ih (by omega) hp]
                    have hne : (s, c₀) ≠ (s, c') := by intro heq; cases heq; omega
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
                    simp [hne]
          refine ⟨ζ', E', hwf', hden', hka', fun nm hnm => ?_, fun s' c' hne => ?_, fun i cn0 hi => ?_⟩
          · simp only [List.mem_cons, not_or] at hnm
            rw [htabPres nm hnm.2, hashMap_get?_insert_ne tabCur (Ne.symm hnm.1)]
          · rw [hfmPres s' c' hne]
            have hnePair : (s, c) ≠ (s', c') := fun heq => hne (by cases heq; rfl)
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
            simp [hnePair]
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              refine ⟨kECur.size, ?_, ?_⟩
              · rw [Nat.add_zero, hfmLt (Nat.lt_succ_self c) h]
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
              · rw [htabPres cn hnotInRest, hashMap_get?_insert_self]
            | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrows i cn0 hi

theorem pushAllCtorsInC_sound {ζ : Sigs} {E : Env ζ} {stFPrimary : RawState}
    {ctors : List Export.Constructor} {ℓ : Nat} :
    ∀ {s : Nat} {types : List Export.InductiveType} {kECur kEOut : KEnv}
      {tabCur tabOut : Std.HashMap Name KBinding} {fmCur fmOut : Std.HashMap (Nat × Nat) Nat},
      EnvWF E → KEnv.Denotes kECur E → stFPrimary.ka.Valid E →
      (types.flatMap (·.ctors)).Nodup →
      pushAllCtorsInC stFPrimary ctors ℓ s types kECur tabCur fmCur = .ok (kEOut, tabOut, fmOut) →
      ∃ (ζ' : Sigs) (E' : Env ζ'),
        EnvWF E' ∧ KEnv.Denotes kEOut E' ∧ stFPrimary.ka.Valid E' ∧
        (∀ nm, nm ∉ types.flatMap (·.ctors) → tabOut.get? nm = tabCur.get? nm) ∧
        (∀ (s' c' : Nat), s' < s → fmOut.get? (s', c') = fmCur.get? (s', c')) ∧
        (∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
          ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
            ∃ cPos, fmOut.get? (s + i, cIdx) = some cPos ∧ tabOut.get? cn = some (.const cPos ℓ))
  | _, List.nil, kECur, kEOut, tabCur, tabOut, fmCur, fmOut, hE, hkE, hka, _, h => by
    unfold pushAllCtorsInC at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h3, h4⟩
    subst h1; subst h3; subst h4
    exact ⟨ζ, E, hE, hkE, hka, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ hi => by cases hi⟩
  | s, ty :: rest, kECur, kEOut, tabCur, tabOut, fmCur, fmOut, hE, hkE, hka, hnd, h => by
    unfold pushAllCtorsInC at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨htyNd, hrestNd, hdisj⟩ := hnd
    cases hs1 : pushSortCtorsInC stFPrimary ctors ℓ s 0 ty.ctors kECur tabCur fmCur with
    | error _ => rw [hs1] at h; cases h
    | «ok» r1 =>
      rcases r1 with ⟨kE1, tab1, fm1⟩; rw [hs1] at h; dsimp only at h
      obtain ⟨ζ1, E1, hwf1, hden1, hka1, htab1, hfm1, hrows1⟩ :=
        pushSortCtorsInC_sound hE hkE hka htyNd hs1
      obtain ⟨ζ2, E2, hwf2, hden2, hka2, htab2, hfm2, hrows2⟩ :=
        pushAllCtorsInC_sound hwf1 hden1 hka1 hrestNd h
      refine ⟨ζ2, E2, hwf2, hden2, hka2, fun nm hnm => ?_, fun s' c' hlt => ?_, fun i ty0 hi cIdx cn hcn => ?_⟩
      · simp only [List.flatMap_cons, List.mem_append, not_or] at hnm
        rw [htab2 nm hnm.2, htab1 nm hnm.1]
      · rw [hfm2 s' c' (by omega), hfm1 s' c' (by omega)]
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          obtain ⟨cPos, hfmAt, htabAt⟩ := hrows1 cIdx cn hcn
          refine ⟨cPos, ?_, ?_⟩
          · rw [Nat.add_zero, hfm2 s cIdx (Nat.lt_succ_self s)]
            simpa using hfmAt
          · have hcnMem : cn ∈ ty.ctors := by
              have hlt : cIdx < ty.ctors.length := by
                by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcn
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcn
              exact hcn ▸ List.getElem_mem hlt
            rw [htab2 cn (fun hmem => hdisj cn hcnMem cn hmem rfl), htabAt]
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrows2 i ty0 hi cIdx cn hcn

theorem checkRecsInC_sound {ζC : Sigs} {E_C : Env ζC} {stC : RawState} {kE' : KEnv}
    {ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat))}
    {pos numPrim : Nat} {ctorFlatPos : Std.HashMap (Nat × Nat) Nat}
    {kI : KInductive} {metaOrders : Array (Array (Array Nat))}
    {pairs : List (Export.Recursor × Sum Nat Nat)}
    (hEC : EnvWF E_C) (hkEC : KEnv.Denotes stC.kE E_C) (hkaC : stC.ka.Valid E_C)
    (h : checkRecsInC stC kE' ctorOrders pos numPrim ctorFlatPos kI metaOrders pairs = .ok ()) :
    ∀ p ∈ pairs,
      let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
      let (fl, fls) : FLevel × Array FLevel :=
        if kI.largeElim then
          (.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
        else
          (.zero, FLevel.params kI.nlevels)
      ∃ (krtyC expRecTyC : KExpr) (rtyC expC : Expr ζC expectedNl 0),
        translateExportExpr stC p.1.levelParams List.nil false none 0 p.1.type = .ok krtyC ∧
        buildExpectedRecTyInC kE' ctorOrders pos numPrim ctorFlatPos kI expectedNl p.2 fls fl metaOrders =
          .ok expRecTyC ∧
        KExpr.Denotes E_C expectedNl 0 krtyC rtyC ∧
        KExpr.Denotes E_C expectedNl 0 expRecTyC expC ∧
        E_C[.nil] ⊢ rtyC ≡ expC typ := by
  induction pairs with
  | nil => intro _ hp; cases hp
  | cons pair rest ih =>
    rcases pair with ⟨recDecl, sNat⟩
    unfold checkRecsInC at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases htr : translateExportExpr stC recDecl.levelParams List.nil false none 0 recDecl.type with
    | error _ => rw [htr] at h; cases h
    | «ok» krtyC =>
      rw [htr] at h; dsimp only at h
      cases hexp : buildExpectedRecTyInC kE' ctorOrders pos numPrim ctorFlatPos kI _ sNat _ _ metaOrders with
      | error _ => rw [hexp] at h; cases h
      | «ok» expRecTyC =>
        rw [hexp] at h; dsimp only at h
        cases hteq : checkKTypeEq stC.fuel stC.kE stC.ka (if kI.largeElim then kI.nlevels + 1 else kI.nlevels) krtyC expRecTyC with
        | false => simp [hteq] at h
        | true =>
          simp only [hteq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          intro p hp
          cases hp with
          | head =>
            obtain ⟨rtyC, expC, hdr, hde, heq⟩ := checkKTypeEq_sound hEC hkEC hkaC hteq
            exact ⟨krtyC, expRecTyC, rtyC, expC, htr, hexp, hdr, hde, heq⟩
          | tail _ hp' => exact ih h p hp'

theorem assembleKInductive_sound {first : Export.InductiveType} {kParams : Array KExpr}
    {kIndices : Array (Array KExpr)} {blockLevel : FLevel}
    {kCtors : Array (Array KCtor)} {auxSorts : Array KAuxSort}
    {computedIsRec computedIsReflexive : Bool}
    {types : List Export.InductiveType} {recs : List Export.Recursor}
    {kI : KInductive} {boundRecs : List (Name × Sum Nat Nat)}
    (h : assembleKInductive first kParams kIndices blockLevel kCtors auxSorts
      computedIsRec computedIsReflexive types recs = .ok (kI, boundRecs)) :
    first.isRec = computedIsRec ∧
    first.isReflexive = computedIsReflexive ∧
    kI = { nlevels := first.levelParams.length, params := kParams, indices := kIndices,
           level := blockLevel, ctors := kCtors, auxSorts := auxSorts, isRec := computedIsRec } ∧
    (∀ p ∈ boundRecs, recTargetName first (types.map (·.name)) p.2 = some p.1) := by
  unfold assembleKInductive at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h; swap; · cases h
  rename_i hflags
  simp only [Bool.and_eq_true, beq_iff_eq] at hflags
  set expectedRecs : List (Name × Sum Nat Nat) :=
    ((types.map (·.name)).zipIdx.map fun (nm, s) => (Name.str nm "rec", Sum.inl s)) ++
    ((List.range auxSorts.size).map fun a => (Name.str first.name s!"rec_{a + 1}", Sum.inr a))
  split at h
  · cases h
  · rename_i br hmap
    injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨hflags.1, hflags.2, rfl, fun p hp => ?_⟩
    have hmemExp : ∀ {rs : List Export.Recursor} {out : List (Name × Sum Nat Nat)},
        rs.mapM (fun r => match expectedRecs.find? (·.1 == r.name) with
          | some pair => Except.ok pair | none => (Except.error (Failure.reject .shape) : Except Failure (Name × Sum Nat Nat))) = .ok out →
        ∀ q ∈ out, q ∈ expectedRecs := by
      intro rs
      induction rs with
      | nil => intro _ hm; simp [List.mapM, List.mapM.loop, Pure.pure, Except.pure] at hm; subst hm; intro _ hq; cases hq
      | cons r rs ih =>
        intro out hm
        simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at hm
        cases hf : expectedRecs.find? (·.1 == r.name) with
        | none => rw [hf] at hm; cases hm
        | some pair =>
          rw [hf] at hm; dsimp only at hm
          split at hm
          · cases hm
          · rename_i restOut hm'
            injection hm with hout; subst hout
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact List.mem_of_find?_eq_some hf
            · exact ih hm' q hq'
    have hpExp := hmemExp hmap p hp
    simp only [expectedRecs, List.mem_append, List.mem_map] at hpExp
    rcases hpExp with ⟨⟨nm, s⟩, hzip, hpeq⟩ | ⟨a, ha, hpeq⟩
    · subst hpeq
      have hlt : s < (types.map (·.name)).length := by
        have := List.mem_zipIdx hzip; omega
      have hget : (types.map (·.name))[s]? = some nm := by
        rw [List.getElem?_eq_getElem hlt]
        have := List.mem_zipIdx hzip
        simpa using congrArg some this.2.2.symm
      simp [recTargetName, hget]
    · subst hpeq
      simp [recTargetName]

private theorem checkStep8AuxLevels_sound {kE : KEnv} {ℓ : Nat} {blockLevel : FLevel}
    {rL : RawLevel ℓ} (hrL : FLevel.Denotes blockLevel rL) :
    ∀ {auxs : List KAuxSort},
      checkStep8AuxLevels kE ℓ blockLevel auxs = .ok () →
      ∀ kaux ∈ auxs,
        ∃ (kIa : KInductive) (rAux : RawLevel ℓ),
          kE[kaux.containerPos]? = some (.inductive kIa) ∧
          FLevel.Denotes (kIa.level.inst kaux.levels) rAux ∧
          (⟦rAux⟧ : Level ℓ) = ⟦rL⟧
  | List.nil, _, _, hmem => by cases hmem
  | kaux :: rest, h, k, hk => by
    unfold checkStep8AuxLevels at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hkIa : kE[kaux.containerPos]? with
    | none => rw [hkIa] at h; cases h
    | some ent =>
      cases ent with
      | «inductive» kIa =>
        rw [hkIa] at h; dsimp only at h
        cases hok : (checkLevelValid ℓ (kIa.level.inst kaux.levels) &&
            kLevelEq ℓ (kIa.level.inst kaux.levels) blockLevel) with
        | false => simp [hok] at h
        | true =>
          simp only [hok, ↓reduceIte] at h
          rcases List.mem_cons.mp hk with rfl | hk'
          · simp only [Bool.and_eq_true] at hok
            obtain ⟨rAux, hrAux⟩ := checkLevelValid_sound hok.1
            exact ⟨kIa, rAux, hkIa, hrAux, kLevelEq_sound hok.2 hrAux hrL⟩
          · exact checkStep8AuxLevels_sound hrL h k hk'
      | _ => rw [hkIa] at h; cases h

private theorem checkFieldSortsInFTemp_sound {ζFt : Sigs} {stFtemp : RawState} {E_Ftemp : Env ζFt}
    {lps : List Name} {blockLevel : FLevel} {rL : RawLevel lps.length} {nparams : Nat}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hrL : FLevel.Denotes blockLevel rL) :
    ∀ {idx : Nat} {fields : List Export.Expr} {Γ_syn Γ_val : Ctx ζFt lps.length 0 (nparams + idx)}
      {curCtx : VCtx} {curVs : List Val} {s s' : Store},
      StoreInv E_Ftemp lps.length s →
      E_Ftemp[Γ_syn] ⊢ ok →
      E_Ftemp[Γ_val] ⊢ ok →
      VCtxRep E_Ftemp Γ_val curCtx →
      CtxConv E_Ftemp Γ_syn Γ_val →
      EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) curVs) RawLevel.param Subst.id →
      checkFieldSortsInFTemp stFtemp lps blockLevel nparams idx fields curCtx curVs s = .ok s' →
      StoreInv E_Ftemp lps.length s' ∧
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ_syn fields
  | _, List.nil, _, _, _, _, _, _, hs, _, _, _, _, _, h => by
    unfold checkFieldSortsInFTemp at h
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hs, trivial⟩
  | idx, fExpr :: rest, Γ_syn, Γ_val, curCtx, curVs, s, s', hs, hΓs, hΓv, hctx, hcv, hρ, h => by
    unfold checkFieldSortsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases htr : translateExportExpr stFtemp lps List.nil false none (nparams + idx) fExpr with
    | error _ => rw [htr] at h; cases h
    | «ok» kField =>
      rw [htr] at h; dsimp only at h
      cases hinf : inferM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel curCtx kField
          (VEnv.mk (FLevel.params lps.length) curVs) s with
      | none => rw [hinf] at h; cases h
      | some p1 =>
        rcases p1 with ⟨vSort, s1⟩; rw [hinf] at h; dsimp only at h
        cases hwh : whnfM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel true curCtx vSort s1 with
        | none => rw [hwh] at h; cases h
        | some p2 =>
          rcases p2 with ⟨wSort, s2⟩; rw [hwh] at h
          cases wSort with
          | sort b =>
            dsimp only at h
            cases hdisj : (kLevelEq lps.length blockLevel .zero || kLevelLe lps.length b blockLevel) with
            | false => simp [hdisj] at h
            | true =>
              simp only [hdisj, ↓reduceIte] at h
              cases hev : evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kField
                  (VEnv.mk (FLevel.params lps.length) curVs) s2 with
              | none => rw [hev] at h; cases h
              | some p3 =>
                rcases p3 with ⟨vField, s3⟩; rw [hev] at h; dsimp only at h
                obtain ⟨hs1, t', T', hdt', htyRep, ht'Ty⟩ :=
                  inferM_sound hE hkE hka hs hΓv hctx hρ (envTyped_id hΓv) hinf rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                rw [expr_instL_param_subst_id] at ht'Ty
                have ⟨_, hTsort⟩ := ht'Ty.regular
                obtain ⟨hs2, rT, hrT, hdefT⟩ := whnfM_sound hE hkE hka hs1 hΓv hctx htyRep ⟨_, hTsort⟩ hwh
                cases hrT with | sort hrb =>
                rename_i rlb
                have htSort_v : E_Ftemp[Γ_val] ⊢ t' : .sort ⟦rlb⟧ :=
                  (TypeEq.ofDefEq (hdefT _ hTsort)).conv ht'Ty
                have htSort_s : E_Ftemp[Γ_syn] ⊢ t' : .sort ⟦rlb⟧ := hcv.toLeft htSort_v
                have hdisjSem : ((⟦rL⟧ : Level lps.length) = Level.zero ∨ (⟦rlb⟧ : Level lps.length) ≤ ⟦rL⟧) := by
                  simp only [Bool.or_eq_true] at hdisj
                  rcases hdisj with hz | hle
                  · exact Or.inl (kLevelEq_sound hz hrL .zero)
                  · exact Or.inr (kLevelLe_sound hle hrb hrL)
                obtain ⟨hs3, rt', hrt'Rep, hdeft'⟩ := evalM_sound hE hkE hka hs2 hΓv hdt' hρ hev
                rw [expr_instL_param_subst_id] at hdeft'
                have hrt'Eq_v : E_Ftemp[Γ_val] ⊢ t' ≡ rt' : .sort _ := hdeft' _ htSort_v
                have hrt'Eq_s : E_Ftemp[Γ_syn] ⊢ t' ≡ rt' : .sort _ := hcv.toLeft hrt'Eq_v
                have hΓs1 : E_Ftemp[Γ_syn.snoc t'] ⊢ ok := .snoc hΓs ⟨_, htSort_s⟩
                have hΓv1 : E_Ftemp[Γ_val.snoc rt'] ⊢ ok := .snoc hΓv ⟨_, hrt'Eq_v.right⟩
                have hctx1 : VCtxRep E_Ftemp (Γ_val.snoc rt') (curCtx.push vField) :=
                  hctx.push hΓv1 hrt'Rep
                have hcv1 : CtxConv E_Ftemp (Γ_syn.snoc t') (Γ_val.snoc rt') :=
                  .snoc hcv (.ofDefEq hrt'Eq_s)
                have hρ1 : EnvRep E_Ftemp (Γ_val.snoc rt')
                    (VEnv.mk (FLevel.params lps.length) (Val.neutral (.var (nparams + idx)) List.nil :: curVs))
                    RawLevel.param Subst.id := envRep_snoc_fresh rt' hρ
                obtain ⟨hs', hrest⟩ := checkFieldSortsInFTemp_sound hE hkE hka hrL
                  (idx := idx + 1) (Γ_syn := Γ_syn.snoc t') (Γ_val := Γ_val.snoc rt')
                  hs3 hΓs1 hΓv1 hctx1 hcv1 hρ1 h
                exact ⟨hs', kField, t', ⟦rlb⟧, htr, hdt', htSort_s, hdisjSem, hrest⟩
          | _ => cases h

private theorem checkCtorListFieldSortsInFTemp_sound {ζFt : Sigs} {stFtemp : RawState}
    {E_Ftemp : Env ζFt} {lps : List Name} {blockLevel : FLevel} {rL : RawLevel lps.length}
    {nparams : Nat} {Γ_syn Γ_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hrL : FLevel.Denotes blockLevel rL)
    (hΓs : E_Ftemp[Γ_syn] ⊢ ok) (hΓv : E_Ftemp[Γ_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp Γ_val pCtxF) (hcv : CtxConv E_Ftemp Γ_syn Γ_val)
    (hρ : EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id) :
    ∀ {bodies : List Export.Expr} {s s' : Store},
      StoreInv E_Ftemp lps.length s →
      checkCtorListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF bodies s = .ok s' →
      StoreInv E_Ftemp lps.length s' ∧
      ∀ bodyRepl ∈ bodies,
        FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ_syn (peelForallsDirect bodyRepl).1.toList
  | List.nil, _, _, hs, h => by
    unfold checkCtorListFieldSortsInFTemp at h
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hs, fun _ hm => by cases hm⟩
  | bodyRepl :: rest, s, s', hs, h => by
    unfold checkCtorListFieldSortsInFTemp at h
    simp only [Bind.bind, Except.bind] at h
    cases hf : checkFieldSortsInFTemp stFtemp lps blockLevel nparams 0
        (peelForallsDirect bodyRepl).1.toList pCtxF pVsF s with
    | error _ => rw [hf] at h; cases h
    | «ok» s1 =>
      rw [hf] at h; dsimp only at h
      obtain ⟨hs1, hhead⟩ := checkFieldSortsInFTemp_sound hE hkE hka hrL
        (idx := 0) (Γ_syn := Γ_syn) (Γ_val := Γ_val) hs hΓs hΓv hctx hcv hρ hf
      obtain ⟨hs', htail⟩ := checkCtorListFieldSortsInFTemp_sound hE hkE hka hrL
        hΓs hΓv hctx hcv hρ hs1 h
      refine ⟨hs', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hhead
      · exact htail b hb'

private theorem checkSortListFieldSortsInFTemp_sound {ζFt : Sigs} {stFtemp : RawState}
    {E_Ftemp : Env ζFt} {lps : List Name} {blockLevel : FLevel} {rL : RawLevel lps.length}
    {nparams : Nat} {Γ_syn Γ_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hrL : FLevel.Denotes blockLevel rL)
    (hΓs : E_Ftemp[Γ_syn] ⊢ ok) (hΓv : E_Ftemp[Γ_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp Γ_val pCtxF) (hcv : CtxConv E_Ftemp Γ_syn Γ_val)
    (hρ : EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id) :
    ∀ {sorts : List (Array Export.Expr)} {s s' : Store},
      StoreInv E_Ftemp lps.length s →
      checkSortListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF sorts s = .ok s' →
      StoreInv E_Ftemp lps.length s' ∧
      ∀ bodies ∈ sorts, ∀ bodyRepl ∈ bodies.toList,
        FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ_syn (peelForallsDirect bodyRepl).1.toList
  | List.nil, _, _, hs, h => by
    unfold checkSortListFieldSortsInFTemp at h
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hs, fun _ hm => by cases hm⟩
  | bodies :: rest, s, s', hs, h => by
    unfold checkSortListFieldSortsInFTemp at h
    simp only [Bind.bind, Except.bind] at h
    cases hc : checkCtorListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF bodies.toList s with
    | error _ => rw [hc] at h; cases h
    | «ok» s1 =>
      rw [hc] at h; dsimp only at h
      obtain ⟨hs1, hhead⟩ := checkCtorListFieldSortsInFTemp_sound hE hkE hka hrL
        hΓs hΓv hctx hcv hρ hs hc
      obtain ⟨hs', htail⟩ := checkSortListFieldSortsInFTemp_sound hE hkE hka hrL
        hΓs hΓv hctx hcv hρ hs1 h
      refine ⟨hs', fun bs hbs => ?_⟩
      rcases List.mem_cons.mp hbs with rfl | hbs'
      · exact hhead
      · exact htail bs hbs'

private theorem checkStep8RecElimFlags_sound {kI : KInductive} :
    ∀ {recs : List Export.Recursor},
      checkStep8RecElimFlags kI recs = .ok () →
      ∀ r ∈ recs,
        r.levelParams.length = (if kI.largeElim then kI.nlevels + 1 else kI.nlevels) ∧
        r.k = kI.isK
  | List.nil, _, _, hm => by cases hm
  | r :: rest, h, r', hr' => by
    unfold checkStep8RecElimFlags at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hok : (r.levelParams.length == (if kI.largeElim then kI.nlevels + 1 else kI.nlevels) && r.k == kI.isK) with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte] at h
      rcases List.mem_cons.mp hr' with rfl | hr''
      · simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok
      · exact checkStep8RecElimFlags_sound h r' hr''

theorem checkStep8Universes_sound {ζFt : Sigs} {st stFtemp : RawState} {E_Ftemp : Env ζFt}
    {first : Export.InductiveType} {kI : KInductive} {disc : DiscoveryResult}
    {recs : List Export.Recursor}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hnl : kI.nlevels = first.levelParams.length)
    (h : checkStep8Universes st stFtemp first kI disc recs = .ok ()) :
    ∃ rL : RawLevel first.levelParams.length,
      FLevel.Denotes kI.level rL ∧
      (∀ kaux ∈ kI.auxSorts.toList,
        ∃ (kIa : KInductive) (rAux : RawLevel first.levelParams.length),
          st.kE[kaux.containerPos]? = some (.inductive kIa) ∧
          FLevel.Denotes (kIa.level.inst kaux.levels) rAux ∧
          (⟦rAux⟧ : Level first.levelParams.length) = ⟦rL⟧) ∧
      (∃ (ΔP : Ctx ζFt first.levelParams.length 0 kI.params.size),
        KTele.Denotes E_Ftemp first.levelParams.length 0 kI.params.size kI.params ΔP ∧
        E_Ftemp[ΔP] ⊢ ok ∧
        (∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
          FieldSortsBoundedInFTemp stFtemp E_Ftemp first.levelParams rL ΔP
            (peelForallsDirect bodyRepl).1.toList) ∧
        (∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
          FieldSortsBoundedInFTemp stFtemp E_Ftemp first.levelParams rL ΔP
            (peelForallsDirect bodyRepl).1.toList)) ∧
      (∀ r ∈ recs,
        r.levelParams.length = (if kI.largeElim then first.levelParams.length + 1 else first.levelParams.length) ∧
        r.k = kI.isK) := by
  unfold checkStep8Universes at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hlv : checkLevelValid first.levelParams.length kI.level with
  | false => simp [hlv] at h
  | true =>
    simp only [hlv, ↓reduceIte] at h
    obtain ⟨rL, hrL⟩ := checkLevelValid_sound hlv
    cases haux : checkStep8AuxLevels st.kE first.levelParams.length kI.level kI.auxSorts.toList with
    | error _ => rw [haux] at h; cases h
    | «ok» _ =>
      rw [haux] at h; dsimp only at h
      cases htp : checkKTeleTypesM stFtemp.kE stFtemp.ka first.levelParams.length st.fuel none
          List.nil VCtx.empty kI.params Store.empty with
      | none => rw [htp] at h; cases h
      | some p0 =>
        rcases p0 with ⟨⟨pVsF, pCtxF⟩, s0⟩; rw [htp] at h; dsimp only at h
        cases hp1 : checkSortListFieldSortsInFTemp stFtemp first.levelParams kI.level kI.params.size
            pCtxF pVsF disc.primReplaced.toList s0 with
        | error _ => rw [hp1] at h; cases h
        | «ok» s1 =>
          rw [hp1] at h; dsimp only at h
          cases hp2 : checkSortListFieldSortsInFTemp stFtemp first.levelParams kI.level kI.params.size
              pCtxF pVsF disc.auxReplaced.toList s1 with
          | error _ => rw [hp2] at h; cases h
          | «ok» s2 =>
            rw [hp2] at h; dsimp only at h
            obtain ⟨hs0, Δ_syn, Δ_val, hΔs, hwfT, hΓs, hΓv, hctx, hcv, hρ⟩ :=
              checkKTeleTypesM_sound hE hkE hka (StoreInv.empty E_Ftemp _)
                .nil .nil VCtxRep.empty .nil envRep_params_nil htp
            clear hwfT
            have h0 : 0 + kI.params.size = kI.params.size := Nat.zero_add kI.params.size
            revert Δ_syn Δ_val hΔs hΓs hΓv hctx hcv hρ
            rw [h0]
            intro Δ_syn Δ_val hΔs hΓs hΓv hctx hcv hρ
            have hΓs' : E_Ftemp[Δ_syn] ⊢ ok := by simpa using hΓs
            have hΓv' : E_Ftemp[Δ_val] ⊢ ok := by simpa using hΓv
            have hctx' : VCtxRep E_Ftemp Δ_val pCtxF := by simpa using hctx
            have hcv' : CtxConv E_Ftemp Δ_syn Δ_val := by simpa using hcv
            have hρ' : EnvRep E_Ftemp Δ_val (VEnv.mk (FLevel.params first.levelParams.length) pVsF)
                RawLevel.param Subst.id := by simpa using hρ
            obtain ⟨hs1, hprimB⟩ := checkSortListFieldSortsInFTemp_sound hE hkE hka hrL
              hΓs' hΓv' hctx' hcv' hρ' hs0 hp1
            obtain ⟨_, hauxB⟩ := checkSortListFieldSortsInFTemp_sound hE hkE hka hrL
              hΓs' hΓv' hctx' hcv' hρ' hs1 hp2
            have hrecFlags := checkStep8RecElimFlags_sound h
            refine ⟨rL, hrL, checkStep8AuxLevels_sound hrL haux,
              ⟨Δ_syn, hΔs, hΓs', hprimB, hauxB⟩, fun r hr => ?_⟩
            simpa [hnl] using hrecFlags r hr

/-! ### Step 5 Soundness: Per-field Classification & Positivity in `E_Ftemp` -/

private theorem fieldSortsBoundedInFTemp_prefix {ζFt : Sigs} {stFtemp : RawState} {E_Ftemp : Env ζFt}
    {lps : List Name} {rL : RawLevel lps.length} :
    ∀ {n : Nat} {Γ : Ctx ζFt lps.length 0 n} {xs ys : List Export.Expr},
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ (xs ++ ys) →
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ xs
  | _, _, List.nil, _, _ => trivial
  | _, _, _ :: _, _, ⟨kF, A, u, htr, hd, hty, hdisj, hrest⟩ =>
    ⟨kF, A, u, htr, hd, hty, hdisj, fieldSortsBoundedInFTemp_prefix hrest⟩

private theorem takeForallsDirect_prefix_peel :
    ∀ (n : Nat) (e : Export.Expr) (fs : Array Export.Expr) (rest : Export.Expr),
      takeForallsDirect? n e = some (fs, rest) →
      (peelForallsDirect e).1.toList = fs.toList ++ (peelForallsDirect rest).1.toList
  | 0, e, fs, rest, h => by
    simp only [takeForallsDirect?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | n + 1, .forallE t b, fs, rest, h => by
    simp only [takeForallsDirect?, Bind.bind, Option.bind] at h
    cases hq : takeForallsDirect? n b with
    | none => rw [hq] at h; cases h
    | some pr =>
      rcases pr with ⟨rfs, rcod⟩
      rw [hq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [peelForallsDirect, Array.toList_append, List.singleton_append]
      exact congrArg (t :: ·) (takeForallsDirect_prefix_peel n b rfs rcod hq)
  | _ + 1, .bvar _, _, _, h | _ + 1, .sort _, _, _, h | _ + 1, .const _ _, _, _, h
  | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h | _ + 1, .letE _ _ _, _, _, h
  | _ + 1, .natLit _, _, _, h | _ + 1, .stringLit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [takeForallsDirect?] at h

private theorem kExprAll_unannotatedK (P : Nat → KExpr → Bool) (g : KGadgets) (d : Nat) :
    ∀ (e : KExpr), kExprAll P d e = true → kExprAll P d (unannotatedK g e) = true
  | .app (.const pos ls) a, h => by
    unfold unannotatedK; dsimp only
    split
    · simp only [kExprAll, Bool.and_eq_true] at h
      exact kExprAll_unannotatedK P g d a h.2
    · exact h
  | .app (.app (.const pos ls) b) a, h => by
    unfold unannotatedK; dsimp only
    split
    · simp only [kExprAll, Bool.and_eq_true] at h
      exact kExprAll_unannotatedK P g d b h.1.2.2
    · exact h
  | .app (.bvar _) _, h | .app (.sort _) _, h | .app (.head _) _, h
  | .app (.ind _ _ _ _ _) _, h | .app (.ctor _ _ _ _ _ _ _) _, h | .app (.recr _ _ _ _ _ _ _ _ _) _, h
  | .app (.quot _ _ _ _) _, h | .app (.quotMk _ _ _ _ _) _, h | .app (.quotLift _ _ _ _ _ _ _ _ _) _, h
  | .app (.quotInd _ _ _ _ _ _ _) _, h | .app (.natLit _ _) _, h | .app (.strLit _ _) _, h
  | .app (.proj _ _ _ _ _) _, h | .app (.lam _ _) _, h | .app (.forallE _ _) _, h | .app (.letE _ _ _) _, h
  | .app (.app (.bvar _) _) _, h | .app (.app (.sort _) _) _, h | .app (.app (.head _) _) _, h
  | .app (.app (.ind _ _ _ _ _) _) _, h | .app (.app (.ctor _ _ _ _ _ _ _) _) _, h
  | .app (.app (.recr _ _ _ _ _ _ _ _ _) _) _, h | .app (.app (.quot _ _ _ _) _) _, h
  | .app (.app (.quotMk _ _ _ _ _) _) _, h | .app (.app (.quotLift _ _ _ _ _ _ _ _ _) _) _, h
  | .app (.app (.quotInd _ _ _ _ _ _ _) _) _, h | .app (.app (.natLit _ _) _) _, h
  | .app (.app (.strLit _ _) _) _, h | .app (.app (.proj _ _ _ _ _) _) _, h
  | .app (.app (.app _ _) _) _, h | .app (.app (.lam _ _) _) _, h | .app (.app (.forallE _ _) _) _, h
  | .app (.app (.letE _ _ _) _) _, h
  | .bvar _, h | .sort _, h | .const _ _, h | .head _, h
  | .ind _ _ _ _ _, h | .ctor _ _ _ _ _ _ _, h | .recr _ _ _ _ _ _ _ _ _, h
  | .quot _ _ _ _, h | .quotMk _ _ _ _ _, h | .quotLift _ _ _ _ _ _ _ _ _, h
  | .quotInd _ _ _ _ _ _ _, h | .natLit _ _, h | .strLit _ _, h
  | .proj _ _ _ _ _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h => h

private theorem kExprAll_kPiTele (P : Nat → KExpr → Bool)
    (hForall : ∀ d' t b, P d' (.forallE t b) = true) :
    ∀ (d : Nat) (xs : List KExpr) (body : KExpr),
      (∀ (j : Nat) (hj : j < xs.length), kExprAll P (d + j) xs[j] = true) →
      kExprAll P (d + xs.length) body = true →
      kExprAll P d (xs.foldr KExpr.forallE body) = true
  | _, List.nil, _, _, hb => by simpa using hb
  | d, x :: rest, body, hxs, hb => by
    simp only [List.foldr_cons, kExprAll, Bool.and_eq_true]
    refine ⟨⟨hForall d x _, by have h0 := hxs 0 (by simp); simpa using h0⟩, ?_⟩
    exact kExprAll_kPiTele P hForall (d + 1) rest body
      (fun j hj => by have h1 := hxs (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hb)

private theorem kExprHasActiveFrom_unannotatedK {p0 : Nat} {g : KGadgets} {e : KExpr}
    (h : kExprHasActiveFrom p0 e = false) :
    kExprHasActiveFrom p0 (unannotatedK g e) = false := by
  unfold kExprHasActiveFrom at h ⊢
  simp only [Bool.not_eq_false'] at h ⊢
  exact kExprAll_unannotatedK _ g 0 e h

private theorem kExprIndepOfRec_unannotatedK {leanPos : Nat} {earlierRec : List Nat} {extra : Nat}
    {g : KGadgets} {e : KExpr}
    (h : kExprIndepOfRec leanPos earlierRec extra e = true) :
    kExprIndepOfRec leanPos earlierRec extra (unannotatedK g e) = true :=
  kExprAll_unannotatedK _ g extra e h

mutual
private theorem kExprAll_depth_indep (P : KExpr → Bool) :
    ∀ (e : KExpr) (d₁ d₂ : Nat), kExprAll (fun _ => P) d₁ e = kExprAll (fun _ => P) d₂ e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .head _, _, _
  | .natLit _ _, _, _ | .strLit _ _, _, _ => rfl
  | .ind _ _ _ ps is, d₁, d₂ => by
    simp only [kExprAll, kExprArrAll_depth_indep P ps d₁ d₂, kExprArrAll_depth_indep P is d₁ d₂]
  | .ctor _ _ _ _ ps fds recFds, d₁, d₂ => by
    simp only [kExprAll, kExprArrAll_depth_indep P ps d₁ d₂, kExprArrAll_depth_indep P fds d₁ d₂,
      kExprArrAll_depth_indep P recFds d₁ d₂]
  | .recr _ _ _ _ ps ms mins is maj, d₁, d₂ => by
    simp only [kExprAll, kExprArrAll_depth_indep P ps d₁ d₂, kExprArrAll_depth_indep P ms d₁ d₂,
      kExprArrAll_depth_indep P mins d₁ d₂, kExprArrAll_depth_indep P is d₁ d₂,
      kExprAll_depth_indep P maj d₁ d₂]
  | .quot _ _ α r, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P α d₁ d₂, kExprAll_depth_indep P r d₁ d₂]
  | .quotMk _ _ α r a, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P α d₁ d₂, kExprAll_depth_indep P r d₁ d₂,
      kExprAll_depth_indep P a d₁ d₂]
  | .quotLift _ _ _ α r β f h a, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P α d₁ d₂, kExprAll_depth_indep P r d₁ d₂,
      kExprAll_depth_indep P β d₁ d₂, kExprAll_depth_indep P f d₁ d₂,
      kExprAll_depth_indep P h d₁ d₂, kExprAll_depth_indep P a d₁ d₂]
  | .quotInd _ _ α r β f a, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P α d₁ d₂, kExprAll_depth_indep P r d₁ d₂,
      kExprAll_depth_indep P β d₁ d₂, kExprAll_depth_indep P f d₁ d₂,
      kExprAll_depth_indep P a d₁ d₂]
  | .proj _ _ _ _ x, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P x d₁ d₂]
  | .app f a, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P f d₁ d₂, kExprAll_depth_indep P a d₁ d₂]
  | .lam t b, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P t d₁ d₂, kExprAll_depth_indep P b (d₁ + 1) (d₂ + 1)]
  | .forallE t b, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P t d₁ d₂, kExprAll_depth_indep P b (d₁ + 1) (d₂ + 1)]
  | .letE t v b, d₁, d₂ => by
    simp only [kExprAll, kExprAll_depth_indep P t d₁ d₂, kExprAll_depth_indep P v d₁ d₂,
      kExprAll_depth_indep P b (d₁ + 1) (d₂ + 1)]

private theorem kExprListAll_depth_indep (P : KExpr → Bool) :
    ∀ (es : List KExpr) (d₁ d₂ : Nat), kExprListAll (fun _ => P) d₁ es = kExprListAll (fun _ => P) d₂ es
  | List.nil, _, _ => rfl
  | x :: xs, d₁, d₂ => by
    simp only [kExprListAll, kExprAll_depth_indep P x d₁ d₂, kExprListAll_depth_indep P xs d₁ d₂]

private theorem kExprArrAll_depth_indep (P : KExpr → Bool) (es : Array KExpr) (d₁ d₂ : Nat) :
    kExprArrAll (fun _ => P) d₁ es = kExprArrAll (fun _ => P) d₂ es := by
  unfold kExprArrAll
  exact kExprListAll_depth_indep P es.toList d₁ d₂
end

private theorem kExprHasActiveFrom_kPiTele {p0 : Nat} {xs : Array KExpr} {body : KExpr}
    (hxs : ∀ (j : Nat) (hj : j < xs.size), kExprHasActiveFrom p0 xs[j] = false)
    (hb : kExprHasActiveFrom p0 body = false) :
    kExprHasActiveFrom p0 (kPiTele xs body) = false := by
  rw [kPiTele_eq_foldr]
  unfold kExprHasActiveFrom at hxs hb ⊢
  simp only [Bool.not_eq_false'] at hxs hb ⊢
  have h1 := kExprAll_kPiTele (P := fun _ node =>
    match node with
    | .const pos _ | .ind pos _ _ _ _ | .ctor pos _ _ _ _ _ _ | .recr pos _ _ _ _ _ _ _ _
    | .proj _ pos _ _ _ | .quot pos _ _ _ | .quotMk pos _ _ _ _
    | .quotLift pos _ _ _ _ _ _ _ _ | .quotInd pos _ _ _ _ _ _ => decide (pos < p0)
    | .head kh =>
      match kh with
      | .ind pos _ _ | .ctor pos _ _ _ | .recr pos _ _ _ | .quot pos _ _ => decide (pos < p0)
    | _ => true) (fun _ _ _ => rfl) 0 xs.toList body
  exact h1
    (fun j hj => by rw [kExprAll_depth_indep _ _ (0 + j) 0]; exact hxs j hj)
    (by rw [kExprAll_depth_indep _ _ (0 + xs.toList.length) 0]; exact hb)

private theorem kExprIndepOfRec_kPiTele {leanPos : Nat} {earlierRec : List Nat}
    {xs : Array KExpr} {body : KExpr}
    (hxs : ∀ (j : Nat) (hj : j < xs.size), kExprIndepOfRec leanPos earlierRec j xs[j] = true)
    (hb : kExprIndepOfRec leanPos earlierRec xs.size body = true) :
    kExprIndepOfRec leanPos earlierRec 0 (kPiTele xs body) = true := by
  rw [kPiTele_eq_foldr]
  unfold kExprIndepOfRec at hxs hb ⊢
  exact kExprAll_kPiTele _ (fun _ _ _ => rfl) 0 xs.toList body
    (fun j hj => by simpa using hxs j hj) (by simpa using hb)

private theorem classifySourceFieldLoop_sound
    {defBodies : Std.HashMap Name (List Name × Export.Expr)}
    {table : Std.HashMap Name KBinding} {kg : KGadgets}
    {lps sortNames : List Name} {nparams leanPos : Nat}
    {primNindices auxNindices : Array Nat} {earlierRec : List Nat} :
    ∀ (fuel : Nat) {Δ : Array Export.Expr} {e : Export.Expr} {res : SourceFieldClass},
      classifySourceFieldLoop defBodies table kg lps sortNames nparams leanPos
        primNindices auxNindices earlierRec fuel Δ e = .ok res →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos
        primNindices auxNindices earlierRec Δ e res
  | 0, _, _, _, h => by cases h
  | fuel + 1, Δ, e, res, h => by
    unfold classifySourceFieldLoop at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hcl : (!hasOccActive sortNames e && independentRec leanPos earlierRec Δ.size e) with
    | true =>
      rw [hcl] at h; simp only [↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
      exact .clean hcl.1 hcl.2
    | false =>
      rw [hcl] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hunclean : hasOccActive sortNames e = true ∨ independentRec leanPos earlierRec Δ.size e = false := by
        cases ha : hasOccActive sortNames e <;> cases hi : independentRec leanPos earlierRec Δ.size e <;>
          simp [ha, hi] at hcl ⊢
      cases hexp : exposeHead defBodies lps e with
      | some e' =>
        rw [hexp] at h; dsimp only at h
        exact .expose hunclean hexp (classifySourceFieldLoop_sound fuel h)
      | none =>
        rw [hexp] at h; dsimp only at h
        split at h
        · rename_i dom body
          split at h; swap; · cases h
          rename_i hdom
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdom
          exact .pi hunclean hexp hdom.1 hdom.2 (classifySourceFieldLoop_sound fuel h)
        · cases hsp : spineOfExport e with
          | mk hd args =>
            rw [hsp] at h; dsimp only at h
            cases hd with
            | const nm us =>
              dsimp only at h
              split at h
              · rename_i target expectedNi hact
                split at h; swap; · cases h
                rename_i hus
                split at h; swap; · cases h
                rename_i hlen
                split at h; swap; · cases h
                rename_i hpm
                split at h; swap; · cases h
                rename_i hidxs
                simp only [Except.ok.injEq] at h
                subst h
                have htgt : match (generalizing := false) target with
                    | .inl rel => sortNames.idxOf? nm = some rel ∧ primNindices[rel]? = some expectedNi
                    | .inr a => parseAuxPlaceholder? nm = some a ∧ auxNindices[a]? = some expectedNi := by
                  revert hact
                  cases hidx : sortNames.idxOf? nm with
                  | some rel =>
                    intro hact; dsimp only at hact
                    cases hni : primNindices[rel]? with
                    | none => rw [hni] at hact; simp at hact
                    | some ni =>
                      rw [hni] at hact
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hact
                      obtain ⟨rfl, rfl⟩ := hact; exact ⟨rfl, hni⟩
                  | none =>
                    intro hact; dsimp only at hact
                    cases hpa : parseAuxPlaceholder? nm with
                    | none => rw [hpa] at hact; simp at hact
                    | some a =>
                      rw [hpa] at hact; dsimp only at hact
                      cases hni : auxNindices[a]? with
                      | none => rw [hni] at hact; simp at hact
                      | some ni =>
                        rw [hni] at hact
                        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hact
                        obtain ⟨rfl, rfl⟩ := hact; exact ⟨rfl, hni⟩
                refine .recHead hunclean hexp hsp (by rw [beq_iff_eq.mp hus]) htgt
                  (beq_iff_eq.mp hlen) hpm fun ix hix => ?_
                have h1 := List.all_eq_true.mp hidxs ix hix
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
                exact h1
              · split at h <;> cases h
            | _ =>
              dsimp only at h
              split at h <;> cases h

private theorem resolveRecTarget_sound {p0 numPrim targetPos expectedNi : Nat}
    {primNindices auxNindices : Array Nat} {target : Sum Nat Nat}
    (htgt : resolveRecTarget p0 numPrim primNindices auxNindices target = .ok (targetPos, expectedNi)) :
    match (generalizing := false) target with
    | .inl rel => rel < numPrim ∧ targetPos = p0 + rel ∧ primNindices[rel]? = some expectedNi
    | .inr a => targetPos = p0 + numPrim + a ∧ auxNindices[a]? = some expectedNi := by
  cases target with
  | inl rel =>
    dsimp only [resolveRecTarget] at htgt
    split at htgt; swap; · cases htgt
    rename_i hlt
    cases hni : primNindices[rel]? with
    | none => rw [hni] at htgt; cases htgt
    | some ni =>
      rw [hni] at htgt
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htgt
      exact ⟨hlt, htgt.1.symm, htgt.2 ▸ hni⟩
  | inr a =>
    dsimp only [resolveRecTarget] at htgt
    cases hni : auxNindices[a]? with
    | none => rw [hni] at htgt; cases htgt
    | some ni =>
      rw [hni] at htgt
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htgt
      exact ⟨htgt.1.symm, htgt.2 ▸ hni⟩

private theorem classifyFieldInFTemp_sound {ζFt : Sigs} {stFtemp : RawState} {E_Ftemp : Env ζFt}
    {kg : KGadgets} {lps sortNames : List Name}
    {p0 numPrim nparams leanPos : Nat} {primNindices auxNindices : Array Nat}
    {earlierRec : List Nat} {Γ_syn Γ_val : Ctx ζFt lps.length 0 (nparams + leanPos)}
    {fieldCtx : VCtx} {fieldVs : List Val}
    {fExprRepl : Export.Expr} {kFieldFtemp : KExpr} {vFieldFtemp : Val}
    {orig_s orig_v : Expr ζFt lps.length (nparams + leanPos)} {uOrig : Level lps.length}
    {s0 s' : Store} {fClass : FieldClass}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hs0 : StoreInv E_Ftemp lps.length s0)
    (hΓv : E_Ftemp[Γ_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp Γ_val fieldCtx) (hcv : CtxConv E_Ftemp Γ_syn Γ_val)
    (hρ : EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) fieldVs) RawLevel.param Subst.id)
    (htr : translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) fExprRepl = .ok kFieldFtemp)
    (hdOrig : KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kFieldFtemp orig_s)
    (hOrigRep : Val.Rep E_Ftemp Γ_val vFieldFtemp orig_v)
    (hOrigEq : E_Ftemp[Γ_val] ⊢ orig_s ≡ orig_v : .sort uOrig)
    (h : classifyFieldInFTemp stFtemp kg p0 numPrim lps.length nparams leanPos lps sortNames
      primNindices auxNindices earlierRec fieldCtx fieldVs fExprRepl kFieldFtemp vFieldFtemp s0 =
      .ok (fClass, s')) :
    StoreInv E_Ftemp lps.length s' ∧
    FieldClassifiedInFTemp stFtemp E_Ftemp lps sortNames p0 numPrim nparams leanPos
      primNindices auxNindices earlierRec Γ_syn fExprRepl fClass := by
  unfold classifyFieldInFTemp at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast
    injection h with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨hs0, hfast⟩
  · cases hi : inferM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel fieldCtx kFieldFtemp
        (VEnv.mk (FLevel.params lps.length) fieldVs) s0 with
    | none => rw [hi] at h; cases h
    | some p1 =>
      rcases p1 with ⟨vSort, s1⟩; rw [hi] at h; dsimp only at h
      cases hw : whnfM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel true fieldCtx vSort s1 with
      | none => rw [hw] at h; cases h
      | some p2 =>
        rcases p2 with ⟨wSort, s2⟩; rw [hw] at h
        cases wSort with
        | sort _ =>
          dsimp only at h
          have hs1 := inferM_inv hE hkE hka hs0 hi
          have hs2 := whnfM_inv hE hkE hka hs1 hw
          cases hsrc : classifySourceFieldLoop stFtemp.defBodies stFtemp.table kg lps sortNames
              nparams leanPos primNindices auxNindices earlierRec stFtemp.fuel #[] fExprRepl with
          | error _ => rw [hsrc] at h; cases h
          | «ok» srcClass =>
            rw [hsrc] at h; dsimp only at h
            have htrace := classifySourceFieldLoop_sound stFtemp.fuel hsrc
            cases srcClass with
            | ordinary eClean =>
              dsimp only at h
              cases htrC : translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) eClean with
              | error _ => rw [htrC] at h; cases h
              | «ok» kClean =>
                rw [htrC] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i hclK
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclK
                cases hiC : inferM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel fieldCtx kClean
                    (VEnv.mk (FLevel.params lps.length) fieldVs) s2 with
                | none => rw [hiC] at h; cases h
                | some pC0 =>
                  rcases pC0 with ⟨vCleanSort, sC0⟩; rw [hiC] at h; dsimp only at h
                  cases hwC : whnfM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel true fieldCtx vCleanSort sC0 with
                  | none => rw [hwC] at h; cases h
                  | some pC1 =>
                    rcases pC1 with ⟨wCS, sC1⟩; rw [hwC] at h
                    cases wCS with
                    | sort flC =>
                      dsimp only at h
                      cases hevC : evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kClean
                          (VEnv.mk (FLevel.params lps.length) fieldVs) sC1 with
                      | none => rw [hevC] at h; cases h
                      | some pC =>
                        rcases pC with ⟨vClean, sC⟩; rw [hevC] at h; dsimp only at h
                        cases hcvC : convM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel fieldCtx
                            vFieldFtemp vClean sC with
                        | mk eqOk sD =>
                          rw [hcvC] at h; dsimp only at h
                          cases eqOk with
                          | false => cases hhf : sD.hitFuel <;> simp [hhf] at h
                          | true =>
                            simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                            obtain ⟨rfl, rfl⟩ := h
                            obtain ⟨hsC0, clean_s, T_c, hdClean, hvCS, hCleanTy⟩ :=
                              inferM_sound hE hkE hka hs2 hΓv hctx hρ (envTyped_id hΓv) hiC
                                rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                            rw [expr_instL_param_subst_id] at hCleanTy
                            have ⟨_, hTcsort⟩ := hCleanTy.regular
                            obtain ⟨hsC1, rCS, hrCSRep, hdefCS⟩ :=
                              whnfM_sound hE hkE hka hsC0 hΓv hctx hvCS ⟨_, hTcsort⟩ hwC
                            cases hrCSRep with
                            | sort hrlC =>
                              rename_i rlC
                              have hCleanSort : E_Ftemp[Γ_val] ⊢ clean_s : .sort ⟦rlC⟧ :=
                                (TypeEq.ofDefEq (hdefCS _ hTcsort)).conv hCleanTy
                              obtain ⟨hsC, rClean, hrCleanRep, hdefClean⟩ :=
                                evalM_sound hE hkE hka hsC1 hΓv hdClean hρ hevC
                              rw [expr_instL_param_subst_id] at hdefClean
                              have hCleanEqV : E_Ftemp[Γ_val] ⊢ clean_s ≡ rClean : .sort ⟦rlC⟧ :=
                                hdefClean _ hCleanSort
                              obtain ⟨hsD, hconvPost⟩ := convM_sound hE hkE hka hsC hcvC
                              have hEqV := hconvPost rfl hΓv hctx hOrigRep hrCleanRep hOrigEq.right hCleanEqV.right
                              have hTyEq : E_Ftemp[Γ_syn] ⊢ orig_s ≡ clean_s typ :=
                                (TypeEq.ofDefEq (hcv.toLeft hOrigEq)).trans
                                  ((TypeEq.ofDefEq (hcv.toLeft hEqV)).trans
                                    (TypeEq.ofDefEq (hcv.toLeft hCleanEqV)).symm)
                              exact ⟨hsD, ⟨kg, eClean, htrace, htrC⟩, hclK.1, hclK.2,
                                kFieldFtemp, orig_s, clean_s, htr, hdOrig, hdClean, hTyEq⟩
                    | _ => cases h
            | recursive xsExp target idxsExp =>
              dsimp only at h
              cases htrXs : translateRecTeleInFTemp stFtemp lps (nparams + leanPos) 0 xsExp.toList #[] with
              | error _ => rw [htrXs] at h; cases h
              | «ok» xs =>
                rw [htrXs] at h; dsimp only at h
                cases htrIxs : translateRecIdxsInFTemp stFtemp lps (nparams + leanPos + xsExp.size) idxsExp.toList #[] with
                | error _ => rw [htrIxs] at h; cases h
                | «ok» qIdxs =>
                  rw [htrIxs] at h; dsimp only at h
                  split at h; swap; · cases h
                  rename_i hclAll
                  simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true,
                    List.mem_range, Bool.not_eq_true'] at hclAll
                  cases htgt : resolveRecTarget p0 numPrim primNindices auxNindices target with
                  | error _ => rw [htgt] at h; cases h
                  | «ok» pt =>
                    rcases pt with ⟨targetPos, expectedNi⟩
                    rw [htgt] at h; dsimp only at h
                    have htargetSpec := resolveRecTarget_sound htgt
                    split at h; swap; · cases h
                    rename_i hqSz
                    have hqSzEq : qIdxs.size = expectedNi := beq_iff_eq.mp hqSz
                    set depth := nparams + leanPos + xs.size
                    set pVars : Array KExpr := Array.ofFn fun i : Fin nparams => .bvar (depth - 1 - i.val)
                    set kRec := kPiTele xs (kApps (.const targetPos (FLevel.params lps.length)) (pVars ++ qIdxs))
                    cases hiR : inferM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel fieldCtx kRec
                        (VEnv.mk (FLevel.params lps.length) fieldVs) s2 with
                    | none => rw [hiR] at h; cases h
                    | some pD0 =>
                      rcases pD0 with ⟨vRecSort, sD0⟩; rw [hiR] at h; dsimp only at h
                      cases hwR : whnfM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel true fieldCtx vRecSort sD0 with
                      | none => rw [hwR] at h; cases h
                      | some pD1 =>
                        rcases pD1 with ⟨wRS, sD1⟩; rw [hwR] at h
                        cases wRS with
                        | sort flR =>
                          dsimp only at h
                          cases hevR : evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kRec
                              (VEnv.mk (FLevel.params lps.length) fieldVs) sD1 with
                          | none => rw [hevR] at h; cases h
                          | some pD =>
                            rcases pD with ⟨vRec, sD⟩; rw [hevR] at h; dsimp only at h
                            cases hcvR : convM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel fieldCtx
                                vFieldFtemp vRec sD with
                            | mk eqOk sE =>
                              rw [hcvR] at h; dsimp only at h
                              cases eqOk with
                              | false => cases hhf : sE.hitFuel <;> simp [hhf] at h
                              | true =>
                                simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                                obtain ⟨rfl, rfl⟩ := h
                                obtain ⟨hsD0, rec_s, T_r, hdRec, hvRS, hRecTy⟩ :=
                                  inferM_sound hE hkE hka hs2 hΓv hctx hρ (envTyped_id hΓv) hiR
                                    rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                                rw [expr_instL_param_subst_id] at hRecTy
                                have ⟨_, hTrSort⟩ := hRecTy.regular
                                obtain ⟨hsD1, rRS, hrRSRep, hdefRS⟩ :=
                                  whnfM_sound hE hkE hka hsD0 hΓv hctx hvRS ⟨_, hTrSort⟩ hwR
                                cases hrRSRep with
                                | sort hrlR =>
                                  rename_i rlR
                                  have hRecSort : E_Ftemp[Γ_val] ⊢ rec_s : .sort ⟦rlR⟧ :=
                                    (TypeEq.ofDefEq (hdefRS _ hTrSort)).conv hRecTy
                                  obtain ⟨hsD, rRec, hrRecRep, hdefRec⟩ :=
                                    evalM_sound hE hkE hka hsD1 hΓv hdRec hρ hevR
                                  rw [expr_instL_param_subst_id] at hdefRec
                                  have hRecEqV : E_Ftemp[Γ_val] ⊢ rec_s ≡ rRec : .sort ⟦rlR⟧ :=
                                    hdefRec _ hRecSort
                                  obtain ⟨hsE, hconvPost⟩ := convM_sound hE hkE hka hsD hcvR
                                  have hEqV := hconvPost rfl hΓv hctx hOrigRep hrRecRep hOrigEq.right hRecEqV.right
                                  have hTyEq : E_Ftemp[Γ_syn] ⊢ orig_s ≡ rec_s typ :=
                                    (TypeEq.ofDefEq (hcv.toLeft hOrigEq)).trans
                                      ((TypeEq.ofDefEq (hcv.toLeft hEqV)).trans
                                        (TypeEq.ofDefEq (hcv.toLeft hRecEqV)).symm)
                                  refine ⟨hsE, ⟨kg, xsExp, idxsExp, htrace, htrXs, htrIxs⟩,
                                    fun j hj => ?_, fun ix hix => ?_,
                                    targetPos, expectedNi, htargetSpec, hqSzEq,
                                    kFieldFtemp, orig_s, rec_s, htr, hdOrig, hdRec, hTyEq⟩
                                  · have h1 := hclAll.1 j hj
                                    simp only [Array.getElem?_eq_getElem hj, Bool.and_eq_true,
                                      Bool.not_eq_true'] at h1
                                    exact h1
                                  · obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hix)
                                    exact hclAll.2 idx hidx
                        | _ => cases h
        | _ => cases h
private theorem checkPrimCtorFieldsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams : Nat} {primNindices auxNindices : Array Nat}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp) :
    ∀ {leanPos : Nat} {pairs : List (Export.Expr × Export.Expr)}
      {Γ_syn Γ_val : Ctx ζFt lps.length 0 (nparams + leanPos)}
      {fieldCtx : VCtx} {fieldVs : List Val} {earlierRec earlierRecOut : List Nat}
      {ordLeanPos ordLeanPosOut : Array Nat} {ordFields ordFieldsOut : Array KField}
      {ordCtxE : VCtx} {ordVsE : List Val}
      {rawRecs rawRecsOut : Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr)}
      {fSt fStOut inferSt inferStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      E_Ftemp[Γ_syn] ⊢ ok → E_Ftemp[Γ_val] ⊢ ok →
      VCtxRep E_Ftemp Γ_val fieldCtx → CtxConv E_Ftemp Γ_syn Γ_val →
      EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) fieldVs) RawLevel.param Subst.id →
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ_syn (pairs.map Prod.snd) →
      checkPrimCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
        leanPos pairs fieldCtx fieldVs earlierRec ordLeanPos ordFields ordCtxE ordVsE rawRecs fSt inferSt =
        .ok (ordLeanPosOut, ordFieldsOut, rawRecsOut, earlierRecOut, fStOut, inferStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams primNindices auxNindices
        leanPos Γ_syn earlierRec ordLeanPos ordFields rawRecs pairs
        ordLeanPosOut ordFieldsOut rawRecsOut earlierRecOut
  | _, List.nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfSt, _, _, _, _, _, _, h => by
    unfold checkPrimCtorFieldsInFTemp at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, hp4⟩
    rcases Prod.mk.inj hp4 with ⟨rfl, hp5⟩
    rcases Prod.mk.inj hp5 with ⟨rfl, rfl⟩
    exact ⟨hfSt, rfl, rfl, rfl, rfl⟩
  | leanPos, (fExprOrig, fExprRepl) :: rest, Γ_syn, Γ_val, fieldCtx, fieldVs, earlierRec, earlierRecOut,
      ordLeanPos, ordLeanPosOut, ordFields, ordFieldsOut, ordCtxE, ordVsE, rawRecs, rawRecsOut,
      fSt, fStOut, inferSt, inferStOut, hfSt, hΓs, hΓv, hctx, hcv, hρ, hfsb, h => by
    obtain ⟨kField0, A, u, htr0, hdA, hA_s, _, hfsbRest⟩ := hfsb
    unfold checkPrimCtorFieldsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    rw [htr0] at h; dsimp only at h
    cases hev : evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kField0
        (VEnv.mk (FLevel.params lps.length) fieldVs) fSt with
    | none => rw [hev] at h; cases h
    | some p1 =>
      rcases p1 with ⟨vFieldFtemp, fSt1⟩; rw [hev] at h; dsimp only at h
      cases hcls : classifyFieldInFTemp stFtemp kg p0 numPrim lps.length nparams leanPos lps sortNames
          primNindices auxNindices earlierRec fieldCtx fieldVs fExprRepl kField0 vFieldFtemp fSt1 with
      | error _ => rw [hcls] at h; cases h
      | «ok» p2 =>
        rcases p2 with ⟨fClass, fSt2⟩; rw [hcls] at h; dsimp only at h
        have hA_v : E_Ftemp[Γ_val] ⊢ A : .sort u := hcv.toRight hA_s
        obtain ⟨hfSt1, rA, hrARep, hdefA⟩ := evalM_sound hE hkE hka hfSt hΓv hdA hρ hev
        rw [expr_instL_param_subst_id] at hdefA
        have hrAEq_v : E_Ftemp[Γ_val] ⊢ A ≡ rA : .sort u := hdefA _ hA_v
        have hrAEq_s : E_Ftemp[Γ_syn] ⊢ A ≡ rA : .sort u := hcv.toLeft hrAEq_v
        obtain ⟨hfSt2, hClassified⟩ := classifyFieldInFTemp_sound hE hkE hka hfSt1 hΓv hctx hcv hρ
          htr0 hdA hrARep hrAEq_v hcls
        have hΓs1 : E_Ftemp[Γ_syn.snoc A] ⊢ ok := .snoc hΓs ⟨u, hA_s⟩
        have hΓv1 : E_Ftemp[Γ_val.snoc rA] ⊢ ok := .snoc hΓv ⟨u, hrAEq_v.right⟩
        have hctx1 : VCtxRep E_Ftemp (Γ_val.snoc rA) (fieldCtx.push vFieldFtemp) := hctx.push hΓv1 hrARep
        have hcv1 : CtxConv E_Ftemp (Γ_syn.snoc A) (Γ_val.snoc rA) := .snoc hcv (.ofDefEq hrAEq_s)
        have hρ1 : EnvRep E_Ftemp (Γ_val.snoc rA)
            (VEnv.mk (FLevel.params lps.length) (Val.neutral (.var (nparams + leanPos)) List.nil :: fieldVs))
            RawLevel.param Subst.id := envRep_snoc_fresh rA hρ
        cases fClass with
        | ordinaryFast =>
          dsimp only at h
          cases htrO : translateExportExpr st lps List.nil true
              (some (mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size)) 0 fExprOrig with
          | error _ => rw [htrO] at h; cases h
          | «ok» kOrdTy =>
            rw [htrO] at h; dsimp only at h
            cases hinfO : inferFieldSort st.kE st.ka lps.length st.fuel ordCtxE ordVsE kOrdTy inferSt with
            | error _ => rw [hinfO] at h; cases h
            | «ok» pO =>
              rcases pO with ⟨uO, st1⟩; rw [hinfO] at h; dsimp only at h
              cases hevO : evalM st.kE st.ka lps.length st.fuel kOrdTy (VEnv.mk (FLevel.params lps.length) ordVsE) st1 with
              | none => rw [hevO] at h; cases h
              | some pO2 =>
                rcases pO2 with ⟨vOrdTy, st2⟩; rw [hevO] at h; dsimp only at h
                obtain ⟨hfStOut, hrest⟩ := checkPrimCtorFieldsInFTemp_sound hE hkE hka
                  (leanPos := leanPos + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
                  hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
                exact ⟨hfStOut, .ordinaryFast, kField0, A, htr0, hdA, hClassified, kOrdTy, uO, htrO, hrest⟩
        | ordinaryWhnf kClean =>
          dsimp only at h
          cases hrm : kExprRemapBVars (mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size) 0 kClean with
          | none => rw [hrm] at h; cases h
          | some kOrdRaw =>
            rw [hrm] at h; dsimp only at h
            cases hsat : saturateAllInds st.kE p0 nparams primNindices kOrdRaw with
            | error _ => rw [hsat] at h; cases h
            | «ok» kOrdTy =>
              rw [hsat] at h; dsimp only at h
              cases hinfO : inferFieldSort st.kE st.ka lps.length st.fuel ordCtxE ordVsE kOrdTy inferSt with
              | error _ => rw [hinfO] at h; cases h
              | «ok» pO =>
                rcases pO with ⟨uO, st1⟩; rw [hinfO] at h; dsimp only at h
                cases hevO : evalM st.kE st.ka lps.length st.fuel kOrdTy (VEnv.mk (FLevel.params lps.length) ordVsE) st1 with
                | none => rw [hevO] at h; cases h
                | some pO2 =>
                  rcases pO2 with ⟨vOrdTy, st2⟩; rw [hevO] at h; dsimp only at h
                  obtain ⟨hfStOut, hrest⟩ := checkPrimCtorFieldsInFTemp_sound hE hkE hka
                    (leanPos := leanPos + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
                    hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
                  exact ⟨hfStOut, .ordinaryWhnf kClean, kField0, A, htr0, hdA, hClassified, kOrdRaw, kOrdTy, uO, hrm, hsat, hrest⟩
        | recursive xs target qIdxs =>
          dsimp only at h
          obtain ⟨hfStOut, hrest⟩ := checkPrimCtorFieldsInFTemp_sound hE hkE hka
            (leanPos := leanPos + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
            hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
          exact ⟨hfStOut, .recursive xs target qIdxs, kField0, A, htr0, hdA, hClassified, hrest⟩

private theorem checkPrimSortCtorsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams : Nat} {primNindices auxNindices : Array Nat}
    {ΔP_syn ΔP_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val} {pCtxE : VCtx} {pVsE : List Val}
    {ctors : List Export.Constructor} {ty : Export.InductiveType} {s : Nat}
    {sRepl : Array Export.Expr}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hΔPs : E_Ftemp[ΔP_syn] ⊢ ok) (hΔPv : E_Ftemp[ΔP_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp ΔP_val pCtxF) (hcv : CtxConv E_Ftemp ΔP_syn ΔP_val)
    (hρ : EnvRep E_Ftemp ΔP_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id)
    (hPrimB : ∀ bodyRepl ∈ sRepl.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn (peelForallsDirect bodyRepl).1.toList)
    (hniS : primNindices[s]? = some ty.numIndices) :
    ∀ {c : Nat} {cnames : List Name} {sCtors sCtorsOut : Array KCtor}
      {sOrders sOrdersOut : Array (Array Nat)} {fSt fStOut inferSt inferStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      sCtors.size = c → sOrders.size = c →
      checkPrimSortCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
        pCtxF pVsF pCtxE pVsE ctors ty s sRepl c cnames sCtors sOrders fSt inferSt =
        .ok (sCtorsOut, sOrdersOut, fStOut, inferStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      sCtorsOut.size = c + cnames.length ∧
      sOrdersOut.size = c + cnames.length ∧
      (∀ (i : Nat) (x : KCtor), sCtors[i]? = some x → sCtorsOut[i]? = some x) ∧
      (∀ (i : Nat) (x : Array Nat), sOrders[i]? = some x → sOrdersOut[i]? = some x) ∧
      (∀ (i : Nat) (cn : Name), cnames[i]? = some cn →
        ∃ (ctor : Export.Constructor) (kc : KCtor) (restRepl ctorRestOrig : Export.Expr)
          (ordLeanPos : Array Nat) (rawRecs : Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr))
          (earlierRec : List Nat),
          ctor ∈ ctors ∧ ctor.name = cn ∧
          sCtorsOut[c + i]? = some kc ∧
          sRepl[c + i]? = some restRepl ∧
          (takeForallsDirect? nparams ctor.type).map Prod.snd = some ctorRestOrig ∧
          let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
          let (fieldExprsRepl, ctorCodRepl) := peelForallsDirect restRepl
          fieldExprsOrig.size = ctor.numFields ∧
          fieldExprsRepl.size = ctor.numFields ∧
          PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams
            primNindices auxNindices 0 ΔP_syn List.nil #[] #[] #[]
            (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
            ordLeanPos kc.ordinary rawRecs earlierRec ∧
          thinPrimRecFields st.kE p0 nparams kc.ordinary.size primNindices ordLeanPos rawRecs.toList #[] =
            .ok kc.recursive ∧
          sOrdersOut[c + i]? = some (ordLeanPos ++ rawRecs.map (·.1)) ∧
          let (codHd, codArgs) := spineOfExport ctorCodRepl
          codHd = .const ty.name (lps.map Export.Level.param) ∧
          codArgs.length = nparams + ty.numIndices ∧
          paramArgsMatch nparams fieldExprsRepl.size codArgs = true ∧
          (∀ ix ∈ codArgs.drop nparams,
            hasOccActive sortNames ix = false ∧
            independentRec fieldExprsRepl.size earlierRec 0 ix = true) ∧
          translateResIdxs st lps (mkOrdPosBVarMap ordLeanPos nparams fieldExprsRepl.size kc.ordinary.size)
            (codArgs.drop nparams) #[] = .ok kc.targetIndices)
  | c, List.nil, sCtors, sCtorsOut, sOrders, sOrdersOut, fSt, fStOut, inferSt, inferStOut,
      hfSt, hcsz, hosz, h => by
    unfold checkPrimSortCtorsInFTemp at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
    exact ⟨hfSt, by simp [hcsz], by simp [hosz], fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hi => by cases hi⟩
  | c, cname :: rest, sCtors, sCtorsOut, sOrders, sOrdersOut, fSt, fStOut, inferSt, inferStOut,
      hfSt, hcsz, hosz, h => by
    unfold checkPrimSortCtorsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hfind : ctors.find? (·.name == cname) with
    | none => rw [hfind] at h; cases h
    | some ctor =>
      rw [hfind] at h; dsimp only at h
      cases hsr : sRepl[c]? with
      | none => rw [hsr] at h; cases h
      | some restRepl =>
        rw [hsr] at h; dsimp only at h
        cases htf : takeForallsDirect nparams ctor.type with
        | error _ => rw [htf] at h; cases h
        | «ok» pOrig =>
          rcases pOrig with ⟨cParamOrig, ctorRestOrig⟩; rw [htf] at h; dsimp only at h
          set fieldExprsOrig := (peelForallsDirect ctorRestOrig).1
          set fieldExprsRepl := (peelForallsDirect restRepl).1
          set ctorCodRepl := (peelForallsDirect restRepl).2
          split at h; swap; · cases h
          rename_i hnfOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hnfOk
          cases hcf : checkPrimCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams
              primNindices auxNindices 0 (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
              pCtxF pVsF List.nil #[] #[] pCtxE pVsE #[] fSt inferSt with
          | error _ => rw [hcf] at h; cases h
          | «ok» rcf =>
            rcases rcf with ⟨ordLeanPos, ordFields, rawRecs, earlierRec, fSt', inferSt'⟩
            rw [hcf] at h; dsimp only at h
            rw [hniS] at h; dsimp only at h
            split at h; swap; · cases h
            rename_i hcodOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hcodOk
            split at h; swap; · cases h
            rename_i hresOk
            cases hthin : thinPrimRecFields st.kE p0 nparams ordFields.size primNindices ordLeanPos rawRecs.toList #[] with
            | error _ => rw [hthin] at h; cases h
            | «ok» recFields =>
              rw [hthin] at h; dsimp only at h
              cases hresTr : translateResIdxs st lps
                  (mkOrdPosBVarMap ordLeanPos nparams fieldExprsRepl.size ordFields.size)
                  ((spineOfExport ctorCodRepl).2.drop nparams) #[] with
              | error _ => rw [hresTr] at h; cases h
              | «ok» resIdxs =>
                rw [hresTr] at h; dsimp only at h
                have hrestMem : restRepl ∈ sRepl.toList := by
                  have hlt : c < sRepl.size := by
                    by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hsr; cases hsr
                  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr
                  exact hsr ▸ Array.getElem_mem_toList hlt
                have hzipSnd : (fieldExprsOrig.toList.zip fieldExprsRepl.toList).map Prod.snd = fieldExprsRepl.toList := by
                  rw [List.map_snd_zip (by simp; omega)]
                have hfsb0 : FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn
                    ((fieldExprsOrig.toList.zip fieldExprsRepl.toList).map Prod.snd) := by
                  rw [hzipSnd]; exact hPrimB restRepl hrestMem
                obtain ⟨hfSt', hclsFields⟩ := checkPrimCtorFieldsInFTemp_sound hE hkE hka
                  (leanPos := 0) (Γ_syn := ΔP_syn) (Γ_val := ΔP_val) hfSt hΔPs hΔPv hctx hcv hρ hfsb0 hcf
                let kc0 : KCtor := { ordinary := ordFields, recursive := recFields, targetIndices := resIdxs }
                let mo0 : Array Nat := ordLeanPos ++ rawRecs.map (·.1)
                obtain ⟨hfStOut, hcszOut, hoszOut, hcMono, hoMono, hrest⟩ :=
                  checkPrimSortCtorsInFTemp_sound hE hkE hka hΔPs hΔPv hctx hcv hρ hPrimB hniS
                    hfSt' (by simp [hcsz]) (by simp [hosz]) h
                refine ⟨hfStOut, by simp; omega, by simp; omega,
                  fun i x hx => hcMono i x (array_getElem?_push_of_some hx),
                  fun i x hx => hoMono i x (array_getElem?_push_of_some hx),
                  fun i cn hi => ?_⟩
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                  have hcmem := List.mem_of_find?_eq_some hfind
                  have hcnEq : ctor.name = cname := beq_iff_eq.mp (List.find?_some (p := fun (x : Export.Constructor) => x.name == cname) hfind)
                  have htf? : takeForallsDirect? nparams ctor.type = some (cParamOrig, ctorRestOrig) := by
                    unfold takeForallsDirect at htf
                    cases hq : takeForallsDirect? nparams ctor.type with
                    | none => rw [hq] at htf; cases htf
                    | some pr => rw [hq] at htf; injection htf with hp; subst hp; rfl
                  have hixAll : ∀ ix ∈ (spineOfExport ctorCodRepl).2.drop nparams,
                      hasOccActive sortNames ix = false ∧
                      independentRec fieldExprsRepl.size earlierRec 0 ix = true := by
                    intro ix hix
                    have h1 := Array.all_eq_true_iff_forall_mem.mp hresOk ix (by simpa using hix)
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
                    exact h1
                  refine ⟨ctor, kc0, restRepl, ctorRestOrig, ordLeanPos, rawRecs, earlierRec,
                    hcmem, hcnEq,
                    by rw [Nat.add_zero]; exact hcMono c kc0 (by rw [← hcsz]; simp [kc0]),
                    by rw [Nat.add_zero]; exact hsr,
                    by simp [htf?],
                    hnfOk.2.trans hnfOk.1.symm, hnfOk.1.symm, hclsFields, hthin,
                    by rw [Nat.add_zero]; exact hoMono c mo0 (by rw [← hosz]; simp [mo0]),
                    hcodOk.1.1, hcodOk.1.2, hcodOk.2, hixAll, hresTr⟩
                | succ i =>
                  simp only [List.getElem?_cons_succ] at hi
                  simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest i cn hi

private theorem checkPrimSortsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams : Nat} {primNindices auxNindices : Array Nat}
    {ΔP_syn ΔP_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val} {pCtxE : VCtx} {pVsE : List Val}
    {ctors : List Export.Constructor} {primReplaced : Array (Array Export.Expr)}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hΔPs : E_Ftemp[ΔP_syn] ⊢ ok) (hΔPv : E_Ftemp[ΔP_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp ΔP_val pCtxF) (hcv : CtxConv E_Ftemp ΔP_syn ΔP_val)
    (hρ : EnvRep E_Ftemp ΔP_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id)
    (hPrimB : ∀ sBodies ∈ primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn (peelForallsDirect bodyRepl).1.toList) :
    ∀ {s : Nat} {types : List Export.InductiveType}
      {kCtors kCtorsOut : Array (Array KCtor)} {metaOrders metaOrdersOut : Array (Array (Array Nat))}
      {fSt fStOut inferSt inferStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      kCtors.size = s → metaOrders.size = s →
      (∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty → primNindices[s + i]? = some ty.numIndices) →
      checkPrimSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
        pCtxF pVsF pCtxE pVsE ctors primReplaced s types kCtors metaOrders fSt inferSt =
        .ok (kCtorsOut, metaOrdersOut, fStOut, inferStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      kCtorsOut.size = s + types.length ∧
      metaOrdersOut.size = s + types.length ∧
      (∀ (i : Nat) (x : Array KCtor), kCtors[i]? = some x → kCtorsOut[i]? = some x) ∧
      (∀ (i : Nat) (x : Array (Array Nat)), metaOrders[i]? = some x → metaOrdersOut[i]? = some x) ∧
      (∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
        ∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
          ∃ (ctor : Export.Constructor) (kc : KCtor) (restRepl ctorRestOrig : Export.Expr)
            (ordLeanPos : Array Nat) (rawRecs : Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr))
            (earlierRec : List Nat),
            ctor ∈ ctors ∧ ctor.name = cn ∧
            kCtorsOut[s + i]?.bind (·[c]?) = some kc ∧
            primReplaced[s + i]?.bind (·[c]?) = some restRepl ∧
            (takeForallsDirect? nparams ctor.type).map Prod.snd = some ctorRestOrig ∧
            let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
            let (fieldExprsRepl, ctorCodRepl) := peelForallsDirect restRepl
            fieldExprsOrig.size = ctor.numFields ∧
            fieldExprsRepl.size = ctor.numFields ∧
            PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams
              primNindices auxNindices 0 ΔP_syn List.nil #[] #[] #[]
              (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
              ordLeanPos kc.ordinary rawRecs earlierRec ∧
            thinPrimRecFields st.kE p0 nparams kc.ordinary.size primNindices ordLeanPos rawRecs.toList #[] =
              .ok kc.recursive ∧
            metaOrdersOut[s + i]?.bind (·[c]?) = some (ordLeanPos ++ rawRecs.map (·.1)) ∧
            let (codHd, codArgs) := spineOfExport ctorCodRepl
            codHd = .const ty.name (lps.map Export.Level.param) ∧
            codArgs.length = nparams + ty.numIndices ∧
            paramArgsMatch nparams fieldExprsRepl.size codArgs = true ∧
            (∀ ix ∈ codArgs.drop nparams,
              hasOccActive sortNames ix = false ∧
              independentRec fieldExprsRepl.size earlierRec 0 ix = true) ∧
            translateResIdxs st lps (mkOrdPosBVarMap ordLeanPos nparams fieldExprsRepl.size kc.ordinary.size)
              (codArgs.drop nparams) #[] = .ok kc.targetIndices)
  | s, List.nil, kCtors, kCtorsOut, metaOrders, metaOrdersOut, fSt, fStOut, inferSt, inferStOut,
      hfSt, hksz, hmsz, _, h => by
    unfold checkPrimSortsInFTemp at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
    exact ⟨hfSt, by simp [hksz], by simp [hmsz], fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hi => by cases hi⟩
  | s, ty :: rest, kCtors, kCtorsOut, metaOrders, metaOrdersOut, fSt, fStOut, inferSt, inferStOut,
      hfSt, hksz, hmsz, hniAll, h => by
    unfold checkPrimSortsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hsr : primReplaced[s]? with
    | none => rw [hsr] at h; cases h
    | some sRepl =>
      rw [hsr] at h; dsimp only at h
      cases hsc : checkPrimSortCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams
          primNindices auxNindices pCtxF pVsF pCtxE pVsE ctors ty s sRepl 0 ty.ctors #[] #[] fSt inferSt with
      | error _ => rw [hsc] at h; cases h
      | «ok» rsc =>
        rcases rsc with ⟨sCtors, sOrders, fSt', inferSt'⟩; rw [hsc] at h; dsimp only at h
        have hsMem : sRepl ∈ primReplaced.toList := by
          have hlt : s < primReplaced.size := by
            by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hsr; cases hsr
          rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr
          exact hsr ▸ Array.getElem_mem_toList hlt
        obtain ⟨hfSt', _, _, _, _, hctorsS⟩ := checkPrimSortCtorsInFTemp_sound hE hkE hka
          hΔPs hΔPv hctx hcv hρ (hPrimB sRepl hsMem) (by simpa using hniAll 0 ty rfl) (c := 0) hfSt rfl rfl hsc
        obtain ⟨hfStOut, hkszOut, hmszOut, hkMono, hmMono, hrest⟩ :=
          checkPrimSortsInFTemp_sound hE hkE hka hΔPs hΔPv hctx hcv hρ hPrimB
            hfSt' (by simp [hksz]) (by simp [hmsz])
            (fun i ty' hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hniAll (i + 1) ty' hi) h
        refine ⟨hfStOut, by simp; omega, by simp; omega,
          fun i x hx => hkMono i x (array_getElem?_push_of_some hx),
          fun i x hx => hmMono i x (array_getElem?_push_of_some hx),
          fun i ty0 hi c cn hcn => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          obtain ⟨ctor, kc, restRepl, ctorRestOrig, ordLeanPos, rawRecs, earlierRec,
            h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hctorsS c cn hcn
          simp only [Nat.zero_add] at h3 h4 h10
          have hkAt : kCtorsOut[s]? = some sCtors := hkMono s sCtors (by rw [← hksz]; simp)
          have hmAt : metaOrdersOut[s]? = some sOrders := hmMono s sOrders (by rw [← hmsz]; simp)
          exact ⟨ctor, kc, restRepl, ctorRestOrig, ordLeanPos, rawRecs, earlierRec,
            h1, h2, by simp [hkAt, h3], by simp [hsr, h4], h5, h6, h7, h8, h9,
            by simp [hmAt, h10], h11, h12, h13, h14, h15⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest i ty0 hi c cn hcn

private theorem checkAuxCtorFieldsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams nTot : Nat}
    {primNindices auxNindices toMetaA : Array Nat}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp) :
    ∀ {o : Nat} {fields : List Export.Expr}
      {Γ_syn Γ_val : Ctx ζFt lps.length 0 (nparams + o)}
      {fieldCtx : VCtx} {fieldVs : List Val} {earlierRec earlierRecOut : List Nat}
      {ihFieldPos ihFieldPosOut : Array Nat}
      {ihTele ihTeleOut : Array (Array KExpr)}
      {ihTarget ihTargetOut : Array (Sum Nat Nat)}
      {ihIndices ihIndicesOut : Array (Array KExpr)}
      {fSt fStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      E_Ftemp[Γ_syn] ⊢ ok → E_Ftemp[Γ_val] ⊢ ok →
      VCtxRep E_Ftemp Γ_val fieldCtx → CtxConv E_Ftemp Γ_syn Γ_val →
      EnvRep E_Ftemp Γ_val (VEnv.mk (FLevel.params lps.length) fieldVs) RawLevel.param Subst.id →
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL Γ_syn fields →
      checkAuxCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams nTot
        primNindices auxNindices toMetaA o fields fieldCtx fieldVs earlierRec
        ihFieldPos ihTele ihTarget ihIndices fSt =
        .ok (ihFieldPosOut, ihTeleOut, ihTargetOut, ihIndicesOut, earlierRecOut, fStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams nTot
        primNindices auxNindices toMetaA o Γ_syn earlierRec ihFieldPos ihTele ihTarget ihIndices fields
        ihFieldPosOut ihTeleOut ihTargetOut ihIndicesOut earlierRecOut
  | _, List.nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfSt, _, _, _, _, _, _, h => by
    unfold checkAuxCtorFieldsInFTemp at h; injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, hp4⟩
    rcases Prod.mk.inj hp4 with ⟨rfl, hp5⟩
    rcases Prod.mk.inj hp5 with ⟨rfl, rfl⟩
    exact ⟨hfSt, rfl, rfl, rfl, rfl, rfl⟩
  | o, fExprRepl :: rest, Γ_syn, Γ_val, fieldCtx, fieldVs, earlierRec, earlierRecOut,
      ihFieldPos, ihFieldPosOut, ihTele, ihTeleOut, ihTarget, ihTargetOut, ihIndices, ihIndicesOut,
      fSt, fStOut, hfSt, hΓs, hΓv, hctx, hcv, hρ, hfsb, h => by
    obtain ⟨kField0, A, u, htr0, hdA, hA_s, _, hfsbRest⟩ := hfsb
    unfold checkAuxCtorFieldsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    rw [htr0] at h; dsimp only at h
    cases hev : evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kField0
        (VEnv.mk (FLevel.params lps.length) fieldVs) fSt with
    | none => rw [hev] at h; cases h
    | some p1 =>
      rcases p1 with ⟨vFieldFtemp, fSt1⟩; rw [hev] at h; dsimp only at h
      cases hcls : classifyFieldInFTemp stFtemp kg p0 numPrim lps.length nparams o lps sortNames
          primNindices auxNindices earlierRec fieldCtx fieldVs fExprRepl kField0 vFieldFtemp fSt1 with
      | error _ => rw [hcls] at h; cases h
      | «ok» p2 =>
        rcases p2 with ⟨fClass, fSt2⟩; rw [hcls] at h; dsimp only at h
        have hA_v : E_Ftemp[Γ_val] ⊢ A : .sort u := hcv.toRight hA_s
        obtain ⟨hfSt1, rA, hrARep, hdefA⟩ := evalM_sound hE hkE hka hfSt hΓv hdA hρ hev
        rw [expr_instL_param_subst_id] at hdefA
        have hrAEq_v : E_Ftemp[Γ_val] ⊢ A ≡ rA : .sort u := hdefA _ hA_v
        have hrAEq_s : E_Ftemp[Γ_syn] ⊢ A ≡ rA : .sort u := hcv.toLeft hrAEq_v
        obtain ⟨hfSt2, hClassified⟩ := classifyFieldInFTemp_sound hE hkE hka hfSt1 hΓv hctx hcv hρ
          htr0 hdA hrARep hrAEq_v hcls
        have hΓs1 : E_Ftemp[Γ_syn.snoc A] ⊢ ok := .snoc hΓs ⟨u, hA_s⟩
        have hΓv1 : E_Ftemp[Γ_val.snoc rA] ⊢ ok := .snoc hΓv ⟨u, hrAEq_v.right⟩
        have hctx1 : VCtxRep E_Ftemp (Γ_val.snoc rA) (fieldCtx.push vFieldFtemp) := hctx.push hΓv1 hrARep
        have hcv1 : CtxConv E_Ftemp (Γ_syn.snoc A) (Γ_val.snoc rA) := .snoc hcv (.ofDefEq hrAEq_s)
        have hρ1 : EnvRep E_Ftemp (Γ_val.snoc rA)
            (VEnv.mk (FLevel.params lps.length) (Val.neutral (.var (nparams + o)) List.nil :: fieldVs))
            RawLevel.param Subst.id := envRep_snoc_fresh rA hρ
        cases fClass with
        | ordinaryFast =>
          dsimp only at h
          obtain ⟨hfStOut, hrest⟩ := checkAuxCtorFieldsInFTemp_sound hE hkE hka
            (o := o + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
            hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
          exact ⟨hfStOut, .ordinaryFast, kField0, A, htr0, hdA, hClassified, hrest⟩
        | ordinaryWhnf kClean =>
          dsimp only at h
          obtain ⟨hfStOut, hrest⟩ := checkAuxCtorFieldsInFTemp_sound hE hkE hka
            (o := o + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
            hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
          exact ⟨hfStOut, .ordinaryWhnf kClean, kField0, A, htr0, hdA, hClassified, hrest⟩
        | recursive xs target qIdxs =>
          dsimp only at h
          cases hm : toMetaA[o]? with
          | none => rw [hm] at h; cases h
          | some m =>
            rw [hm] at h; dsimp only at h
            cases hxsM : remapSaturateTele st.kE p0 nparams primNindices (mkAuxFieldBVarMap toMetaA nparams o nTot)
                0 xs.toList #[] with
            | error _ => rw [hxsM] at h; cases h
            | «ok» xsMapped =>
              rw [hxsM] at h; dsimp only at h
              cases hixM : remapSaturateAt st.kE p0 nparams primNindices (mkAuxFieldBVarMap toMetaA nparams o nTot)
                  xs.size qIdxs.toList #[] with
              | error _ => rw [hixM] at h; cases h
              | «ok» idxsMapped =>
                rw [hixM] at h; dsimp only at h
                obtain ⟨hfStOut, hrest⟩ := checkAuxCtorFieldsInFTemp_sound hE hkE hka
                  (o := o + 1) (Γ_syn := Γ_syn.snoc A) (Γ_val := Γ_val.snoc rA)
                  hfSt2 hΓs1 hΓv1 hctx1 hcv1 hρ1 hfsbRest h
                exact ⟨hfStOut, .recursive xs target qIdxs, kField0, A, htr0, hdA, hClassified,
                  m, xsMapped, idxsMapped, hm, hxsM, hixM, hrest⟩

private theorem checkAuxCtorsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams a : Nat}
    {primNindices auxNindices : Array Nat}
    {ΔP_syn ΔP_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val}
    {spec : AuxKSpec} {sOrdersA : Array (Array Nat)} {aRepl : Array Export.Expr}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hΔPs : E_Ftemp[ΔP_syn] ⊢ ok) (hΔPv : E_Ftemp[ΔP_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp ΔP_val pCtxF) (hcv : CtxConv E_Ftemp ΔP_syn ΔP_val)
    (hρ : EnvRep E_Ftemp ΔP_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id)
    (hAuxB : ∀ bodyRepl ∈ aRepl.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn (peelForallsDirect bodyRepl).1.toList) :
    ∀ {cA : Nat} {ctorsRest : List KCtor} {auxCtors auxCtorsOut : Array KAuxCtor} {fSt fStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      auxCtors.size = cA →
      checkAuxCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams a
        primNindices auxNindices pCtxF pVsF spec sOrdersA aRepl cA ctorsRest auxCtors fSt =
        .ok (auxCtorsOut, fStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      auxCtorsOut.size = cA + ctorsRest.length ∧
      (∀ (i : Nat) (x : KAuxCtor), auxCtors[i]? = some x → auxCtorsOut[i]? = some x) ∧
      (∀ (i : Nat) (kcA : KCtor), ctorsRest[i]? = some kcA →
        ∃ (kac : KAuxCtor) (moA toMetaA toLeanA : Array Nat) (bodyRepl auxCod : Export.Expr)
          (auxFieldExprs : Array Export.Expr) (earlierRec : List Nat),
          let nTot := kcA.ordinary.size + kcA.recursive.size
          auxCtorsOut[cA + i]? = some kac ∧
          sOrdersA[cA + i]? = some moA ∧
          orderMapsArr? moA nTot = some (toMetaA, toLeanA) ∧
          aRepl[cA + i]? = some bodyRepl ∧
          takeForallsDirect? nTot bodyRepl = some (auxFieldExprs, auxCod) ∧
          kac.ctorNfields = kcA.ordinary.size ∧
          kac.ctorNrecFields = kcA.recursive.size ∧
          AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams nTot
            primNindices auxNindices toMetaA 0 ΔP_syn List.nil #[] #[] #[] #[] auxFieldExprs.toList
            kac.ihFieldPos kac.ihTele kac.ihTarget kac.ihIndices earlierRec ∧
          let (codHd, codArgs) := spineOfExport auxCod
          codHd = .const (auxPlaceholderName a) (lps.map Export.Level.param) ∧
          codArgs.length = nparams + spec.nindices ∧
          paramArgsMatch nparams nTot codArgs = true ∧
          ∀ ix ∈ codArgs.drop nparams,
            hasOccActive sortNames ix = false ∧
            independentRec nTot earlierRec 0 ix = true)
  | cA, List.nil, auxCtors, auxCtorsOut, fSt, fStOut, hfSt, hsz, h => by
    unfold checkAuxCtorsInFTemp at h; injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨hfSt, by simp [hsz], fun _ _ hx => hx, fun _ _ hi => by cases hi⟩
  | cA, kcA :: rest, auxCtors, auxCtorsOut, fSt, fStOut, hfSt, hsz, h => by
    unfold checkAuxCtorsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    set nTot := kcA.ordinary.size + kcA.recursive.size
    cases hmo : sOrdersA[cA]? with
    | none => rw [hmo] at h; cases h
    | some moA =>
      rw [hmo] at h; dsimp only at h
      cases hom : orderMapsArr? moA nTot with
      | none => rw [hom] at h; cases h
      | some omP =>
        rcases omP with ⟨toMetaA, toLeanA⟩; rw [hom] at h; dsimp only at h
        cases hbr : aRepl[cA]? with
        | none => rw [hbr] at h; cases h
        | some bodyRepl =>
          rw [hbr] at h; dsimp only at h
          cases htf : takeForallsDirect nTot bodyRepl with
          | error _ => rw [htf] at h; cases h
          | «ok» tfP =>
            rcases tfP with ⟨auxFieldExprs, auxCod⟩; rw [htf] at h; dsimp only at h
            cases hcf : checkAuxCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams nTot
                primNindices auxNindices toMetaA 0 auxFieldExprs.toList pCtxF pVsF List.nil
                #[] #[] #[] #[] fSt with
            | error _ => rw [hcf] at h; cases h
            | «ok» rcf =>
              rcases rcf with ⟨ihFieldPos, ihTele, ihTarget, ihIndices, earlierRec, fSt'⟩
              rw [hcf] at h; dsimp only at h
              split at h; swap; · cases h
              rename_i hcodOk
              simp only [Bool.and_eq_true, beq_iff_eq] at hcodOk
              split at h; swap; · cases h
              rename_i hixOk
              have htf? : takeForallsDirect? nTot bodyRepl = some (auxFieldExprs, auxCod) := by
                unfold takeForallsDirect at htf
                cases hq : takeForallsDirect? nTot bodyRepl with
                | none => rw [hq] at htf; cases htf
                | some pr => rw [hq] at htf; injection htf with hp; subst hp; rfl
              have hbrMem : bodyRepl ∈ aRepl.toList := by
                have hlt : cA < aRepl.size := by
                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hbr; cases hbr
                rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hbr
                exact hbr ▸ Array.getElem_mem_toList hlt
              have hfsb0 : FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn auxFieldExprs.toList := by
                have hfull := hAuxB bodyRepl hbrMem
                rw [takeForallsDirect_prefix_peel nTot bodyRepl auxFieldExprs auxCod htf?] at hfull
                exact fieldSortsBoundedInFTemp_prefix hfull
              obtain ⟨hfSt', hclsFields⟩ := checkAuxCtorFieldsInFTemp_sound hE hkE hka
                (o := 0) (Γ_syn := ΔP_syn) (Γ_val := ΔP_val) hfSt hΔPs hΔPv hctx hcv hρ hfsb0 hcf
              let kac0 : KAuxCtor := {
                ctorNfields := kcA.ordinary.size, ctorNrecFields := kcA.recursive.size,
                ihFieldPos, ihTarget, ihTele, ihIndices
              }
              obtain ⟨hfStOut, hszOut, hMono, hrest⟩ :=
                checkAuxCtorsInFTemp_sound hE hkE hka hΔPs hΔPv hctx hcv hρ hAuxB hfSt' (by simp [hsz]) h
              refine ⟨hfStOut, by simp; omega, fun i x hx => hMono i x (array_getElem?_push_of_some hx),
                fun i kc0 hi => ?_⟩
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                have hixAll : ∀ ix ∈ (spineOfExport auxCod).2.drop nparams,
                    hasOccActive sortNames ix = false ∧ independentRec nTot earlierRec 0 ix = true := by
                  intro ix hix
                  have h1 := List.all_eq_true.mp hixOk ix hix
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
                  exact h1
                exact ⟨kac0, moA, toMetaA, toLeanA, bodyRepl, auxCod, auxFieldExprs, earlierRec,
                  by rw [Nat.add_zero]; exact hMono cA kac0 (by rw [← hsz]; simp [kac0]),
                  by rw [Nat.add_zero]; exact hmo, hom,
                  by rw [Nat.add_zero]; exact hbr, htf?, rfl, rfl, hclsFields,
                  hcodOk.1.1, hcodOk.1.2, hcodOk.2, hixAll⟩
              | succ i =>
                simp only [List.getElem?_cons_succ] at hi
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest i kc0 hi

private theorem checkAuxSortsInFTemp_sound {ζFt : Sigs} {st stFtemp : RawState}
    {E_Ftemp : Env ζFt} {kg : KGadgets} {lps sortNames : List Name}
    {rL : RawLevel lps.length} {p0 numPrim nparams : Nat}
    {primNindices auxNindices : Array Nat}
    {ΔP_syn ΔP_val : Ctx ζFt lps.length 0 nparams}
    {pCtxF : VCtx} {pVsF : List Val}
    {auxKSpecs : Array AuxKSpec} {auxReplaced : Array (Array Export.Expr)}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hΔPs : E_Ftemp[ΔP_syn] ⊢ ok) (hΔPv : E_Ftemp[ΔP_val] ⊢ ok)
    (hctx : VCtxRep E_Ftemp ΔP_val pCtxF) (hcv : CtxConv E_Ftemp ΔP_syn ΔP_val)
    (hρ : EnvRep E_Ftemp ΔP_val (VEnv.mk (FLevel.params lps.length) pVsF) RawLevel.param Subst.id)
    (hAuxB : ∀ aBodies ∈ auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP_syn (peelForallsDirect bodyRepl).1.toList) :
    ∀ {a : Nat} {keys : List RawAuxKey} {auxSorts auxSortsOut : Array KAuxSort} {fSt fStOut : Store},
      StoreInv E_Ftemp lps.length fSt →
      auxSorts.size = a →
      checkAuxSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams
        primNindices auxNindices pCtxF pVsF auxKSpecs auxReplaced a keys auxSorts fSt =
        .ok (auxSortsOut, fStOut) →
      StoreInv E_Ftemp lps.length fStOut ∧
      auxSortsOut.size = a + keys.length ∧
      (∀ (i : Nat) (x : KAuxSort), auxSorts[i]? = some x → auxSortsOut[i]? = some x) ∧
      (∀ (i : Nat) (hi : i < keys.length),
        ∃ (kaux : KAuxSort) (spec : AuxKSpec) (kIa : KInductive) (ctorsA : Array KCtor)
          (sOrdersA : Array (Array Nat)) (aRepl : Array Export.Expr),
          auxSortsOut[a + i]? = some kaux ∧
          auxKSpecs[a + i]? = some spec ∧
          kaux.containerPos = spec.containerPos ∧
          kaux.sort = spec.sort ∧
          kaux.nindices = spec.nindices ∧
          kaux.levels = spec.levels ∧
          kaux.params = spec.paramsForKI ∧
          st.kE[spec.containerPos]? = some (.inductive kIa) ∧
          kIa.ctors[spec.sort]? = some ctorsA ∧
          st.ctorOrders.get? (spec.containerPos, spec.sort) = some sOrdersA ∧
          auxReplaced[a + i]? = some aRepl ∧
          aRepl.size = ctorsA.size ∧
          kaux.ctors.size = ctorsA.size ∧
          ∀ (cA : Nat) (kcA : KCtor), ctorsA[cA]? = some kcA →
            ∃ (kac : KAuxCtor) (moA toMetaA toLeanA : Array Nat) (bodyRepl auxCod : Export.Expr)
              (auxFieldExprs : Array Export.Expr) (earlierRec : List Nat),
              let nTot := kcA.ordinary.size + kcA.recursive.size
              kaux.ctors[cA]? = some kac ∧
              sOrdersA[cA]? = some moA ∧
              orderMapsArr? moA nTot = some (toMetaA, toLeanA) ∧
              aRepl[cA]? = some bodyRepl ∧
              takeForallsDirect? nTot bodyRepl = some (auxFieldExprs, auxCod) ∧
              kac.ctorNfields = kcA.ordinary.size ∧
              kac.ctorNrecFields = kcA.recursive.size ∧
              AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams nTot
                primNindices auxNindices toMetaA 0 ΔP_syn List.nil #[] #[] #[] #[] auxFieldExprs.toList
                kac.ihFieldPos kac.ihTele kac.ihTarget kac.ihIndices earlierRec ∧
              let (codHd, codArgs) := spineOfExport auxCod
              codHd = .const (auxPlaceholderName (a + i)) (lps.map Export.Level.param) ∧
              codArgs.length = nparams + kaux.nindices ∧
              paramArgsMatch nparams nTot codArgs = true ∧
              ∀ ix ∈ codArgs.drop nparams,
                hasOccActive sortNames ix = false ∧
                independentRec nTot earlierRec 0 ix = true)
  | a, List.nil, auxSorts, auxSortsOut, fSt, fStOut, hfSt, hsz, h => by
    unfold checkAuxSortsInFTemp at h; injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨hfSt, by simp [hsz], fun _ _ hx => hx, fun _ hi => by cases hi⟩
  | a, _ :: rest, auxSorts, auxSortsOut, fSt, fStOut, hfSt, hsz, h => by
    unfold checkAuxSortsInFTemp at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hsp : auxKSpecs[a]? with
    | none => rw [hsp] at h; cases h
    | some spec =>
      rw [hsp] at h; dsimp only at h
      cases har : auxReplaced[a]? with
      | none => rw [har] at h; cases h
      | some aRepl =>
        rw [har] at h; dsimp only at h
        cases hkIa : st.kE[spec.containerPos]? with
        | none => rw [hkIa] at h; cases h
        | some ent =>
          cases ent with
          | «inductive» kIa =>
            rw [hkIa] at h; dsimp only at h
            cases hcs : kIa.ctors[spec.sort]? with
            | none => rw [hcs] at h; cases h
            | some ctorsA =>
              rw [hcs] at h; dsimp only at h
              cases hso : st.ctorOrders.get? (spec.containerPos, spec.sort) with
              | none => rw [hso] at h; cases h
              | some sOrdersA =>
                rw [hso] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i hreplSz
                simp only [beq_iff_eq] at hreplSz
                cases hca : checkAuxCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams a
                    primNindices auxNindices pCtxF pVsF spec sOrdersA aRepl 0 ctorsA.toList #[] fSt with
                | error _ => rw [hca] at h; cases h
                | «ok» rca =>
                  rcases rca with ⟨auxCtors, fSt'⟩; rw [hca] at h; dsimp only at h
                  have haMem : aRepl ∈ auxReplaced.toList := by
                    have hlt : a < auxReplaced.size := by
                      by_contra hge; rw [Array.getElem?_eq_none (by omega)] at har; cases har
                    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at har
                    exact har ▸ Array.getElem_mem_toList hlt
                  obtain ⟨hfSt', hctSz, _, hctRows⟩ := checkAuxCtorsInFTemp_sound hE hkE hka
                    hΔPs hΔPv hctx hcv hρ (hAuxB aRepl haMem) (cA := 0) hfSt rfl hca
                  let kaux0 : KAuxSort := {
                    containerPos := spec.containerPos, sort := spec.sort, nindices := spec.nindices,
                    levels := spec.levels, params := spec.paramsForKI, ctors := auxCtors
                  }
                  obtain ⟨hfStOut, hszOut, hMono, hrest⟩ :=
                    checkAuxSortsInFTemp_sound hE hkE hka hΔPs hΔPv hctx hcv hρ hAuxB
                      hfSt' (by simp [hsz]) h
                  refine ⟨hfStOut, by simp; omega, fun i x hx => hMono i x (array_getElem?_push_of_some hx),
                    fun i hi => ?_⟩
                  cases i with
                  | zero =>
                    refine ⟨kaux0, spec, kIa, ctorsA, sOrdersA, aRepl,
                      by rw [Nat.add_zero]; exact hMono a kaux0 (by rw [← hsz]; simp [kaux0]),
                      by rw [Nat.add_zero]; exact hsp, rfl, rfl, rfl, rfl, rfl, hkIa, hcs, hso,
                      by rw [Nat.add_zero]; exact har, hreplSz, by simpa [kaux0] using hctSz,
                      fun cA kcA hcA => ?_⟩
                    have hcA' : ctorsA.toList[cA]? = some kcA := by simpa using hcA
                    simpa [kaux0] using hctRows cA kcA hcA'
                  | succ i =>
                    simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest i (Nat.lt_of_succ_lt_succ hi)
          | _ => rw [hkIa] at h; cases h

theorem checkStep5Positivity_sound {ζFt : Sigs} {st stFtemp : RawState} {E_Ftemp : Env ζFt}
    {first : Export.InductiveType} {kParams : Array KExpr} {kIndices : Array (Array KExpr)}
    {pVsE : List Val} {pCtxE : VCtx} {inferSt0 : Store}
    {types : List Export.InductiveType} {ctors : List Export.Constructor}
    {disc : DiscoveryResult} {auxKSpecs : Array AuxKSpec}
    {kCtors : Array (Array KCtor)} {metaOrders : Array (Array (Array Nat))} {auxSorts : Array KAuxSort}
    {rL : RawLevel first.levelParams.length} {ΔP : Ctx ζFt first.levelParams.length 0 first.numParams}
    (hE : EnvWF E_Ftemp) (hkE : KEnv.Denotes stFtemp.kE E_Ftemp) (hka : stFtemp.ka.Valid E_Ftemp)
    (hnp : kParams.size = first.numParams)
    (hΔPden : KTele.Denotes E_Ftemp first.levelParams.length 0 first.numParams kParams ΔP)
    (hΔPwf : E_Ftemp[ΔP] ⊢ ok)
    (hniAll : ∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      (kIndices.map Array.size)[s]? = some ty.numIndices)
    (hPrimB : ∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp first.levelParams rL ΔP (peelForallsDirect bodyRepl).1.toList)
    (hAuxB : ∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
      FieldSortsBoundedInFTemp stFtemp E_Ftemp first.levelParams rL ΔP (peelForallsDirect bodyRepl).1.toList)
    (h : checkStep5Positivity st stFtemp first kParams kIndices pVsE pCtxE inferSt0
      types ctors disc auxKSpecs = .ok (kCtors, metaOrders, auxSorts)) :
    metaOrders.size = types.length ∧
    auxSorts.size = disc.auxQueue.size ∧
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      ∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
        ∃ (ctor : Export.Constructor) (kc : KCtor) (restRepl ctorRestOrig : Export.Expr)
          (ordLeanPos : Array Nat) (rawRecs : Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr))
          (earlierRec : List Nat),
          ctor ∈ ctors ∧ ctor.name = cn ∧
          kCtors[s]?.bind (·[c]?) = some kc ∧
          disc.primReplaced[s]?.bind (·[c]?) = some restRepl ∧
          (takeForallsDirect? first.numParams ctor.type).map Prod.snd = some ctorRestOrig ∧
          let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
          let (fieldExprsRepl, ctorCodRepl) := peelForallsDirect restRepl
          fieldExprsOrig.size = ctor.numFields ∧
          fieldExprsRepl.size = ctor.numFields ∧
          PrimCtorFieldsClassified st stFtemp E_Ftemp first.levelParams (types.map (·.name))
            st.kE.size types.length first.numParams (kIndices.map Array.size) (auxKSpecs.map (·.nindices))
            0 ΔP List.nil #[] #[] #[]
            (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
            ordLeanPos kc.ordinary rawRecs earlierRec ∧
          thinPrimRecFields st.kE st.kE.size first.numParams kc.ordinary.size (kIndices.map Array.size)
            ordLeanPos rawRecs.toList #[] = .ok kc.recursive ∧
          metaOrders[s]?.bind (·[c]?) = some (ordLeanPos ++ rawRecs.map (·.1)) ∧
          let (codHd, codArgs) := spineOfExport ctorCodRepl
          codHd = .const ty.name (first.levelParams.map Export.Level.param) ∧
          codArgs.length = first.numParams + ty.numIndices ∧
          paramArgsMatch first.numParams fieldExprsRepl.size codArgs = true ∧
          (∀ ix ∈ codArgs.drop first.numParams,
            hasOccActive (types.map (·.name)) ix = false ∧
            independentRec fieldExprsRepl.size earlierRec 0 ix = true) ∧
          translateResIdxs st first.levelParams
            (mkOrdPosBVarMap ordLeanPos first.numParams fieldExprsRepl.size kc.ordinary.size)
            (codArgs.drop first.numParams) #[] = .ok kc.targetIndices) ∧
    (∀ (a : Nat) (ha : a < disc.auxQueue.size),
      ∃ (kaux : KAuxSort) (spec : AuxKSpec) (kIa : KInductive) (ctorsA : Array KCtor)
        (sOrdersA : Array (Array Nat)) (aRepl : Array Export.Expr),
        auxSorts[a]? = some kaux ∧
        auxKSpecs[a]? = some spec ∧
        kaux.containerPos = spec.containerPos ∧
        kaux.sort = spec.sort ∧
        kaux.nindices = spec.nindices ∧
        kaux.levels = spec.levels ∧
        kaux.params = spec.paramsForKI ∧
        st.kE[spec.containerPos]? = some (.inductive kIa) ∧
        kIa.ctors[spec.sort]? = some ctorsA ∧
        st.ctorOrders.get? (spec.containerPos, spec.sort) = some sOrdersA ∧
        disc.auxReplaced[a]? = some aRepl ∧
        aRepl.size = ctorsA.size ∧
        kaux.ctors.size = ctorsA.size ∧
        ∀ (cA : Nat) (kcA : KCtor), ctorsA[cA]? = some kcA →
          ∃ (kac : KAuxCtor) (moA toMetaA toLeanA : Array Nat) (bodyRepl auxCod : Export.Expr)
            (auxFieldExprs : Array Export.Expr) (earlierRec : List Nat),
            let nTot := kcA.ordinary.size + kcA.recursive.size
            kaux.ctors[cA]? = some kac ∧
            sOrdersA[cA]? = some moA ∧
            orderMapsArr? moA nTot = some (toMetaA, toLeanA) ∧
            aRepl[cA]? = some bodyRepl ∧
            takeForallsDirect? nTot bodyRepl = some (auxFieldExprs, auxCod) ∧
            kac.ctorNfields = kcA.ordinary.size ∧
            kac.ctorNrecFields = kcA.recursive.size ∧
            AuxCtorFieldsClassified st stFtemp E_Ftemp first.levelParams (types.map (·.name))
              st.kE.size types.length first.numParams nTot
              (kIndices.map Array.size) (auxKSpecs.map (·.nindices)) toMetaA
              0 ΔP List.nil #[] #[] #[] #[] auxFieldExprs.toList
              kac.ihFieldPos kac.ihTele kac.ihTarget kac.ihIndices earlierRec ∧
            let (codHd, codArgs) := spineOfExport auxCod
            codHd = .const (auxPlaceholderName a) (first.levelParams.map Export.Level.param) ∧
            codArgs.length = first.numParams + kaux.nindices ∧
            paramArgsMatch first.numParams nTot codArgs = true ∧
            ∀ ix ∈ codArgs.drop first.numParams,
              hasOccActive (types.map (·.name)) ix = false ∧
              independentRec nTot earlierRec 0 ix = true) := by
  unfold checkStep5Positivity at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hev : evalParamTeleInEnv stFtemp.kE stFtemp.ka first.levelParams.length stFtemp.fuel 0
      kParams.toList VCtx.empty List.nil Store.empty with
  | error _ => rw [hev] at h; cases h
  | «ok» pEv =>
    rcases pEv with ⟨pCtxF, pVsF, fSt0⟩; rw [hev] at h; dsimp only at h
    cases hp : checkPrimSortsInFTemp st stFtemp (KGadgets.detect st.table st.kE) first.levelParams
        (types.map (·.name)) st.kE.size types.length first.numParams
        (kIndices.map Array.size) (auxKSpecs.map (·.nindices))
        pCtxF pVsF pCtxE pVsE ctors disc.primReplaced 0 types #[] #[] fSt0 inferSt0 with
    | error _ => rw [hp] at h; cases h
    | «ok» rP =>
      rcases rP with ⟨kCtors', metaOrders', fSt1, _⟩; rw [hp] at h; dsimp only at h
      cases ha : checkAuxSortsInFTemp st stFtemp (KGadgets.detect st.table st.kE) first.levelParams
          (types.map (·.name)) st.kE.size types.length first.numParams
          (kIndices.map Array.size) (auxKSpecs.map (·.nindices))
          pCtxF pVsF auxKSpecs disc.auxReplaced 0 disc.auxQueue.toList #[] fSt1 with
      | error _ => rw [ha] at h; cases h
      | «ok» rA =>
        rcases rA with ⟨auxSorts', _⟩; rw [ha] at h
        injection h with hres
        rcases Prod.mk.inj hres with ⟨rfl, hres2⟩
        rcases Prod.mk.inj hres2 with ⟨rfl, rfl⟩
        have hEvP : StoreInv E_Ftemp first.levelParams.length fSt0 ∧
            ∃ ΔP_val : Ctx ζFt first.levelParams.length 0 first.numParams,
              E_Ftemp[ΔP_val] ⊢ ok ∧
              VCtxRep E_Ftemp ΔP_val pCtxF ∧
              CtxConv E_Ftemp ΔP ΔP_val ∧
              EnvRep E_Ftemp ΔP_val (VEnv.mk (FLevel.params first.levelParams.length) pVsF) RawLevel.param Subst.id := by
          have hcast : ∀ {n' : Nat} (hn' : n' = 0 + kParams.toList.length)
              (Δs : Ctx ζFt first.levelParams.length 0 n'),
              KTele.Denotes E_Ftemp first.levelParams.length 0 n' kParams Δs →
              E_Ftemp[Δs] ⊢ ok →
              StoreInv E_Ftemp first.levelParams.length fSt0 ∧
              ∃ Δv : Ctx ζFt first.levelParams.length 0 n',
                E_Ftemp[Δv] ⊢ ok ∧
                VCtxRep E_Ftemp Δv pCtxF ∧
                CtxConv E_Ftemp Δs Δv ∧
                EnvRep E_Ftemp Δv (VEnv.mk (FLevel.params first.levelParams.length) pVsF) RawLevel.param Subst.id := by
            rintro _ rfl Δs htd hwf
            obtain ⟨hs1, Γv, h1, h2, h3, h4⟩ := evalParamTeleInEnv_sound hE hkE hka
              (StoreInv.empty E_Ftemp _) .nil .nil .empty .nil envRep_params_nil
              (by simpa using htd) (by simpa using hwf) hev
            exact ⟨hs1, Γv, h1, h2, by simpa using h3, h4⟩
          exact hcast (by simp; omega) ΔP hΔPden hΔPwf
        obtain ⟨hfSt0, ΔP_val, hΔPv, hctxF, hcvF, hρPF⟩ := hEvP
        obtain ⟨hfSt1, _, hmoSz, _, _, hPrimRows⟩ := checkPrimSortsInFTemp_sound hE hkE hka
          hΔPwf hΔPv hctxF hcvF hρPF hPrimB (s := 0) hfSt0 rfl rfl (by simpa using hniAll) hp
        obtain ⟨_, hauxSz, _, hAuxRows⟩ := checkAuxSortsInFTemp_sound hE hkE hka
          hΔPwf hΔPv hctxF hcvF hρPF hAuxB (a := 0) hfSt1 rfl ha
        exact ⟨by simpa using hmoSz, by simpa using hauxSz,
          fun s ty hs c cn hcn => by simpa using hPrimRows s ty hs c cn hcn,
          fun a ha' => by simpa using hAuxRows a ha'⟩

theorem checkIndShapePost_sound {st' : RawState} {pos : Nat} {kI : KInductive}
    {first : Export.InductiveType} {kParams : Array KExpr}
    {types : List Export.InductiveType} {ctors : List Export.Constructor}
    {recs : List Export.Recursor} {boundRecs : List (Name × Sum Nat Nat)}
    (h : checkIndShapePost st' pos kI first kParams types ctors recs boundRecs = .ok ()) :
    kI.nlevels = first.levelParams.length ∧
    kI.params = kParams ∧
    kI.indices.size = types.length ∧
    kI.ctors.size = types.length ∧
    ctors.length = (types.map (·.ctors.length)).sum ∧
    boundRecs.map Prod.fst = recs.map (·.name) ∧
    recs.length ≤ kI.motiveCount ∧
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      kI.params.size = ty.numParams ∧
      (kI.indices[s]?).map Array.size = some ty.numIndices ∧
      (kI.ctors[s]?).map Array.size = some ty.ctors.length ∧
      kI.auxSorts.size = ty.numNested ∧
      st'.table.get? ty.name = some (.ind pos s) ∧
      (∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
        ∃ mo cs kc,
          st'.table.get? cn = some (.ctor pos s c mo) ∧
          kI.ctors[s]? = some cs ∧ cs[c]? = some kc ∧
          (orderMapsArr? mo (kc.ordinary.size + kc.recursive.size)).isSome = true ∧
          (∃ ctor, ctors.find? (·.name == cn) = some ctor ∧
            ctor.numFields = kc.ordinary.size + kc.recursive.size))) ∧
    (∀ p ∈ boundRecs,
      (∃ mo, st'.table.get? p.1 = some (.recr pos p.2 mo)) ∧
      match p.2 with
      | .inl s => s < kI.indices.size
      | .inr a => a < kI.auxSorts.size) := by
  unfold checkIndShapePost at h
  simp only [Bind.bind, Except.bind, throw_eq_error] at h
  split at h; swap; · cases h
  rename_i hfp
  simp only [Bool.and_eq_true, beq_iff_eq] at hfp
  split at h; swap; · cases h
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  split at h; swap; · cases h
  rename_i hct
  split at h; swap; · cases h
  rename_i hrc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrc
  cases hrows : checkIndShapeRowsPost st' pos kI ctors 0 types with
  | error _ => rw [hrows] at h; cases h
  | «ok» _ =>
    rw [hrows] at h; dsimp only at h
    exact ⟨hfp.1, hfp.2, hsz.1, hsz.2, beq_iff_eq.mp hct, hrc.1, hrc.2,
      fun s ty hs => by simpa using checkIndShapeRowsPost_sound hrows s ty hs,
      checkBoundRecsValid_sound h⟩

theorem checkIndTypesPost_sound {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} {st st' : RawState}
    {pos s₀ : Nat} {kI : KInductive} {types : List Export.InductiveType}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (h : checkIndTypesPost st st' pos kI s₀ types = .ok ()) :
    ∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
      ty.isUnsafe = false ∧ ty.levelParams.length = kI.nlevels ∧
      ∃ (kIdxs : Array KExpr) (kty : KExpr) (ty₀ exp₀ : Expr ζ₀ kI.nlevels 0) (u₀ : Level kI.nlevels)
        (e' ty' : Expr ζ kI.nlevels 0) (u : Level kI.nlevels),
        kI.indices[s₀ + i]? = some kIdxs ∧
        translateExportExpr st ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
        KExpr.Denotes E₀ kI.nlevels 0 kty ty₀ ∧
        KExpr.Denotes E₀ kI.nlevels 0 (kPiTele kI.params (kPiTele kIdxs (.sort kI.level))) exp₀ ∧
        E₀[.nil] ⊢ ty₀ : .sort u₀ ∧
        E₀[.nil] ⊢ ty₀ ≡ exp₀ typ ∧
        KExpr.Denotes E kI.nlevels 0 (.head (.ind pos (s₀ + i) (FLevel.params kI.nlevels))) e' ∧
        KExpr.Denotes E kI.nlevels 0 kty ty' ∧
        E[.nil] ⊢ ty' : .sort u ∧
        E[.nil] ⊢ e' : ty' := by
  induction types generalizing s₀ with
  | nil => intro i ty hi; simp at hi
  | cons ty rest ih =>
    unfold checkIndTypesPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hu : ty.isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hnl : (ty.levelParams.length == kI.nlevels) with
      | false => simp [hnl] at h
      | true =>
        simp only [hnl, ↓reduceIte] at h
        cases hidx : kI.indices[s₀]? with
        | none => rw [hidx] at h; simp at h
        | some kIdxs =>
          rw [hidx] at h; dsimp only at h
          cases htr : translateExportExpr st ty.levelParams List.nil false none 0 ty.type with
          | error _ => rw [htr] at h; cases h
          | «ok» kty =>
            rw [htr] at h; dsimp only at h
            cases hteq : checkKTypeEq st.fuel st.kE st.ka kI.nlevels kty
                (kPiTele kI.params (kPiTele kIdxs (.sort kI.level))) with
            | false => simp [hteq] at h
            | true =>
              simp only [hteq, ↓reduceIte] at h
              cases hck : checkKTermType st'.fuel st'.kE st'.ka kI.nlevels
                  (.head (.ind pos s₀ (FLevel.params kI.nlevels))) kty with
              | false => simp [hck] at h
              | true =>
                simp only [hck, ↓reduceIte] at h
                intro i ty₀ hi
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                  subst hi
                  obtain ⟨t₀, exp₀, hdt₀, hdexp₀, htyEq₀⟩ := checkKTypeEq_sound hE₀ hkE₀ hka₀ hteq
                  obtain ⟨u₀, hts₀⟩ := htyEq₀.left
                  obtain ⟨e', ty', u, hde, hdt, hts, het⟩ :=
                    checkKTermType_sound hE hkE hka hck
                  exact ⟨hu, beq_iff_eq.mp hnl, kIdxs, kty, t₀, exp₀, u₀, e', ty', u,
                    by simpa using hidx, htr, hdt₀, hdexp₀, hts₀, htyEq₀,
                    by simpa using hde, hdt, hts, het⟩
                | succ i =>
                  simp only [List.getElem?_cons_succ] at hi
                  simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih h i ty₀ hi

theorem checkIndCtorsPost_sound {ζ : Sigs} {E : Env ζ} {stTypes st' : RawState}
    {pos nlevels : Nat} {ctors : List Export.Constructor}
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (h : checkIndCtorsPost stTypes st' pos nlevels ctors = .ok ()) :
    ∀ ctor ∈ ctors,
      ctor.levelParams.length = nlevels ∧
      (∃ s c mo, st'.table.get? ctor.name = some (.ctor pos s c mo)) ∧
      ∃ (kcty kcTerm : KExpr) (e' ty' : Expr ζ nlevels 0) (u : Level nlevels),
        translateExportExpr stTypes ctor.levelParams List.nil false none 0 ctor.type = .ok kcty ∧
        translateExportExpr st' ctor.levelParams List.nil false none 0
          (.const ctor.name (ctor.levelParams.map .param)) = .ok kcTerm ∧
        KExpr.Denotes E nlevels 0 kcTerm e' ∧
        KExpr.Denotes E nlevels 0 kcty ty' ∧
        E[.nil] ⊢ ty' : .sort u ∧
        E[.nil] ⊢ e' : ty' := by
  induction ctors with
  | nil => intro _ hmem; cases hmem
  | cons ctor rest ih =>
    unfold checkIndCtorsPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hnl : (ctor.levelParams.length == nlevels) with
    | false => simp [hnl] at h
    | true =>
      simp only [hnl, ↓reduceIte] at h
      cases hget : st'.table.get? ctor.name with
      | none => rw [hget] at h; simp at h
      | some b =>
        cases b with
        | ctor pos' s c mo =>
          rw [hget] at h; dsimp only at h
          cases hpeq : (pos' == pos) with
          | false => simp [hpeq] at h
          | true =>
            simp only [hpeq, ↓reduceIte] at h
            have hpeq' : pos' = pos := beq_iff_eq.mp hpeq
            subst pos'
            cases htr1 : translateExportExpr stTypes ctor.levelParams List.nil false none 0 ctor.type with
            | error _ => rw [htr1] at h; cases h
            | «ok» kcty =>
              rw [htr1] at h; dsimp only at h
              cases htr2 : translateExportExpr st' ctor.levelParams List.nil false none 0
                  (.const ctor.name (ctor.levelParams.map .param)) with
              | error _ => rw [htr2] at h; cases h
              | «ok» kcTerm =>
                rw [htr2] at h; dsimp only at h
                cases hck : checkKTermType st'.fuel st'.kE st'.ka nlevels kcTerm kcty with
                | false => simp [hck] at h
                | true =>
                  simp only [hck, ↓reduceIte] at h
                  intro c0 hmem
                  cases hmem with
                  | head =>
                    obtain ⟨e', ty', u, hde, hdt, hts, het⟩ :=
                      checkKTermType_sound hE hkE hka hck
                    exact ⟨beq_iff_eq.mp hnl, ⟨s, c, mo, hget⟩,
                      kcty, kcTerm, e', ty', u, htr1, htr2, hde, hdt, hts, het⟩
                  | tail _ hmem' => exact ih h c0 hmem'
        | _ => rw [hget] at h; simp at h

/-! ### Steps 10, 12, 13 Soundness Lemmas -/

private theorem levelEqPositional_refl (lps : List Name) :
    ∀ l : Export.Level, levelEqPositional lps lps l l = true
  | .zero => rfl
  | .param p => by
    unfold levelEqPositional
    cases lps.idxOf? p <;> simp
  | .succ a => levelEqPositional_refl lps a
  | .max a b => by
    simp only [levelEqPositional, Bool.and_eq_true]
    exact ⟨levelEqPositional_refl lps a, levelEqPositional_refl lps b⟩
  | .imax a b => by
    simp only [levelEqPositional, Bool.and_eq_true]
    exact ⟨levelEqPositional_refl lps a, levelEqPositional_refl lps b⟩

private theorem eqProjExpr_refl (lps : List Name) :
    ∀ e : Export.Expr, eqProjExpr lps lps e e = true
  | .bvar _ | .natLit _ | .stringLit _ => by simp [eqProjExpr]
  | .sort l => levelEqPositional_refl lps l
  | .const nm us => by
    simp only [eqProjExpr, beq_self_eq_true, Bool.true_and]
    rw [List.all_eq_true]
    intro p hp
    have ⟨i, hi, heq⟩ := List.getElem_of_mem hp
    rw [List.length_zip, Nat.min_self] at hi
    rw [List.getElem_zip] at heq
    rw [← heq]
    exact levelEqPositional_refl lps us[i]
  | .app f a => by
    simp only [eqProjExpr, Bool.and_eq_true]
    exact ⟨eqProjExpr_refl lps f, eqProjExpr_refl lps a⟩
  | .lam t b | .forallE t b => by
    simp only [eqProjExpr, Bool.and_eq_true]
    exact ⟨eqProjExpr_refl lps t, eqProjExpr_refl lps b⟩
  | .letE t v b => by
    simp only [eqProjExpr, Bool.and_eq_true]
    exact ⟨⟨eqProjExpr_refl lps t, eqProjExpr_refl lps v⟩, eqProjExpr_refl lps b⟩
  | .proj nm idx s => by
    simp only [eqProjExpr, beq_self_eq_true, Bool.true_and]
    exact eqProjExpr_refl lps s

theorem checkReservedRecNames_sound {names : List Name}
    (h : checkReservedRecNames names = .ok ()) :
    ∀ rn ∈ names, reservedBuiltinManifest.lookup rn = none := by
  unfold checkReservedRecNames at h
  simp only [Pure.pure, Except.pure, throw_eq_error] at h
  split at h
  · cases h
  · rename_i hnot
    intro rn hrn
    by_contra hne
    apply hnot
    rw [List.any_eq_true]
    exact ⟨rn, hrn, Option.isSome_iff_ne_none.mpr hne⟩

theorem checkReservedDecl_sound {numNested : Nat} {d : Export.Decl} (h : checkReservedDecl d = .ok ())
    (hRecs : match d with
      | .«inductive» types _ _ => checkReservedRecNames (genRecNames types numNested) = .ok ()
      | _ => True) :
    AdmitStep13ReservedBuiltins numNested d := by
  cases d with
  | «axiom» c isUnsafe =>
    unfold checkReservedDecl at h; dsimp only at h
    unfold AdmitStep13ReservedBuiltins; dsimp only
    cases hlu : reservedBuiltinManifest.lookup c.name with
    | none => trivial
    | some role =>
      rw [hlu] at h
      cases role with
      | ax nl mkTy =>
        simp only [Pure.pure, Except.pure, throw_eq_error] at h
        split at h; swap; · cases h
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      | _ => cases h
  | «def» c _ _ _ | «theorem» c _ | «opaque» c _ _ =>
    unfold checkReservedDecl at h; dsimp only at h
    unfold AdmitStep13ReservedBuiltins; dsimp only
    simp only [Pure.pure, Except.pure, throw_eq_error] at h
    split at h
    · cases h
    · rename_i hns
      cases hlu : reservedBuiltinManifest.lookup c.name with
      | none => rfl
      | some _ => simp [hlu] at hns
  | quot c kind =>
    unfold checkReservedDecl at h; dsimp only at h
    unfold AdmitStep13ReservedBuiltins; dsimp only
    cases hlu : reservedBuiltinManifest.lookup c.name with
    | none => rw [hlu] at h; cases h
    | some role =>
      rw [hlu] at h
      cases role with
      | quot k nl =>
        simp only [Pure.pure, Except.pure, throw_eq_error] at h
        split at h; swap; · cases h
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hk, hnl⟩
        subst hk
        exact ⟨nl, rfl, hnl⟩
      | _ => cases h
  | «inductive» types ctors recs =>
    unfold checkReservedDecl at h; dsimp only at h
    unfold AdmitStep13ReservedBuiltins; dsimp only
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    split at h; swap; · cases h
    rename_i hrAll
    split at h; swap; · cases h
    rename_i htAll
    split at h; swap; · cases h
    rename_i hcAll
    rw [List.all_eq_true] at hrAll htAll hcAll
    refine ⟨?_, checkReservedRecNames_sound hRecs, ?_, ?_⟩
    · intro r hr
      have h1 := hrAll r hr
      cases hlu : reservedBuiltinManifest.lookup r.name with
      | none => rfl
      | some _ => simp [hlu] at h1
    · intro ty hty
      have h1 := htAll ty hty
      cases hlu : reservedBuiltinManifest.lookup ty.name with
      | none => trivial
      | some role =>
        rw [hlu] at h1
        cases role with
        | ind nl np ni expCtors mkTy =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        | _ => cases h1
    · intro ctor hctor
      have h1 := hcAll ctor hctor
      cases hlu : reservedBuiltinManifest.lookup ctor.name with
      | none => trivial
      | some role =>
        rw [hlu] at h1
        cases role with
        | ctor expInd nl np nf mkTy =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
          exact ⟨h1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2,
            h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        | _ => cases h1

theorem checkEqSourceForQuot_sound {st : RawState} {eqPos : Nat}
    (h : checkEqSourceForQuot st eqPos = .ok ()) :
    ∃ (kIEq : KInductive) (eqSrc : StoredIndSource) (eqTy reflTy : Export.Expr)
      (mkEqTy mkReflTy : List Name → Export.Expr),
      st.kE[eqPos]? = some (.inductive kIEq) ∧
      st.indSources.get? eqPos = some eqSrc ∧
      eqSrc.all = (`Eq :: List.nil) ∧
      eqSrc.levelParams.length = 1 ∧
      eqSrc.numParams = 2 ∧
      eqSrc.numNested = 0 ∧
      kIEq.indices.size = 1 ∧
      kIEq.indices[0]?.map Array.size = some 1 ∧
      eqSrc.formerTypes[0]? = some eqTy ∧
      eqSrc.ctors[0]?.bind (·[0]?) = some (`Eq.refl, reflTy) ∧
      eqSrc.ctors[0]?.map Array.size = some 1 ∧
      reservedBuiltinManifest.lookup `Eq = some (.ind 1 2 1 (`Eq.refl :: List.nil) mkEqTy) ∧
      reservedBuiltinManifest.lookup `Eq.refl = some (.ctor `Eq 1 2 0 mkReflTy) ∧
      eqProjExpr eqSrc.levelParams eqSrc.levelParams eqTy (mkEqTy eqSrc.levelParams) = true ∧
      eqProjExpr eqSrc.levelParams eqSrc.levelParams reflTy (mkReflTy eqSrc.levelParams) = true := by
  unfold checkEqSourceForQuot at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hsrc : st.indSources.get? eqPos with
  | none => rw [hsrc] at h; cases h
  | some eqSrc =>
    rw [hsrc] at h; dsimp only at h
    cases hk : st.kE[eqPos]? with
    | none => rw [hk] at h; cases h
    | some ke =>
      cases ke with
      | «inductive» kIEq =>
        rw [hk] at h; dsimp only at h
        split at h; swap; · cases h
        rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1
        rcases hc1 with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩
        cases hft : eqSrc.formerTypes[0]? with
        | none => rw [hft] at h; cases h
        | some eqTy =>
          rw [hft] at h; dsimp only at h
          cases hct : eqSrc.ctors[0]? with
          | none => rw [hct] at h; cases h
          | some eqCtors =>
            rw [hct] at h; dsimp only at h
            cases hct0 : eqCtors[0]? with
            | none => rw [hct0] at h; cases h
            | some p =>
              rcases p with ⟨reflNm, reflTy⟩
              rw [hct0] at h; dsimp only at h
              split at h; swap; · cases h
              rename_i hc2
              simp only [Bool.and_eq_true, beq_iff_eq] at hc2
              split at h; swap; · cases h
              rename_i mkEqTy hluEq
              split at h; swap; · cases h
              rename_i mkReflTy hluRefl
              split at h; swap; · cases h
              rename_i hc3
              simp only [Bool.and_eq_true] at hc3
              refine ⟨kIEq, eqSrc, eqTy, reflTy, mkEqTy, mkReflTy, rfl, rfl,
                h1, h2, h3, h4, h5, h6, hft, ?_, ?_, hluEq, hluRefl, hc3.1, hc3.2⟩
              · rw [hct, Option.bind_some, hct0, hc2.2]
              · rw [hct, Option.map_some, hc2.1]
      | _ => rw [hk] at h; cases h

theorem checkGenPkgClean_sound {expectedNl expectedRecs : Nat} {genPkg : GenRecPackage}
    (h : checkGenPkgClean expectedNl expectedRecs genPkg = .ok ()) :
    genPkg.elimLvls.length = expectedNl ∧
    genPkg.recs.size = expectedRecs ∧
    ∀ gr ∈ genPkg.recs.toList,
      exportMentionsRoot "_nested" gr.type = false ∧
      ∀ rule ∈ gr.rules.toList,
        exportMentionsRoot "_nested" rule.rhs = false ∧
        exportMentionsRoot "_nested" rule.symRedex = false := by
  unfold checkGenPkgClean at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  split at h; swap; · cases h
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  split at h; swap; · cases h
  rename_i hall
  rw [List.all_eq_true] at hall
  refine ⟨hsz.1, hsz.2, fun gr hgr => ?_⟩
  have h1 := hall gr hgr
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h1
  exact ⟨h1.1, fun rule hrule => h1.2 rule hrule⟩

theorem pushGenRecsInR0_sound {ζC ζCur : Sigs} {E_C : Env ζC} {E_Cur : Env ζCur}
    {stC : RawState} {elimLvls : List Name} {recs : List GenRecSpec}
    {kECur kER0 : KEnv} {tabCur tabR0 : Std.HashMap Name KBinding}
    (hwfC : EnvWF E_C) (hdenC : KEnv.Denotes stC.kE E_C) (hkaC : stC.ka.Valid E_C)
    (hwfCur : EnvWF E_Cur) (hdenCur : KEnv.Denotes kECur E_Cur) (hkaCur : stC.ka.Valid E_Cur)
    (h : pushGenRecsInR0 stC elimLvls recs kECur tabCur = .ok (kER0, tabR0)) :
    ∃ (ζR0 : Sigs) (E_R0 : Env ζR0),
      EnvWF E_R0 ∧ KEnv.Denotes kER0 E_R0 ∧ stC.ka.Valid E_R0 ∧
      kER0.size = kECur.size + recs.length ∧
      ∀ gr ∈ recs,
        ∃ (kGenTy : KExpr) (genTyC : Expr ζC elimLvls.length 0) (u : Level elimLvls.length),
          translateExportExpr stC elimLvls List.nil false none 0 gr.type = .ok kGenTy ∧
          KExpr.Denotes E_C elimLvls.length 0 kGenTy genTyC ∧
          E_C[.nil] ⊢ genTyC : .sort u := by
  induction recs generalizing ζCur E_Cur kECur tabCur with
  | nil =>
    unfold pushGenRecsInR0 at h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ζCur, E_Cur, hwfCur, hdenCur, hkaCur, by simp, fun _ hm => by cases hm⟩
  | cons gr rest ih =>
    unfold pushGenRecsInR0 at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases htr : translateExportExpr stC elimLvls List.nil false none 0 gr.type with
    | error _ => rw [htr] at h; cases h
    | «ok» kGenTy =>
      rw [htr] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcl
      cases hck : checkDecl stC.fuel kECur (KDecl.axiom elimLvls.length kGenTy) stC.ka with
      | none => rw [hck] at h; cases h
      | some kENext =>
        rw [hck] at h; dsimp only at h
        obtain ⟨genTyC, uC, hdC, htsC⟩ := checkKClosedType_sound hwfC hdenC hkaC hcl
        obtain ⟨tNext, _, _, _, _, hwfNext, hdenNext, hpushNext⟩ :=
          checkDecl_axiom_sound hwfCur hdenCur hkaCur hck
        obtain ⟨ζR0, E_R0, hwfR0, hdenR0, hkaR0, hszR0, hrest⟩ :=
          ih hwfNext hdenNext (hkaCur.map (.step .refl)) h
        refine ⟨ζR0, E_R0, hwfR0, hdenR0, hkaR0, ?_, fun g hg => ?_⟩
        · rw [hszR0, hpushNext, Array.size_push, List.length_cons]
          exact Nat.add_right_comm kECur.size 1 rest.length
        · cases hg with
          | head => exact ⟨kGenTy, genTyC, uC, htr, hdC, htsC⟩
          | tail _ hg' => exact hrest g hg'

theorem checkGenRulesInR0_sound {ζR0 : Sigs} {E_R0 : Env ζR0}
    {stR0 : RawState} {elimLvls : List Name} {rules : List GenRecRule} {s0 s1 : Store}
    (hwf : EnvWF E_R0) (hden : KEnv.Denotes stR0.kE E_R0) (hka : stR0.ka.Valid E_R0)
    (hs0 : StoreInv E_R0 elimLvls.length s0)
    (h : checkGenRulesInR0 stR0 elimLvls rules s0 = .ok s1) :
    ∀ rule ∈ rules,
      ∃ (kRedex kRhs : KExpr) (redex' rhs' redexTy' rhsTy' : Expr ζR0 elimLvls.length 0),
        translateExportExpr stR0 elimLvls List.nil false none 0 rule.symRedex = .ok kRedex ∧
        translateExportExpr stR0 elimLvls List.nil false none 0 rule.rhs = .ok kRhs ∧
        KExpr.Denotes E_R0 elimLvls.length 0 kRedex redex' ∧
        KExpr.Denotes E_R0 elimLvls.length 0 kRhs rhs' ∧
        E_R0[.nil] ⊢ redex' : redexTy' ∧
        E_R0[.nil] ⊢ rhs' : rhsTy' ∧
        E_R0[.nil] ⊢ rhsTy' ≡ redexTy' typ := by
  induction rules generalizing s0 with
  | nil => intro _ hm; cases hm
  | cons rule rest ih =>
    unfold checkGenRulesInR0 at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases htr1 : translateExportExpr stR0 elimLvls List.nil false none 0 rule.symRedex with
    | error _ => rw [htr1] at h; cases h
    | «ok» kRedex =>
      rw [htr1] at h; dsimp only at h
      cases htr2 : translateExportExpr stR0 elimLvls List.nil false none 0 rule.rhs with
      | error _ => rw [htr2] at h; cases h
      | «ok» kRhs =>
        rw [htr2] at h; dsimp only at h
        cases hi1 : inferM stR0.kE stR0.ka elimLvls.length stR0.fuel VCtx.empty kRedex
            (VEnv.mk (FLevel.params elimLvls.length) List.nil) s0 with
        | none => rw [hi1] at h; cases h
        | some p1 =>
          rcases p1 with ⟨vRedexTy, s1'⟩
          rw [hi1] at h; dsimp only at h
          cases hi2 : inferM stR0.kE stR0.ka elimLvls.length stR0.fuel VCtx.empty kRhs
              (VEnv.mk (FLevel.params elimLvls.length) List.nil) s1' with
          | none => rw [hi2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨vRhsTy, s2'⟩
            rw [hi2] at h; dsimp only at h
            cases hcv : convM stR0.kE stR0.ka elimLvls.length stR0.fuel VCtx.empty vRhsTy vRedexTy s2' with
            | mk eqOk s3' =>
              rw [hcv] at h; dsimp only at h
              cases eqOk with
              | false => cases hhf : s3'.hitFuel <;> simp [hhf] at h
              | true =>
                simp only [↓reduceIte] at h
                have hvctx : VCtxRep E_R0 (.nil : Ctx ζR0 elimLvls.length 0 0) VCtx.empty :=
                  ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
                have henv : EnvRep E_R0 (.nil : Ctx ζR0 elimLvls.length 0 0)
                    (VEnv.mk (FLevel.params elimLvls.length) List.nil) (fun i => RawLevel.param i) Subst.id :=
                  ⟨by simp [VEnv.levels_mk], fun j => by simp only [VEnv.levels_mk]; exact FLevel.denotes_params j,
                    by simp [VEnv.values_mk], fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
                obtain ⟨hs1, redex', redexTy', hd1, hvRedexTy, hty1⟩ :=
                  inferM_sound hwf hden hka hs0 .nil hvctx henv (envTyped_id .nil) hi1
                    rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                rw [expr_instL_param_subst_id] at hty1
                obtain ⟨hs2, rhs', rhsTy', hd2, hvRhsTy, hty2⟩ :=
                  inferM_sound hwf hden hka hs1 .nil hvctx henv (envTyped_id .nil) hi2
                    rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩
                rw [expr_instL_param_subst_id] at hty2
                have ⟨_, hredexSort⟩ := hty1.regular
                have ⟨_, hrhsSort⟩ := hty2.regular
                obtain ⟨hs3, hconvPost⟩ := convM_sound hwf hden hka hs2 hcv
                have htyEq : E_R0[.nil] ⊢ rhsTy' ≡ redexTy' typ :=
                  TypeEq.ofDefEq (hconvPost rfl .nil hvctx hvRhsTy hvRedexTy hrhsSort hredexSort)
                have hrest := ih hs3 h
                intro r0 hr0
                cases hr0 with
                | head => exact ⟨kRedex, kRhs, redex', rhs', redexTy', rhsTy',
                    htr1, htr2, hd1, hd2, hty1, hty2, htyEq⟩
                | tail _ hr0' => exact hrest r0 hr0'

theorem checkGenRecsInCR0_sound {ζC : Sigs} {E_C : Env ζC}
    {stC stR0 : RawState} {expectedNl expectedRecs : Nat} {genPkg : GenRecPackage}
    (hwfC : EnvWF E_C) (hdenC : KEnv.Denotes stC.kE E_C) (hkaC : stC.ka.Valid E_C)
    (h : checkGenRecsInCR0 stC expectedNl expectedRecs genPkg = .ok stR0) :
    ∃ (ζR0 : Sigs) (E_R0 : Env ζR0),
      EnvWF E_R0 ∧ KEnv.Denotes stR0.kE E_R0 ∧ stC.ka.Valid E_R0 ∧
      stR0.kE.size = stC.kE.size + genPkg.recs.size ∧
      genPkg.elimLvls.length = expectedNl ∧
      genPkg.recs.size = expectedRecs ∧
      ∀ gr ∈ genPkg.recs.toList,
        exportMentionsRoot "_nested" gr.type = false ∧
        (∃ (kGenTy : KExpr) (genTyC : Expr ζC genPkg.elimLvls.length 0)
           (u : Level genPkg.elimLvls.length),
          translateExportExpr stC genPkg.elimLvls List.nil false none 0 gr.type = .ok kGenTy ∧
          KExpr.Denotes E_C genPkg.elimLvls.length 0 kGenTy genTyC ∧
          E_C[.nil] ⊢ genTyC : .sort u) ∧
        ∀ rule ∈ gr.rules.toList,
          exportMentionsRoot "_nested" rule.rhs = false ∧
          exportMentionsRoot "_nested" rule.symRedex = false ∧
          ∃ (kRedex kRhs : KExpr) (redex' rhs' redexTy' rhsTy' : Expr ζR0 genPkg.elimLvls.length 0),
            translateExportExpr stR0 genPkg.elimLvls List.nil false none 0 rule.symRedex = .ok kRedex ∧
            translateExportExpr stR0 genPkg.elimLvls List.nil false none 0 rule.rhs = .ok kRhs ∧
            KExpr.Denotes E_R0 genPkg.elimLvls.length 0 kRedex redex' ∧
            KExpr.Denotes E_R0 genPkg.elimLvls.length 0 kRhs rhs' ∧
            E_R0[.nil] ⊢ redex' : redexTy' ∧
            E_R0[.nil] ⊢ rhs' : rhsTy' ∧
            E_R0[.nil] ⊢ rhsTy' ≡ redexTy' typ := by
  unfold checkGenRecsInCR0 at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hcln : checkGenPkgClean expectedNl expectedRecs genPkg with
  | error _ => rw [hcln] at h; cases h
  | «ok» _ =>
    rw [hcln] at h; dsimp only at h
    cases hpush : pushGenRecsInR0 stC genPkg.elimLvls genPkg.recs.toList stC.kE stC.table with
    | error _ => rw [hpush] at h; cases h
    | «ok» pair =>
      rcases pair with ⟨kER0, tabR0⟩
      rw [hpush] at h; dsimp only at h
      cases hrules : checkGenRulesInR0 { stC with kE := kER0, table := tabR0 } genPkg.elimLvls
          (genPkg.recs.toList.flatMap fun gr => gr.rules.toList) Store.empty with
      | error _ => rw [hrules] at h; cases h
      | «ok» _ =>
        rw [hrules] at h; dsimp only at h
        injection h with hst; subst hst
        obtain ⟨hnl, hrecSz, hclean⟩ := checkGenPkgClean_sound hcln
        obtain ⟨ζR0, E_R0, hwfR0, hdenR0, hkaR0, hszR0, hgenTys⟩ :=
          pushGenRecsInR0_sound hwfC hdenC hkaC hwfC hdenC hkaC hpush
        have hrulesS := checkGenRulesInR0_sound (stR0 := { stC with kE := kER0, table := tabR0 })
          hwfR0 hdenR0 hkaR0 (StoreInv.empty E_R0 _) hrules
        refine ⟨ζR0, E_R0, hwfR0, hdenR0, hkaR0, by simpa using hszR0, hnl, hrecSz, fun gr hgr => ?_⟩
        obtain ⟨hcleanTy, hcleanRules⟩ := hclean gr hgr
        refine ⟨hcleanTy, hgenTys gr hgr, fun rule hrule => ?_⟩
        have hmemFlat : rule ∈ genPkg.recs.toList.flatMap fun gr => gr.rules.toList :=
          List.mem_flatMap.mpr ⟨gr, hgr, hrule⟩
        exact ⟨(hcleanRules rule hrule).1, (hcleanRules rule hrule).2, hrulesS rule hmemFlat⟩

theorem checkSuppliedRecsMatchGen_sound {numPrim : Nat} {genPkg : GenRecPackage}
    {pairs : List (Export.Recursor × Sum Nat Nat)}
    (h : checkSuppliedRecsMatchGen numPrim genPkg pairs = .ok ()) :
    ∀ p ∈ pairs,
      let recDecl := p.1
      let sNat := p.2
      let j := match sNat with | .inl s => s | .inr a => numPrim + a
      ∃ genRec,
        genPkg.recs[j]? = some genRec ∧
        recDecl.name = genRec.name ∧
        recDecl.levelParams.length = genPkg.elimLvls.length ∧
        eqProjExpr recDecl.levelParams genPkg.elimLvls recDecl.type genRec.type = true ∧
        recDecl.rules.length = genRec.rules.size ∧
        ∀ (i : Nat) (rule : Export.RecursorRule), recDecl.rules[i]? = some rule →
          ∃ genRule, genRec.rules[i]? = some genRule ∧
            rule.ctor = genRule.ctor ∧
            rule.nfields = genRule.nfields ∧
            eqProjExpr recDecl.levelParams genPkg.elimLvls rule.rhs genRule.rhs = true := by
  induction pairs with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
    rcases p with ⟨recDecl, sNat⟩
    unfold checkSuppliedRecsMatchGen at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    split at h; swap; · cases h
    rename_i genRec hget
    split at h; swap; · cases h
    rename_i hnm
    split at h; swap; · cases h
    rename_i hnl
    split at h; swap; · cases h
    rename_i htyEq
    split at h; swap; · cases h
    rename_i hrLen
    split at h; swap; · cases h
    rename_i hrulesAll
    have hrest := ih h
    intro p0 hp0
    cases hp0 with
    | head =>
      have hrLen' : recDecl.rules.length = genRec.rules.size := beq_iff_eq.mp hrLen
      refine ⟨genRec, hget, beq_iff_eq.mp hnm, beq_iff_eq.mp hnl, htyEq, hrLen', fun i rule hri => ?_⟩
      have hiLt : i < recDecl.rules.length := by
        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hri
      have hiG : i < genRec.rules.size := hrLen' ▸ hiLt
      have hruleEq : recDecl.rules[i] = rule := by
        rw [List.getElem?_eq_getElem hiLt, Option.some.injEq] at hri; exact hri
      have hmemZ : (recDecl.rules[i], genRec.rules.toList[i]'(by simpa using hiG)) ∈
          recDecl.rules.zip genRec.rules.toList := by
        have hzi : i < (recDecl.rules.zip genRec.rules.toList).length := by
          rw [List.length_zip]; simp [hrLen']; exact hiG
        have := List.getElem_mem hzi
        rwa [List.getElem_zip] at this
      rw [List.all_eq_true] at hrulesAll
      have h1 := hrulesAll _ hmemZ
      simp only [Bool.and_eq_true, beq_iff_eq, hruleEq] at h1
      exact ⟨genRec.rules[i], Array.getElem?_eq_getElem hiG, h1.1.1, h1.1.2, h1.2⟩
    | tail _ hp0' => exact hrest p0 hp0'

theorem checkIndRecsPost_sound {ζ : Sigs} {E : Env ζ} {stTypesCtors st' : RawState}
    {pos : Nat} {kI : KInductive} {types : List Export.InductiveType} {recs : List Export.Recursor}
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (h : checkIndRecsPost stTypesCtors st' pos kI types recs = .ok ()) :
    let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
    ∀ recDecl ∈ recs,
      recDecl.isUnsafe = false ∧
      recDecl.levelParams.length = expectedNl ∧
      recDecl.all = types.map (·.name) ∧
      recDecl.numParams = kI.params.size ∧
      recDecl.numMotives = kI.motiveCount ∧
      recDecl.numMinors = kI.minorCount ∧
      recDecl.k = kI.isK ∧
      ∃ sNat metaOrders expectedNidx expectedCtors,
        st'.table.get? recDecl.name = some (.recr pos sNat metaOrders) ∧
        expectedRecSpec st' kI types sNat = .ok (expectedNidx, expectedCtors) ∧
        recDecl.numIndices = expectedNidx ∧
        recDecl.rules.length = expectedCtors.size ∧
        (∀ (i : Nat) (rule : Export.RecursorRule), recDecl.rules[i]? = some rule →
          expectedCtors[i]? = some (rule.ctor, rule.nfields)) ∧
        ∃ (krty krTerm : KExpr) (e' ty' : Expr ζ expectedNl 0) (u : Level expectedNl),
          translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type = .ok krty ∧
          translateExportExpr st' recDecl.levelParams List.nil false none 0
            (.const recDecl.name (recDecl.levelParams.map .param)) = .ok krTerm ∧
          KExpr.Denotes E expectedNl 0 krTerm e' ∧
          KExpr.Denotes E expectedNl 0 krty ty' ∧
          E[.nil] ⊢ ty' : .sort u ∧
          E[.nil] ⊢ e' : ty' := by
  dsimp only
  induction recs with
  | nil => intro _ hmem; cases hmem
  | cons recDecl rest ih =>
    unfold checkIndRecsPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hu : recDecl.isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hlp : checkLevelParamsUnique recDecl.levelParams with
      | error _ => rw [hlp] at h; cases h
      | «ok» _ =>
        rw [hlp] at h; dsimp only at h
        cases hnl : (recDecl.levelParams.length == if kI.largeElim then kI.nlevels + 1 else kI.nlevels) with
        | false => rw [hnl] at h; simp at h
        | true =>
          rw [hnl] at h; simp only [↓reduceIte] at h
          cases hall : (recDecl.all == types.map (·.name)) with
          | false => rw [hall] at h; simp at h
          | true =>
            rw [hall] at h; simp only [↓reduceIte] at h
            cases hget : st'.table.get? recDecl.name with
            | none => rw [hget] at h; simp at h
            | some b =>
              cases b with
              | recr pos' sNat metaOrders =>
                rw [hget] at h; dsimp only at h
                cases hpeq : (pos' == pos) with
                | false => simp [hpeq] at h
                | true =>
                  simp only [hpeq, ↓reduceIte] at h
                  have hpeq' : pos' = pos := beq_iff_eq.mp hpeq
                  subst pos'
                  cases hexpPair : expectedRecSpec st' kI types sNat with
                  | error _ => rw [hexpPair] at h; cases h
                  | «ok» expPair =>
                    rcases expPair with ⟨expectedNidx, expectedCtors⟩
                    rw [hexpPair] at h; dsimp only at h
                    split at h; swap; · cases h
                    rename_i hmeta
                    simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
                    obtain ⟨⟨⟨⟨hnp, hni⟩, hnm⟩, hnmin⟩, hk⟩ := hmeta
                    split at h; swap; · cases h
                    rename_i hrulesMeta
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrulesMeta
                    obtain ⟨hrLen, hrAll⟩ := hrulesMeta
                    cases htr1 : translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type with
                    | error _ => rw [htr1] at h; cases h
                    | «ok» krty =>
                      rw [htr1] at h; dsimp only at h
                      cases htr2 : translateExportExpr st' recDecl.levelParams List.nil false none 0
                          (.const recDecl.name (recDecl.levelParams.map .param)) with
                      | error _ => rw [htr2] at h; cases h
                      | «ok» krTerm =>
                        rw [htr2] at h; dsimp only at h
                        cases hck : checkKTermType st'.fuel st'.kE st'.ka
                            (if kI.largeElim then kI.nlevels + 1 else kI.nlevels) krTerm krty with
                        | false => simp [hck] at h
                        | true =>
                          simp only [hck, ↓reduceIte] at h
                          intro r0 hmem
                          cases hmem with
                          | head =>
                            obtain ⟨e', ty', u, hde, hdt, hts, het⟩ :=
                              checkKTermType_sound hE hkE hka hck
                            refine ⟨hu, beq_iff_eq.mp hnl, beq_iff_eq.mp hall, hnp, hnm, hnmin, hk,
                              sNat, metaOrders, expectedNidx, expectedCtors, hget, hexpPair, hni, hrLen,
                              fun i rule hri => ?_,
                              krty, krTerm, e', ty', u, htr1, htr2, hde, hdt, hts, het⟩
                            have hiLt : i < recDecl.rules.length := by
                              by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hri
                            have hiE : i < expectedCtors.size := hrLen ▸ hiLt
                            have hruleEq : recDecl.rules[i] = rule := by
                              rw [List.getElem?_eq_getElem hiLt, Option.some.injEq] at hri; exact hri
                            have hmemZ : (recDecl.rules[i], expectedCtors.toList[i]'(by simpa using hiE)) ∈
                                recDecl.rules.zip expectedCtors.toList := by
                              have hzi : i < (recDecl.rules.zip expectedCtors.toList).length := by
                                rw [List.length_zip]; simp [hrLen]; exact hiE
                              have := List.getElem_mem hzi
                              rwa [List.getElem_zip] at this
                            have h1 := hrAll _ hmemZ
                            simp only [hruleEq] at h1
                            rw [Array.getElem?_eq_getElem hiE]
                            exact congrArg some (Prod.ext h1.1.symm h1.2.symm)
                          | tail _ hmem' => exact ih h r0 hmem'
              | _ => rw [hget] at h; simp at h

/-! ### Part 5: Declaration Certification, Monotonicity, and End-to-End Stream Soundness -/

/-- Whether a raw `Export.Decl` is an axiom declaration. -/
def isRawAxiom : Export.Decl → Bool
  | .«axiom» _ _ => true
  | _ => false

/-- Certification tying an accepted raw `Export.Decl` to its predecessor `E₀`, extended `E'`,
fresh `st'.table` bindings, body typing witnesses (`def`, `theorem`, `opaque`), pinned
inductive block counts/constructor order, staged visibility, and recursor type checks. -/
def RawDeclCertified {ζ₀ ζ' : Sigs} (st st' : RawState) (d : Export.Decl)
    (E₀ : Env ζ₀) (E' : Env ζ') : Prop :=
  match d with
  | .«axiom» c isUnsafe =>
    AdmitStep1Decl st.table (.«axiom» c isUnsafe) ∧
    AdmitStep13ReservedBuiltins 0 (.«axiom» c isUnsafe) ∧
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
    st'.ctorNames = st.ctorNames ∧
    st'.indSources = st.indSources ∧
    st'.defBodies = st.defBodies ∧
    ∃ (kty : KExpr) (ty' : Expr ζ₀ c.levelParams.length 0) (u : Level c.levelParams.length),
      translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kty ty' ∧
      E₀[.nil] ⊢ ty' : .sort u ∧
      st'.kE = st.kE.push (.axiom c.levelParams.length kty)
  | .«def» c value safety hints =>
    AdmitStep1Decl st.table (.«def» c value safety hints) ∧
    AdmitStep13ReservedBuiltins 0 (.«def» c value safety hints) ∧
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
    st'.ctorNames = st.ctorNames ∧
    st'.indSources = st.indSources ∧
    st'.defBodies = st.defBodies.insert c.name (c.levelParams, value) ∧
    ∃ (kty kval : KExpr) (ht : Nat) (ty' val' : Expr ζ₀ c.levelParams.length 0)
      (u : Level c.levelParams.length),
      translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kty ty' ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kval val' ∧
      E₀[.nil] ⊢ ty' : .sort u ∧
      E₀[.nil] ⊢ val' : ty' ∧
      st'.kE = st.kE.push (.def c.levelParams.length kty kval ht)
  | .«theorem» c value =>
    AdmitStep1Decl st.table (.«theorem» c value) ∧
    AdmitStep13ReservedBuiltins 0 (.«theorem» c value) ∧
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
    st'.ctorNames = st.ctorNames ∧
    st'.indSources = st.indSources ∧
    st'.defBodies = st.defBodies ∧
    ∃ (kty kval : KExpr) (ty' val' : Expr ζ₀ c.levelParams.length 0),
      translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kty ty' ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kval val' ∧
      E₀[.nil] ⊢ ty' : .sort .zero ∧
      E₀[.nil] ⊢ val' : ty' ∧
      st'.kE = st.kE.push (.theorem c.levelParams.length kty)
  | .«opaque» c value isUnsafe =>
    AdmitStep1Decl st.table (.«opaque» c value isUnsafe) ∧
    AdmitStep13ReservedBuiltins 0 (.«opaque» c value isUnsafe) ∧
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
    st'.ctorNames = st.ctorNames ∧
    st'.indSources = st.indSources ∧
    st'.defBodies = st.defBodies ∧
    ∃ (kty kval : KExpr) (ty' val' : Expr ζ₀ c.levelParams.length 0)
      (u : Level c.levelParams.length),
      translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kty ty' ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kval val' ∧
      E₀[.nil] ⊢ ty' : .sort u ∧
      E₀[.nil] ⊢ val' : ty' ∧
      st'.kE = st.kE.push (.opaque c.levelParams.length kty)
  | .quot c kind =>
    AdmitStep1Decl st.table (.quot c kind) ∧
    AdmitStep12Quotient st st' c kind ∧
    AdmitStep13ReservedBuiltins 0 (.quot c kind) ∧
    st'.ctorNames = st.ctorNames ∧
    st'.indSources = st.indSources ∧
    st'.defBodies = st.defBodies ∧
    c.levelParams.length = (match kind with | .lift => 2 | _ => 1) ∧
    ∃ (pos : Nat),
      (match kind with
       | .type =>
         pos = st.kE.size ∧ ∃ eqPos, st.table.get? `Eq = some (.ind eqPos 0) ∧
           st'.kE = st.kE.push (.quot eqPos)
       | .ctor => st.table.get? `Quot = some (.quot pos .type) ∧ st'.kE = st.kE
       | .lift | .ind =>
         st.table.get? `Quot = some (.quot pos .type) ∧
         st.table.get? `Quot.mk = some (.quot pos .mk) ∧
         st'.kE = st.kE) ∧
      st'.table = st.table.insert c.name (.quot pos (exportQuotKindToK kind)) ∧
      ∃ (kty : KExpr) (e' ty' : Expr ζ' c.levelParams.length 0)
        (u : Level c.levelParams.length),
        translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
        (match kind with
         | .type =>
           ∃ (ty₀ : Expr ζ₀ 1 0) (u₀ : Level 1),
             KExpr.Denotes E₀ 1 0 kty ty₀ ∧ E₀[.nil] ⊢ ty₀ : .sort u₀
         | _ => True) ∧
        KExpr.Denotes E' c.levelParams.length 0
          (.head (.quot pos (exportQuotKindToK kind) (FLevel.params c.levelParams.length))) e' ∧
        KExpr.Denotes E' c.levelParams.length 0 kty ty' ∧
        E'[.nil] ⊢ ty' : .sort u ∧
        E'[.nil] ⊢ e' : ty'
  | .«inductive» types ctors recs =>
    ∃ (kI : KInductive) (metaOrders : Array (Array (Array Nat)))
      (boundRecs : List (Name × Sum Nat Nat)),
      let kE' := st.kE.push (.inductive kI)
      let stTypes : RawState := {
        st with kE := kE', table := insertIndTypeBindings st.table st.kE.size types
      }
      let stTypesCtors : RawState := {
        st with
        kE := kE'
        table := insertIndTypeCtorTable st.table st.kE.size types metaOrders
        ka := st'.ka
      }
      let omittedRecs := (genRecNames types kI.auxSorts.size).filter fun rn => !(recs.map (·.name)).contains rn
      let full := insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types metaOrders boundRecs omittedRecs
      let stMid : RawState := {
        st with
        kE := kE'
        table := full.1
        ctorOrders := full.2.1
        ctorNames := full.2.2
        indSources := match types with
          | first :: _ => st.indSources.insert st.kE.size (buildStoredIndSource first kI.auxSorts.size types ctors)
          | List.nil => st.indSources
        posNames := match types with
          | first :: _ => st.posNames.push first.name
          | List.nil => st.posNames
      }
      AdmitStep1Ind st.table st'.table kI types ctors recs kI.auxSorts.size ∧
      AdmitStep2Formers st E₀ kI types ctors ∧
      AdmitStep3Uniformity types ctors ∧
      AdmitStep4CtorShape st st' kI types ctors recs ∧
      AdmitStep5Positivity st st' kI types ctors ∧
      AdmitStep6NestedDiscovery st kI types ctors ∧
      AdmitStep7KeysAndPresentation st kI types ctors ∧
      AdmitStep8Universes st kI types ctors recs ∧
      AdmitStep9Metadata st st' kI types ctors recs ∧
      AdmitStep10RecursorGen st st' kI metaOrders types ctors recs ∧
      AdmitStep13ReservedBuiltins kI.auxSorts.size (.«inductive» types ctors recs) ∧
      st'.kE = kE' ∧
      st'.table = stMid.table ∧
      st'.ctorOrders = stMid.ctorOrders ∧
      st'.ctorNames = stMid.ctorNames ∧
      st'.indSources = stMid.indSources ∧
      st'.defBodies = st.defBodies ∧
      kI.indices.size = types.length ∧
      kI.ctors.size = types.length ∧
      boundRecs.map Prod.fst = recs.map (·.name) ∧
      recs.length ≤ kI.motiveCount ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        kI.params.size = ty.numParams ∧
        (kI.indices[s]?).map Array.size = some ty.numIndices ∧
        (kI.ctors[s]?).map Array.size = some ty.ctors.length ∧
        kI.auxSorts.size = ty.numNested ∧
        st'.table.get? ty.name = some (.ind st.kE.size s) ∧
        (∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
          ∃ mo, st'.table.get? cn = some (.ctor st.kE.size s c mo) ∧
            (ctors.find? (·.name == cn)).isSome = true)) ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        ∃ (kty : KExpr) (ty₀ : Expr ζ₀ kI.nlevels 0) (u₀ : Level kI.nlevels)
          (e' ty' : Expr ζ' kI.nlevels 0) (u : Level kI.nlevels),
          translateExportExpr st ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
          KExpr.Denotes E₀ kI.nlevels 0 kty ty₀ ∧
          E₀[.nil] ⊢ ty₀ : .sort u₀ ∧
          KExpr.Denotes E' kI.nlevels 0 (.head (.ind st.kE.size s (FLevel.params kI.nlevels))) e' ∧
          KExpr.Denotes E' kI.nlevels 0 kty ty' ∧
          E'[.nil] ⊢ ty' : .sort u ∧
          E'[.nil] ⊢ e' : ty') ∧
      (∀ ctor ∈ ctors,
        (∃ s c mo, st'.table.get? ctor.name = some (.ctor st.kE.size s c mo)) ∧
        ∃ (kcty kcTerm : KExpr) (e' ty' : Expr ζ' kI.nlevels 0) (u : Level kI.nlevels),
          translateExportExpr stTypes ctor.levelParams List.nil false none 0 ctor.type = .ok kcty ∧
          translateExportExpr stMid ctor.levelParams List.nil false none 0
            (.const ctor.name (ctor.levelParams.map .param)) = .ok kcTerm ∧
          KExpr.Denotes E' kI.nlevels 0 kcTerm e' ∧
          KExpr.Denotes E' kI.nlevels 0 kcty ty' ∧
          E'[.nil] ⊢ ty' : .sort u ∧
          E'[.nil] ⊢ e' : ty') ∧
      (let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
       ∀ recDecl ∈ recs,
        recDecl.levelParams.length = expectedNl ∧
        recDecl.all = types.map (·.name) ∧
        recDecl.numParams = kI.params.size ∧
        recDecl.numMotives = kI.motiveCount ∧
        recDecl.numMinors = kI.minorCount ∧
        recDecl.k = kI.isK ∧
        ∃ sNat mo expectedNidx expectedCtors,
          st'.table.get? recDecl.name = some (.recr st.kE.size sNat mo) ∧
          expectedRecSpec st' kI types sNat = .ok (expectedNidx, expectedCtors) ∧
          recDecl.numIndices = expectedNidx ∧
          recDecl.rules.length = expectedCtors.size ∧
          (∀ (i : Nat) (rule : Export.RecursorRule), recDecl.rules[i]? = some rule →
            expectedCtors[i]? = some (rule.ctor, rule.nfields)) ∧
          ∃ (krty krTerm : KExpr) (e' ty' : Expr ζ' expectedNl 0) (u : Level expectedNl),
            translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type = .ok krty ∧
            translateExportExpr st' recDecl.levelParams List.nil false none 0
              (.const recDecl.name (recDecl.levelParams.map .param)) = .ok krTerm ∧
            KExpr.Denotes E' expectedNl 0 krTerm e' ∧
            KExpr.Denotes E' expectedNl 0 krty ty' ∧
            E'[.nil] ⊢ ty' : .sort u ∧
            E'[.nil] ⊢ e' : ty')

/-- Monotonicity of `kE` and `table` follows directly from `RawDeclCertified`. -/
theorem RawDeclCertified.mono {ζ₀ ζ' : Sigs} {st st' : RawState} {d : Export.Decl}
    {E₀ : Env ζ₀} {E' : Env ζ'} (hcert : RawDeclCertified st st' d E₀ E') :
    (∀ (pos : Nat) (e : KEntry), st.kE[pos]? = some e → st'.kE[pos]? = some e) ∧
    (∀ (nm : Name) (b : KBinding), st.table.get? nm = some b → st'.table.get? nm = some b) := by
  have hinsMono : ∀ {t : Std.HashMap Name KBinding} {cNm nm : Name} {b0 b : KBinding},
      t.get? cNm = none → t.get? nm = some b → (t.insert cNm b0).get? nm = some b := by
    intro t cNm nm b0 b hnone hget
    have hne : cNm ≠ nm := fun heq => by subst heq; rw [hnone] at hget; cases hget
    rwa [hashMap_get?_insert_ne t hne]
  cases d with
  | «axiom» c _ =>
    obtain ⟨⟨_, _, _, _, _, hfr⟩, _, htab, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «def» c _ _ _ =>
    obtain ⟨⟨_, _, _, _, _, hfr⟩, _, htab, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «theorem» c _ =>
    obtain ⟨⟨_, _, _, _, hfr⟩, _, htab, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «opaque» c _ _ =>
    obtain ⟨⟨_, _, _, _, _, hfr⟩, _, htab, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | quot c kind =>
    obtain ⟨⟨_, _, _, hfr⟩, _, _, _, _, _, _, pos, hq, htab, _⟩ := hcert
    refine ⟨fun _ _ hp => ?_, fun _ _ hg => htab ▸ hinsMono hfr hg⟩
    cases kind with
    | type => obtain ⟨_, _, _, hpush⟩ := hq; exact hpush ▸ array_getElem?_push_of_some hp
    | ctor => obtain ⟨_, hkeq⟩ := hq; exact hkeq ▸ hp
    | lift | ind => obtain ⟨_, _, hkeq⟩ := hq; exact hkeq ▸ hp
  | «inductive» types ctors recs =>
    obtain ⟨kI, metaOrders, boundRecs, hst1, _, _, _, _, _, _, _, _, _, _, hpush, htab, _, _, _, _, _, _, hbr, _⟩ := hcert
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfrAll, _, _, _, hrSub, _, _⟩ := hst1
    refine ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp, fun nm b hg => ?_⟩
    rw [htab]
    have hnot : nm ∉ collectIndNames types boundRecs := fun hmem => by
      have hmemAll := mem_allIndBlockNames_of_mem_collectIndNames hbr (fun r hr => (hrSub r hr).1) hmem
      have := (hfrAll nm hmemAll).1; rw [this] at hg; cases hg
    have hnotOm : nm ∉ (genRecNames types kI.auxSorts.size).filter (fun rn => !(recs.map (·.name)).contains rn) := fun hmem => by
      have hmemGen : nm ∈ genRecNames types kI.auxSorts.size := (List.mem_filter.mp hmem).1
      have hmemAll : nm ∈ allIndBlockNames types kI.auxSorts.size := by
        unfold allIndBlockNames; exact List.mem_append_right _ hmemGen
      have := (hfrAll nm hmemAll).1; rw [this] at hg; cases hg
    rwa [insertIndBindings_get?_of_not_mem _ _ _ _ _ _ _ _ nm hnot hnotOm]

/-- Single-declaration soundness for raw `Export.Decl` admission via `stepRawDecl`. -/
theorem stepRawDecl_sound {ζ : Sigs} {E : Env ζ} {st st' : RawState} {d : Export.Decl}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E)
    (hadm : KEnvAdmissible st.kE E) (hka : st.ka.Valid E)
    (htok : TableOK st.table st.kE) (hacc : AccelTableOK st.table st.ka)
    (h : stepRawDecl st d = .ok st') :
    ∃ (ζ' : Sigs) (E' : Env ζ') (pre : E.as ⟶ E'.as),
      EnvWF E' ∧
      KEnv.Denotes st'.kE E' ∧
      KEnvAdmissible st'.kE E' ∧
      st'.ka.Valid E' ∧
      TableOK st'.table st'.kE ∧
      AccelTableOK st'.table st'.ka ∧
      RawDeclCertified st st' d E E' ∧
      (isRawAxiom d = false → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) := by
  have hinsMono : ∀ {t : Std.HashMap Name KBinding} {cNm : Name} {b0 : KBinding},
      t.get? cNm = none → ∀ nm b, t.get? nm = some b → (t.insert cNm b0).get? nm = some b := by
    intro t cNm b0 hnone nm b hget
    have hne : cNm ≠ nm := fun heq => by subst heq; rw [hnone] at hget; cases hget
    rwa [hashMap_get?_insert_ne t hne]
  have hconstValid : ∀ {kE : KEnv} {ke : KEntry} {nl : Nat},
      (match ke with
       | .axiom n _ | .theorem n _ | .opaque n _ | .def n _ _ _ => n = nl
       | _ => False) →
      (KBinding.const kE.size nl).Valid (kE.push ke) := by
    intro kE ke nl hke
    cases ke <;> first | exact hke.elim | (simp only [KBinding.Valid, Array.getElem?_push_size]; exact hke)
  unfold stepRawDecl at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hfuel : (st.fuel == 0) with
  | true => simp [hfuel] at h
  | false =>
    simp only [hfuel, Bool.false_eq_true, ↓reduceIte] at h
    cases d with
    | «axiom» c isUnsafe =>
      dsimp only at h
      cases hu : isUnsafe with
      | true => simp [hu] at h
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        cases hres : checkReservedDecl (.«axiom» c false) with
        | error _ => rw [hres] at h; cases h
        | «ok» uRes =>
        cases uRes; rw [hres] at h; dsimp only at h
        cases hnm : checkNonQuotDeclName c.name with
        | error _ => rw [hnm] at h; cases h
        | «ok» _ =>
          rw [hnm] at h; dsimp only at h
          cases hlp : checkLevelParamsUnique c.levelParams with
          | error _ => rw [hlp] at h; cases h
          | «ok» _ =>
            rw [hlp] at h; dsimp only at h
            cases hfr : checkFreshNames st.table (c.name :: List.nil) with
            | error _ => rw [hfr] at h; cases h
            | «ok» _ =>
              rw [hfr] at h; dsimp only at h
              cases htr : translateExportExpr st c.levelParams List.nil false none 0 c.type with
              | error _ => rw [htr] at h; cases h
              | «ok» kty =>
                rw [htr] at h; dsimp only at h
                cases hck : checkDecl st.fuel st.kE (KDecl.axiom c.levelParams.length kty) st.ka with
                | none => rw [hck] at h; cases h
                | some kE' =>
                  rw [hck] at h; dsimp only at h
                  injection h with hst'; subst hst'
                  obtain ⟨t', u, hdt', hts', _, hwf', hden', hpush⟩ :=
                    checkDecl_axiom_sound hE hkE hka hck
                  have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                  have ⟨hnoN, hnoQ⟩ := checkNonQuotDeclName_sound hnm
                  have htok' : TableOK (st.table.insert c.name (.const st.kE.size c.levelParams.length)) kE' :=
                    hpush ▸ htok.push.insert (hconstValid rfl) hnoN
                  exact ⟨_, E.snoc (.axiom t'), .step .refl, hwf', hden',
                    hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                    hacc.mono (hinsMono hfresh),
                    ⟨⟨htok.noNested, rfl, hnoN, hnoQ, checkLevelParamsUnique_sound hlp, hfresh⟩,
                      checkReservedDecl_sound (numNested := 0) hres trivial,
                      rfl, rfl, rfl, rfl, kty, t', u, htr, hdt', hts', hpush⟩,
                    fun hax => by simp [isRawAxiom] at hax⟩
    | «def» c value safety hints =>
      dsimp only at h
      cases hsaf : safety with
      | «unsafe» | «partial» => simp [hsaf] at h
      | safe =>
        simp only [hsaf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hres : checkReservedDecl (.«def» c value .safe hints) with
        | error _ => rw [hres] at h; cases h
        | «ok» uRes =>
        cases uRes; rw [hres] at h; dsimp only at h
        cases hnm : checkNonQuotDeclName c.name with
        | error _ => rw [hnm] at h; cases h
        | «ok» _ =>
          rw [hnm] at h; dsimp only at h
          cases hlp : checkLevelParamsUnique c.levelParams with
          | error _ => rw [hlp] at h; cases h
          | «ok» _ =>
            rw [hlp] at h; dsimp only at h
            cases hfr : checkFreshNames st.table (c.name :: List.nil) with
            | error _ => rw [hfr] at h; cases h
            | «ok» _ =>
              rw [hfr] at h; dsimp only at h
              cases htr1 : translateExportExpr st c.levelParams List.nil false none 0 c.type with
              | error _ => rw [htr1] at h; cases h
              | «ok» kty =>
                rw [htr1] at h; dsimp only at h
                cases htr2 : translateExportExpr st c.levelParams List.nil false none 0 value with
                | error _ => rw [htr2] at h; cases h
                | «ok» kval =>
                  rw [htr2] at h; dsimp only at h
                  cases hck : checkDecl st.fuel st.kE
                      (KDecl.def c.levelParams.length kty kval (some (hintsToHeight hints))) st.ka with
                  | none => rw [hck] at h; cases h
                  | some kE' =>
                    rw [hck] at h; dsimp only at h
                    injection h with hst'; subst hst'
                    obtain ⟨t', v', u, hdt', hdv', hts', hvt', _, hwf', hden', hpush⟩ :=
                      checkDecl_def_sound hE hkE hka hck
                    set stMid : RawState := {
                      st with
                      kE := kE'
                      table := st.table.insert c.name (.const st.kE.size c.levelParams.length)
                      defBodies := st.defBodies.insert c.name (c.levelParams, value)
                      posNames := st.posNames.push c.name
                    }
                    have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                    have ⟨hnoN, hnoQ⟩ := checkNonQuotDeclName_sound hnm
                    have hkaMid : stMid.ka.Valid (E.snoc (.def t' v')) := hka.map (.step .refl)
                    have htokMid : TableOK stMid.table kE' :=
                      hpush ▸ htok.push.insert (hconstValid rfl) hnoN
                    have haccMid : AccelTableOK stMid.table stMid.ka := hacc.mono (hinsMono hfresh)
                    have ⟨hkEq, htEq, _, hka', hacc'⟩ := updateDefAccelMeta_valid (st := stMid) (name := c.name)
                      (pos := st.kE.size) hwf' hden' htokMid hkaMid haccMid (hashMap_get?_insert_self _ _ _)
                    have ⟨hDefSrc, hDefCtorN, hDefBodies⟩ := updateDefAccelMeta_indSources_ctorNames stMid c.name st.kE.size
                    have hpush' := hkEq.trans hpush
                    have htok' : TableOK (updateDefAccelMeta stMid c.name st.kE.size).table
                        (updateDefAccelMeta stMid c.name st.kE.size).kE := by
                      rw [hkEq, htEq]; exact htokMid
                    exact ⟨_, E.snoc (.def t' v'), .step .refl, hwf',
                      hkEq.symm ▸ hden',
                      hpush' ▸ .snoc_small hadm trivial,
                      hka', htok', hacc',
                      ⟨⟨htok.noNested, rfl, hnoN, hnoQ, checkLevelParamsUnique_sound hlp, hfresh⟩,
                        checkReservedDecl_sound (numNested := 0) hres trivial,
                        htEq, hDefCtorN, hDefSrc, hDefBodies,
                        kty, kval, _, t', v', u, htr1, htr2, hdt', hdv', hts', hvt', hpush'⟩,
                      fun _ => .step .refl nofun⟩
    | «theorem» c value =>
      dsimp only at h
      cases hres : checkReservedDecl (.«theorem» c value) with
      | error _ => rw [hres] at h; cases h
      | «ok» uRes =>
      cases uRes; rw [hres] at h; dsimp only at h
      cases hnm : checkNonQuotDeclName c.name with
      | error _ => rw [hnm] at h; cases h
      | «ok» _ =>
        rw [hnm] at h; dsimp only at h
        cases hlp : checkLevelParamsUnique c.levelParams with
        | error _ => rw [hlp] at h; cases h
        | «ok» _ =>
          rw [hlp] at h; dsimp only at h
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases htr1 : translateExportExpr st c.levelParams List.nil false none 0 c.type with
            | error _ => rw [htr1] at h; cases h
            | «ok» kty =>
              rw [htr1] at h; dsimp only at h
              cases htr2 : translateExportExpr st c.levelParams List.nil false none 0 value with
              | error _ => rw [htr2] at h; cases h
              | «ok» kval =>
                rw [htr2] at h; dsimp only at h
                cases hck : checkDecl st.fuel st.kE (KDecl.theorem c.levelParams.length kty kval) st.ka with
                | none => rw [hck] at h; cases h
                | some kE' =>
                  rw [hck] at h; dsimp only at h
                  injection h with hst'; subst hst'
                  obtain ⟨t', v', hdt', hdv', htp', hvt', _, hwf', hden', hpush⟩ :=
                    checkDecl_theorem_sound hE hkE hka hck
                  have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                  have ⟨hnoN, hnoQ⟩ := checkNonQuotDeclName_sound hnm
                  have htok' : TableOK (st.table.insert c.name (.const st.kE.size c.levelParams.length)) kE' :=
                    hpush ▸ htok.push.insert (hconstValid rfl) hnoN
                  exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                    hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                    hacc.mono (hinsMono hfresh),
                    ⟨⟨htok.noNested, hnoN, hnoQ, checkLevelParamsUnique_sound hlp, hfresh⟩,
                      checkReservedDecl_sound (numNested := 0) hres trivial,
                      rfl, rfl, rfl, rfl, kty, kval, t', v', htr1, htr2, hdt', hdv', htp', hvt', hpush⟩,
                    fun _ => .step .refl nofun⟩
    | «opaque» c value isUnsafe =>
      dsimp only at h
      cases hu : isUnsafe with
      | true => simp [hu] at h
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        cases hres : checkReservedDecl (.«opaque» c value false) with
        | error _ => rw [hres] at h; cases h
        | «ok» uRes =>
        cases uRes; rw [hres] at h; dsimp only at h
        cases hnm : checkNonQuotDeclName c.name with
        | error _ => rw [hnm] at h; cases h
        | «ok» _ =>
          rw [hnm] at h; dsimp only at h
          cases hlp : checkLevelParamsUnique c.levelParams with
          | error _ => rw [hlp] at h; cases h
          | «ok» _ =>
            rw [hlp] at h; dsimp only at h
            cases hfr : checkFreshNames st.table (c.name :: List.nil) with
            | error _ => rw [hfr] at h; cases h
            | «ok» _ =>
              rw [hfr] at h; dsimp only at h
              cases htr1 : translateExportExpr st c.levelParams List.nil false none 0 c.type with
              | error _ => rw [htr1] at h; cases h
              | «ok» kty =>
                rw [htr1] at h; dsimp only at h
                cases htr2 : translateExportExpr st c.levelParams List.nil false none 0 value with
                | error _ => rw [htr2] at h; cases h
                | «ok» kval =>
                  rw [htr2] at h; dsimp only at h
                  cases hck : checkDecl st.fuel st.kE (KDecl.opaque c.levelParams.length kty kval) st.ka with
                  | none => rw [hck] at h; cases h
                  | some kE' =>
                    rw [hck] at h; dsimp only at h
                    injection h with hst'; subst hst'
                    obtain ⟨t', v', u, hdt', hdv', hts', hvt', _, hwf', hden', hpush⟩ :=
                      checkDecl_opaque_sound hE hkE hka hck
                    have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                    have ⟨hnoN, hnoQ⟩ := checkNonQuotDeclName_sound hnm
                    have htok' : TableOK (st.table.insert c.name (.const st.kE.size c.levelParams.length)) kE' :=
                      hpush ▸ htok.push.insert (hconstValid rfl) hnoN
                    exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                      hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                      hacc.mono (hinsMono hfresh),
                      ⟨⟨htok.noNested, rfl, hnoN, hnoQ, checkLevelParamsUnique_sound hlp, hfresh⟩,
                        checkReservedDecl_sound (numNested := 0) hres trivial,
                        rfl, rfl, rfl, rfl, kty, kval, t', v', u, htr1, htr2, hdt', hdv', hts', hvt', hpush⟩,
                      fun _ => .step .refl nofun⟩
    | quot c kind =>
      dsimp +zetaHave only at h
      cases hres : checkReservedDecl (.quot c kind) with
      | error _ => rw [hres] at h; cases h
      | «ok» uRes =>
      cases uRes; rw [hres] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hnmEq
      have hnmEq' : c.name = expectedQuotName kind := beq_iff_eq.mp hnmEq
      have hnoNestedQ : hasRootName "_nested" c.name = false := by
        rw [hnmEq']; cases kind <;> rfl
      cases hlp : checkLevelParamsUnique c.levelParams with
      | error _ => rw [hlp] at h; cases h
      | «ok» _ =>
        rw [hlp] at h; dsimp only at h
        have hlpNodup := checkLevelParamsUnique_sound hlp
        cases kind with
        | type =>
          dsimp only at h
          split at h; swap; · cases h
          rename_i hnl
          have hnlEq : c.levelParams.length = 1 := beq_iff_eq.mp hnl
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases htr : translateExportExpr st c.levelParams List.nil false none 0 c.type with
            | error _ => rw [htr] at h; cases h
            | «ok» kty =>
              rw [htr] at h; dsimp only at h
              cases hexp : expectedQuotType .type c.levelParams with
              | error _ => rw [hexp] at h; cases h
              | «ok» expTy =>
                rw [hexp] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i htyEq
                have htyEq' : c.type = expTy := beq_iff_eq.mp htyEq
                cases hget : st.table.get? `Eq with
                | none => rw [hget] at h; cases h
                | some b =>
                  cases b with
                  | ind eqPos s =>
                    cases s with
                    | succ _ => rw [hget] at h; cases h
                    | zero =>
                      rw [hget] at h; simp only at h
                      cases heqSrc : checkEqSourceForQuot st eqPos with
                      | error _ => rw [heqSrc] at h; cases h
                      | «ok» _ =>
                      rw [heqSrc] at h; dsimp only at h
                      cases hck : checkDecl st.fuel st.kE (KDecl.quot eqPos) st.ka with
                      | none => rw [hck] at h; cases h
                      | some kE' =>
                        rw [hck] at h; dsimp only at h
                        split at h; swap; · cases h
                        rename_i hcl
                        split at h; swap; · cases h
                        rename_i htyck
                        injection h with hst'; subst hst'
                        obtain ⟨ηeq, _, hwf', hden', hpush⟩ := checkDecl_quot_sound hE hkE hck
                        obtain ⟨kIEq, eqSrc, eqTy, reflTy, mkEqTy, mkReflTy,
                          hkEq, hsrcEq, hAllEq, hLpEq, hNpEq, hNnEq, hIdxSzEq, hIdx0Eq,
                          hFtEq, hCt0Eq, hCtSzEq, hLuEq, hLuRefl, hEqProj, hReflProj⟩ :=
                          checkEqSourceForQuot_sound heqSrc
                        have hisEq : KEq.isEq kIEq = true := by
                          simp only [checkDecl, hkEq] at hck
                          by_cases h1 : KEq.isEq kIEq = true
                          · exact h1
                          · simp [h1, guard] at hck
                        have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                        have hka' : st.ka.Valid (E.snoc (.quot ηeq)) := hka.map (.step .refl)
                        obtain ⟨ty₀, u₀, hdt₀, hts₀⟩ := checkKClosedType_sound hE hkE hka hcl
                        have htyck' : checkKTermType st.fuel kE' st.ka c.levelParams.length
                            (.head (.quot st.kE.size .type (FLevel.params c.levelParams.length))) kty = true := by
                          simpa [hnlEq] using htyck
                        obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hwf' hden' hka' htyck'
                        have htok' : TableOK (st.table.insert c.name (.quot st.kE.size .type)) kE' := by
                          rw [hpush]; exact htok.push.insert (by simp [KBinding.Valid]) hnoNestedQ
                        have hAdmit12 : AdmitStep12Quotient st
                            { st with kE := kE', table := st.table.insert c.name (.quot st.kE.size .type), posNames := st.posNames.push c.name }
                            c .type :=
                          ⟨hnmEq', hlpNodup, hnlEq, hfresh,
                            ⟨expTy, hexp, htyEq' ▸ eqProjExpr_refl c.levelParams expTy⟩,
                            eqPos, kIEq, eqSrc, eqTy, reflTy, mkEqTy, mkReflTy,
                            hget, hkEq, hisEq, hsrcEq, hAllEq, hLpEq, hNpEq, hNnEq,
                            hIdxSzEq, hIdx0Eq, hFtEq, hCt0Eq, hCtSzEq, hLuEq, hLuRefl,
                            hEqProj, hReflProj, hpush, rfl⟩
                        exact ⟨_, E.snoc (.quot ηeq), .step .refl, hwf', hden',
                          hpush ▸ .snoc_small hadm trivial, hka', htok',
                          hacc.mono (hinsMono hfresh),
                          ⟨⟨htok.noNested, hnmEq', hlpNodup, hfresh⟩,
                            hAdmit12,
                            checkReservedDecl_sound (numNested := 0) hres trivial,
                            rfl, rfl, rfl, hnlEq, st.kE.size,
                            ⟨rfl, eqPos, hget, hpush⟩, rfl,
                            kty, e', ty', u, htr, ⟨ty₀, u₀, hdt₀, hts₀⟩, hde, hdt, hts, het⟩,
                          fun _ => .step .refl nofun⟩
                  | _ => rw [hget] at h; cases h
        | ctor =>
          dsimp only at h
          split at h; swap; · cases h
          rename_i hnl
          have hnlEq : c.levelParams.length = 1 := beq_iff_eq.mp hnl
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases htr : translateExportExpr st c.levelParams List.nil false none 0 c.type with
            | error _ => rw [htr] at h; cases h
            | «ok» kty =>
              rw [htr] at h; dsimp only at h
              cases hexp : expectedQuotType .ctor c.levelParams with
              | error _ => rw [hexp] at h; cases h
              | «ok» expTy =>
                rw [hexp] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i htyEq
                have htyEq' : c.type = expTy := beq_iff_eq.mp htyEq
                cases hget : st.table.get? `Quot with
                | none => rw [hget] at h; cases h
                | some b =>
                  cases b with
                  | quot pos qk =>
                    cases qk with
                    | type =>
                      rw [hget] at h; simp only at h
                      split at h; swap; · cases h
                      rename_i htyck
                      injection h with hst'; subst hst'
                      have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                      have htyck' : checkKTermType st.fuel st.kE st.ka c.levelParams.length
                          (.head (.quot pos .mk (FLevel.params c.levelParams.length))) kty = true := by
                        simpa [hnlEq] using htyck
                      obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka htyck'
                      have hqVal : (KBinding.quot pos .type).Valid st.kE := (htok `Quot _ hget).1
                      have hAdmit12 : AdmitStep12Quotient st
                          { st with table := st.table.insert c.name (.quot pos .mk) } c .ctor :=
                        ⟨hnmEq', hlpNodup, hnlEq, hfresh,
                          ⟨expTy, hexp, htyEq' ▸ eqProjExpr_refl c.levelParams expTy⟩,
                          pos, hget, rfl, rfl⟩
                      exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                        htok.insert (by simpa [KBinding.Valid] using hqVal) hnoNestedQ,
                        hacc.mono (hinsMono hfresh),
                        ⟨⟨htok.noNested, hnmEq', hlpNodup, hfresh⟩,
                          hAdmit12,
                          checkReservedDecl_sound (numNested := 0) hres trivial,
                          rfl, rfl, rfl, hnlEq, pos,
                          ⟨hget, rfl⟩, rfl,
                          kty, e', ty', u, htr, trivial, hde, hdt, hts, het⟩,
                        fun _ => .refl⟩
                    | _ => rw [hget] at h; cases h
                  | _ => rw [hget] at h; cases h
        | lift =>
          dsimp only at h
          split at h; swap; · cases h
          rename_i hnl
          have hnlEq : c.levelParams.length = 2 := beq_iff_eq.mp hnl
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases htr : translateExportExpr st c.levelParams List.nil false none 0 c.type with
            | error _ => rw [htr] at h; cases h
            | «ok» kty =>
              rw [htr] at h; dsimp only at h
              cases hexp : expectedQuotType .lift c.levelParams with
              | error _ => rw [hexp] at h; cases h
              | «ok» expTy =>
                rw [hexp] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i htyEq
                have htyEq' : c.type = expTy := beq_iff_eq.mp htyEq
                cases hget : st.table.get? `Quot with
                | none => rw [hget] at h; cases h
                | some b =>
                  cases b with
                  | quot pos qk =>
                    cases qk with
                    | type =>
                      rw [hget] at h; simp only at h
                      cases hgetMk : st.table.get? `Quot.mk with
                      | none => rw [hgetMk] at h; cases h
                      | some bMk =>
                        cases bMk with
                        | quot posMk qkMk =>
                          cases qkMk with
                          | mk =>
                            rw [hgetMk] at h; simp only at h
                            split at h; swap; · cases h
                            rename_i hposEq
                            have hposEq' : posMk = pos := beq_iff_eq.mp hposEq
                            subst posMk
                            split at h; swap; · cases h
                            rename_i htyck
                            injection h with hst'; subst hst'
                            have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                            have htyck' : checkKTermType st.fuel st.kE st.ka c.levelParams.length
                                (.head (.quot pos .lift (FLevel.params c.levelParams.length))) kty = true := by
                              simpa [hnlEq] using htyck
                            obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka htyck'
                            have hqVal : (KBinding.quot pos .type).Valid st.kE := (htok `Quot _ hget).1
                            have hAdmit12 : AdmitStep12Quotient st
                                { st with table := st.table.insert c.name (.quot pos .lift) } c .lift :=
                              ⟨hnmEq', hlpNodup, hnlEq, hfresh,
                                ⟨expTy, hexp, htyEq' ▸ eqProjExpr_refl c.levelParams expTy⟩,
                                pos, hget, hgetMk, rfl, rfl⟩
                            exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                              htok.insert (by simpa [KBinding.Valid] using hqVal) hnoNestedQ,
                              hacc.mono (hinsMono hfresh),
                              ⟨⟨htok.noNested, hnmEq', hlpNodup, hfresh⟩,
                                hAdmit12,
                                checkReservedDecl_sound (numNested := 0) hres trivial,
                                rfl, rfl, rfl, hnlEq, pos,
                                ⟨hget, hgetMk, rfl⟩, rfl,
                                kty, e', ty', u, htr, trivial, hde, hdt, hts, het⟩,
                              fun _ => .refl⟩
                          | _ => rw [hgetMk] at h; cases h
                        | _ => rw [hgetMk] at h; cases h
                    | _ => rw [hget] at h; cases h
                  | _ => rw [hget] at h; cases h
        | ind =>
          dsimp only at h
          split at h; swap; · cases h
          rename_i hnl
          have hnlEq : c.levelParams.length = 1 := beq_iff_eq.mp hnl
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases htr : translateExportExpr st c.levelParams List.nil false none 0 c.type with
            | error _ => rw [htr] at h; cases h
            | «ok» kty =>
              rw [htr] at h; dsimp only at h
              cases hexp : expectedQuotType .ind c.levelParams with
              | error _ => rw [hexp] at h; cases h
              | «ok» expTy =>
                rw [hexp] at h; dsimp only at h
                split at h; swap; · cases h
                rename_i htyEq
                have htyEq' : c.type = expTy := beq_iff_eq.mp htyEq
                cases hget : st.table.get? `Quot with
                | none => rw [hget] at h; cases h
                | some b =>
                  cases b with
                  | quot pos qk =>
                    cases qk with
                    | type =>
                      rw [hget] at h; simp only at h
                      cases hgetMk : st.table.get? `Quot.mk with
                      | none => rw [hgetMk] at h; cases h
                      | some bMk =>
                        cases bMk with
                        | quot posMk qkMk =>
                          cases qkMk with
                          | mk =>
                            rw [hgetMk] at h; simp only at h
                            split at h; swap; · cases h
                            rename_i hposEq
                            have hposEq' : posMk = pos := beq_iff_eq.mp hposEq
                            subst posMk
                            split at h; swap; · cases h
                            rename_i htyck
                            injection h with hst'; subst hst'
                            have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                            have htyck' : checkKTermType st.fuel st.kE st.ka c.levelParams.length
                                (.head (.quot pos .ind (FLevel.params c.levelParams.length))) kty = true := by
                              simpa [hnlEq] using htyck
                            obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka htyck'
                            have hqVal : (KBinding.quot pos .type).Valid st.kE := (htok `Quot _ hget).1
                            have hAdmit12 : AdmitStep12Quotient st
                                { st with table := st.table.insert c.name (.quot pos .ind) } c .ind :=
                              ⟨hnmEq', hlpNodup, hnlEq, hfresh,
                                ⟨expTy, hexp, htyEq' ▸ eqProjExpr_refl c.levelParams expTy⟩,
                                pos, hget, hgetMk, rfl, rfl⟩
                            exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                              htok.insert (by simpa [KBinding.Valid] using hqVal) hnoNestedQ,
                              hacc.mono (hinsMono hfresh),
                              ⟨⟨htok.noNested, hnmEq', hlpNodup, hfresh⟩,
                                hAdmit12,
                                checkReservedDecl_sound (numNested := 0) hres trivial,
                                rfl, rfl, rfl, hnlEq, pos,
                                ⟨hget, hgetMk, rfl⟩, rfl,
                                kty, e', ty', u, htr, trivial, hde, hdt, hts, het⟩,
                              fun _ => .refl⟩
                          | _ => rw [hgetMk] at h; cases h
                        | _ => rw [hgetMk] at h; cases h
                    | _ => rw [hget] at h; cases h
                  | _ => rw [hget] at h; cases h
    | «inductive» types ctors recs =>
      dsimp only at h
      cases hs1pre : checkStep1IndPre types ctors recs with
      | error _ => rw [hs1pre] at h; cases h
      | «ok» first =>
        rw [hs1pre] at h; dsimp only at h
        cases hfp : extractFirstParams st (types.map (·.name)) first with
        | error _ => rw [hfp] at h; cases h
        | «ok» kParams =>
          rw [hfp] at h; dsimp only at h
          cases hs2c : checkStep2CtorParams st (types.map (·.name)) first.levelParams first.numParams kParams ctors with
          | error _ => rw [hs2c] at h; cases h
          | «ok» _ =>
            rw [hs2c] at h; dsimp only at h
            cases hs3 : checkStep3Uniformity (types.map (·.name)) first.levelParams first.numParams ctors with
            | error _ => rw [hs3] at h; cases h
            | «ok» _ =>
              rw [hs3] at h; dsimp only at h
              cases hs4 : checkStep4CtorShapes (types.map (·.name)) first.levelParams first.numParams types ctors with
              | error _ => rw [hs4] at h; cases h
              | «ok» _ =>
                rw [hs4] at h; dsimp only at h
                cases hres : checkReservedDecl (.«inductive» types ctors recs) with
                | error _ => rw [hres] at h; cases h
                | «ok» uRes =>
                cases uRes; rw [hres] at h; dsimp only at h
                cases hdisc : runNestedDiscovery st first.levelParams (types.map (·.name)) first.numParams types ctors with
                | error _ => rw [hdisc] at h; cases h
                | «ok» disc =>
                  rw [hdisc] at h; dsimp only at h
                  cases hs7 : checkStep7NestedGuards disc.groups disc.auxReplaced with
                  | error _ => rw [hs7] at h; cases h
                  | «ok» _ =>
                    rw [hs7] at h; dsimp only at h
                    cases hpeel : peelAllFormersInE st first kParams types with
                    | error _ => rw [hpeel] at h; cases h
                    | «ok» peelRes =>
                      rcases peelRes with ⟨kIndices, blockLevel, pVsE, pCtxE, inferSt0⟩
                      rw [hpeel] at h; dsimp only at h
                      cases hftemp : buildFTempEnv st first kParams kIndices blockLevel types disc.auxQueue with
                      | error _ => rw [hftemp] at h; cases h
                      | «ok» ftempRes =>
                        rcases ftempRes with ⟨stFPrimary, stFtemp, auxKSpecs⟩
                        rw [hftemp] at h; dsimp only at h
                        cases hctF : checkCtorsInF stFPrimary first.levelParams.length ctors with
                        | error _ => rw [hctF] at h; cases h
                        | «ok» _ =>
                          rw [hctF] at h; dsimp only at h
                          cases hpushC : pushAllCtorsInC stFPrimary ctors first.levelParams.length 0 types
                              stFPrimary.kE stFPrimary.table ∅ with
                          | error _ => rw [hpushC] at h; cases h
                          | «ok» cRes =>
                            rcases cRes with ⟨kEC, tabC, ctorFlatPos⟩
                            rw [hpushC] at h; dsimp only at h
                            set stC : RawState := { stFPrimary with kE := kEC, table := tabC }
                            cases hs5 : checkStep5Positivity st stFtemp first kParams kIndices pVsE pCtxE inferSt0
                                types ctors disc auxKSpecs with
                            | error _ => rw [hs5] at h; cases h
                            | «ok» s5Res =>
                              rcases s5Res with ⟨kCtors, metaOrders, auxSorts⟩
                              rw [hs5] at h; dsimp only at h
                              cases hAuxSz : (auxSorts.size == disc.auxQueue.size) with
                              | false => simp [hAuxSz] at h
                              | true =>
                              simp only [hAuxSz, ↓reduceIte] at h
                              have hAuxSzEq0 : disc.auxQueue.size = auxSorts.size :=
                                (beq_iff_eq.mp hAuxSz).symm
                              cases hass : assembleKInductive first kParams kIndices blockLevel kCtors auxSorts
                                  (computeIndFlags (types.map (·.name)) disc.primReplaced disc.auxReplaced).1
                                  (computeIndFlags (types.map (·.name)) disc.primReplaced disc.auxReplaced).2
                                  types recs with
                              | error _ => rw [hass] at h; cases h
                              | «ok» assRes =>
                                rcases assRes with ⟨kI, boundRecs⟩
                                rw [hass] at h; dsimp only at h
                                cases hs1post : checkStep1IndPost st.table first kI types recs boundRecs with
                                | error _ => rw [hs1post] at h; cases h
                                | «ok» _ =>
                                  rw [hs1post] at h; dsimp only at h
                                  cases hresRec : checkReservedRecNames (genRecNames types kI.auxSorts.size) with
                                  | error _ => rw [hresRec] at h; cases h
                                  | «ok» _ =>
                                  rw [hresRec] at h; dsimp only at h
                                  cases hs8 : checkStep8Universes st stFtemp first kI disc recs with
                                  | error _ => rw [hs8] at h; cases h
                                  | «ok» _ =>
                                  rw [hs8] at h; dsimp only at h
                                  cases hnestedDec : (decide (kI.auxSorts.size > 0) && !kLevelLe kI.nlevels (.succ .zero) kI.level) with
                                  | true => simp [hnestedDec] at h
                                  | false =>
                                  simp only [hnestedDec, Bool.false_eq_true, ↓reduceIte] at h
                                  cases hgen : generateBlockRecs st first kI metaOrders types ctors disc auxKSpecs with
                                  | error _ => rw [hgen] at h; cases h
                                  | «ok» genPkg =>
                                  rw [hgen] at h; dsimp only at h
                                  cases hcr0 : checkGenRecsInCR0 stC
                                      (if kI.largeElim then first.levelParams.length + 1 else first.levelParams.length)
                                      (types.length + disc.auxQueue.size) genPkg with
                                  | error _ => rw [hcr0] at h; cases h
                                  | «ok» stR0 =>
                                  rw [hcr0] at h; dsimp only at h
                                  cases hck : checkDecl st.fuel st.kE (KDecl.inductive kI) st.ka with
                                  | none => rw [hck] at h; cases h
                                  | some kE' =>
                                    rw [hck] at h; dsimp only at h
                                    set stTypes : RawState := {
                                      st with kE := kE', table := insertIndTypeBindings st.table st.kE.size types
                                    }
                                    set stTypesCtors0 : RawState := {
                                      st with kE := kE', table := insertIndTypeCtorTable st.table st.kE.size types metaOrders
                                    }
                                    set omittedRecs : List Name :=
                                      (genRecNames types kI.auxSorts.size).filter fun rn => !(recs.map (·.name)).contains rn
                                    set full := insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size
                                      types metaOrders boundRecs omittedRecs
                                    set stMid : RawState := {
                                      st with
                                      kE := kE'
                                      table := full.1
                                      ctorOrders := full.2.1
                                      ctorNames := full.2.2
                                      indSources := st.indSources.insert st.kE.size
                                        (buildStoredIndSource first kI.auxSorts.size types ctors)
                                      posNames := st.posNames.push first.name
                                    }
                                    cases hshape : checkIndShapePost stMid st.kE.size kI first kParams types ctors recs boundRecs with
                                    | error _ => rw [hshape] at h; cases h
                                    | «ok» _ =>
                                      rw [hshape] at h; dsimp only at h
                                      cases hpost1 : checkIndTypesPost st stMid st.kE.size kI 0 types with
                                      | error _ => rw [hpost1] at h; cases h
                                      | «ok» _ =>
                                        rw [hpost1] at h; dsimp only at h
                                        cases hpost2 : checkIndCtorsPost stTypes stMid st.kE.size kI.nlevels ctors with
                                        | error _ => rw [hpost2] at h; cases h
                                        | «ok» _ =>
                                          rw [hpost2] at h; dsimp only at h
                                          cases hrecC : checkRecsInC stC kE' st.ctorOrders st.kE.size types.length ctorFlatPos
                                              kI metaOrders (recs.zip (boundRecs.map Prod.snd)) with
                                          | error _ => rw [hrecC] at h; cases h
                                          | «ok» _ =>
                                            rw [hrecC] at h; dsimp only at h
                                            set stAcc : RawState := updateIndAccelMetaList stMid st.kE.size 0 types
                                            set stTypesCtors : RawState := { stTypesCtors0 with ka := stAcc.ka }
                                            cases hpost3 : checkIndRecsPost stTypesCtors stAcc st.kE.size kI types recs with
                                            | error _ => rw [hpost3] at h; cases h
                                            | «ok» _ =>
                                              rw [hpost3] at h; dsimp only at h
                                              cases hmatchGen : checkSuppliedRecsMatchGen types.length genPkg
                                                  (recs.zip (boundRecs.map Prod.snd)) with
                                              | error _ => rw [hmatchGen] at h; cases h
                                              | «ok» _ =>
                                              rw [hmatchGen] at h; dsimp only at h
                                              injection h with hst'; subst hst'
                                              obtain ⟨sig, entry, ke, hpush, hmatch, _, hwf', hden', hadm'⟩ :=
                                                checkDecl_sound hE hkE hka hck
                                              have hnoAx : ¬ IsAxiom entry := by
                                                cases entry with
                                                | «axiom» _ =>
                                                  cases ke with
                                                  | «inductive» _ =>
                                                    have hlt : st.kE.size < kE'.size := by rw [hpush, Array.size_push]; omega
                                                    have hent := hden'.entries st.kE.size hlt
                                                    subst hpush
                                                    simp only [Array.getElem_push_eq] at hent
                                                    cases hent with | «inductive» hlu _ =>
                                                    simp [Sigs.lookup, hkE.size] at hlu
                                                  | _ => cases hmatch
                                                | _ => nofun
                                              cases ke with
                                              | «inductive» kI' =>
                                                cases hmatch
                                                obtain ⟨hhead, htu, hcu, hru, hlpNd, hty1, hct1, hrc1, hclen1, hbij1, hrNd⟩ :=
                                                  checkStep1IndPre_sound hs1pre
                                                obtain ⟨hallNd, hallFresh, hrecSub, hdepsOk⟩ := checkStep1IndPost_sound hs1post
                                                obtain ⟨hkNlEq, hkParamsEq, hIdxSz, hCtorSz, _, hBRMap, hRecLen, hRows, hRecsV⟩ :=
                                                  checkIndShapePost_sound hshape
                                                obtain ⟨hIsRecEq, hIsReflEq, hkIEq, hBRTarget⟩ := assembleKInductive_sound hass
                                                obtain ⟨hDiscCap, hDiscNd, hDiscKeys, hDiscGrps, hDiscCov, hDiscDisjG⟩ :=
                                                  runNestedDiscovery_sound hdisc
                                                obtain ⟨hNoOwnPref, hAcyc⟩ := checkStep7NestedGuards_sound hs7
                                                have hAllParts : (types.map (·.name)).Nodup ∧ (types.flatMap (·.ctors)).Nodup ∧
                                                    (genRecNames types kI.auxSorts.size).Nodup := by
                                                  have h1 := hallNd
                                                  unfold allIndBlockNames at h1
                                                  rw [List.nodup_append] at h1
                                                  obtain ⟨h12, hgenNd, _⟩ := h1
                                                  rw [List.nodup_append] at h12
                                                  exact ⟨h12.1, h12.2.1, hgenNd⟩
                                                obtain ⟨firstParamExprs, firstRest, pTele', uP, htf1, hnoOcc1, htr1, hdp1, hts1⟩ :=
                                                  extractFirstParams_sound hE hkE hka hfp
                                                have hnpKParams : kParams.size = first.numParams := by
                                                  have h0 : types[0]? = some first := by
                                                    cases types with | nil => cases hhead | cons f r => simpa using hhead
                                                  have h1 := (hRows 0 first h0).1
                                                  simpa [hkParamsEq] using h1
                                                obtain ⟨ΔP₀, hΔP₀den, hΔP₀wf⟩ := kPiTele_sort_wf hE hdp1 hts1
                                                have hΔP₀pair : ∃ ΔP0 : Ctx ζ first.levelParams.length 0 first.numParams,
                                                    KTele.Denotes E first.levelParams.length 0 first.numParams kParams ΔP0 ∧
                                                    E[ΔP0] ⊢ ok := by
                                                  have hcast : ∀ {n1 n2 : Nat} (hn : n1 = n2) (Δ : Ctx ζ first.levelParams.length 0 n1),
                                                      KTele.Denotes E first.levelParams.length 0 n1 kParams Δ →
                                                      E[Δ] ⊢ ok →
                                                      ∃ Δ' : Ctx ζ first.levelParams.length 0 n2,
                                                        KTele.Denotes E first.levelParams.length 0 n2 kParams Δ' ∧
                                                        E[Δ'] ⊢ ok := by
                                                    rintro _ _ rfl Δ h1 h2; exact ⟨Δ, h1, h2⟩
                                                  exact hcast hnpKParams ΔP₀ hΔP₀den hΔP₀wf
                                                obtain ⟨ΔP0, hΔP0den, hΔP0wf⟩ := hΔP₀pair
                                                obtain ⟨ζF, E_F, ζFt, E_Ft, ΔP_F, hpre0F, hpreFFt,
                                                  hwfF, hdenF, hkaF, hstFka, hstFsz, hstFtab,
                                                  hΔPFden, hΔPFwf,
                                                  hwfFt, hdenFt, hkaFt, hstFtka, hstFtsz, hSpecsSz, hSpecs⟩ :=
                                                  buildFTempEnv_sound hE hkE hka hAllParts.1 hnpKParams hΔP0den hΔP0wf hftemp
                                                have hCtorsF := checkCtorsInF_sound hwfF hdenF (hstFka ▸ hkaF) hctF
                                                obtain ⟨ζC, E_C, hwfC, hdenC, hkaC, _, _, hFlatC⟩ :=
                                                  pushAllCtorsInC_sound hwfF hdenF (hstFka ▸ hkaF) hAllParts.2.1 hpushC
                                                have hRecsC := checkRecsInC_sound (stC := stC) hwfC hdenC (hstFka ▸ hkaC) hrecC
                                                have hfrCollect : ∀ nm ∈ collectIndNames types boundRecs, st.table.get? nm = none :=
                                                  fun nm hmem =>
                                                    (hallFresh nm (mem_allIndBlockNames_of_mem_collectIndNames hBRMap
                                                      (fun r hr => (hrecSub r hr).1) hmem)).1
                                                have hOmInAll : ∀ nm ∈ omittedRecs, nm ∈ allIndBlockNames types kI.auxSorts.size := by
                                                  intro nm hnm
                                                  unfold allIndBlockNames
                                                  exact List.mem_append_right _ (List.mem_filter.mp hnm).1
                                                have hfrOm : ∀ nm ∈ omittedRecs, st.table.get? nm = none :=
                                                  fun nm hnm => (hallFresh nm (hOmInAll nm hnm)).1
                                                have hkaMid : stMid.ka.Valid (E.snoc entry) := hka.map (.step .refl)
                                                have haccMid : AccelTableOK stMid.table stMid.ka := hacc.mono fun nm b hg => by
                                                  have hnot : nm ∉ collectIndNames types boundRecs := fun hmem => by
                                                    have := hfrCollect nm hmem; rw [this] at hg; cases hg
                                                  have hnotOm : nm ∉ omittedRecs := fun hmem => by
                                                    have := hfrOm nm hmem; rw [this] at hg; cases hg
                                                  exact (insertIndBindings_get?_of_not_mem st.table st.ctorOrders st.ctorNames
                                                    st.kE.size types metaOrders boundRecs omittedRecs nm hnot hnotOm).trans hg
                                                have hTys := checkIndTypesPost_sound (st := st) (st' := stMid)
                                                  hE hkE hka hwf' hden' hkaMid hpost1
                                                have hCtors := checkIndCtorsPost_sound (stTypes := stTypes) (st' := stMid)
                                                  hwf' hden' hkaMid hpost2
                                                have ⟨hkEq, htEq, hcoEq, hka', hacc'⟩ :=
                                                  updateIndAccelMetaList_valid (st := stMid) (pos := st.kE.size) (s := 0) (types := types)
                                                    hwf' hden' hkaMid haccMid
                                                have hdenAcc : KEnv.Denotes stAcc.kE (E.snoc entry) := hkEq.symm ▸ hden'
                                                have hRecs := checkIndRecsPost_sound (stTypesCtors := stTypesCtors) (st' := stAcc)
                                                  hwf' hdenAcc hka' hpost3
                                                have htokMid : TableOK stMid.table kE' := by
                                                  intro nm b hget
                                                  by_cases hOm : nm ∈ omittedRecs
                                                  · have hres := insertIndBindings_get?_of_omitted st.table st.ctorOrders st.ctorNames
                                                      st.kE.size types metaOrders boundRecs omittedRecs nm hOm
                                                    change full.1.get? nm = some b at hget
                                                    rw [hres, Option.some.injEq] at hget; subst hget
                                                    exact ⟨trivial, (hallFresh nm (hOmInAll nm hOm)).2.1⟩
                                                  · by_cases hmem : nm ∈ collectIndNames types boundRecs
                                                    · have hnoN := (hallFresh nm (mem_allIndBlockNames_of_mem_collectIndNames hBRMap
                                                        (fun r hr => (hrecSub r hr).1) hmem)).2.1
                                                      rw [mem_collectIndNames] at hmem
                                                      rcases hmem with ⟨ty, htyMem, hnmEq | hcnMem⟩ | ⟨p, hpMem, rfl⟩
                                                      · obtain ⟨s, hsLt, hsEq⟩ := List.getElem_of_mem htyMem
                                                        have hsGet : types[s]? = some ty := by
                                                          rw [List.getElem?_eq_getElem hsLt, hsEq]
                                                        obtain ⟨_, _, _, _, htyGet, _⟩ := hRows s ty hsGet
                                                        rw [hnmEq] at hget
                                                        rw [htyGet, Option.some.injEq] at hget; subst hget
                                                        exact ⟨by simp only [KBinding.Valid, hpush, Array.getElem?_push_size]; omega, hnoN⟩
                                                      · obtain ⟨s, hsLt, hsEq⟩ := List.getElem_of_mem htyMem
                                                        have hsGet : types[s]? = some ty := by
                                                          rw [List.getElem?_eq_getElem hsLt, hsEq]
                                                        obtain ⟨c, hcLt, hcEq⟩ := List.getElem_of_mem hcnMem
                                                        have hcGet : ty.ctors[c]? = some nm := by
                                                          rw [List.getElem?_eq_getElem hcLt, hcEq]
                                                        obtain ⟨_, _, _, _, _, hcnRows⟩ := hRows s ty hsGet
                                                        obtain ⟨mo, cs, kc, hcnGet, hcs, hkc, hord, _⟩ := hcnRows c nm hcGet
                                                        rw [hcnGet, Option.some.injEq] at hget; subst hget
                                                        exact ⟨by simp only [KBinding.Valid, hpush, Array.getElem?_push_size]; exact ⟨cs, kc, hcs, hkc, hord⟩, hnoN⟩
                                                      · obtain ⟨⟨mo, hrGet⟩, hvs⟩ := hRecsV p hpMem
                                                        rw [hrGet, Option.some.injEq] at hget; subst hget
                                                        exact ⟨by simp only [KBinding.Valid, hpush, Array.getElem?_push_size]; exact hvs, hnoN⟩
                                                    · have hget' := insertIndBindings_get?_of_not_mem st.table st.ctorOrders st.ctorNames
                                                        st.kE.size types metaOrders boundRecs omittedRecs nm hmem hOm
                                                      change full.1.get? nm = some b at hget
                                                      rw [hget'] at hget
                                                      rw [hpush]
                                                      exact ⟨(htok nm b hget).1.push, (htok nm b hget).2⟩
                                                have htok' : TableOK stAcc.table stAcc.kE := by
                                                  rw [hkEq, htEq]; exact htokMid
                                                -- Helper: `recTargetName` is injective on valid targets because `genRecNames` is `Nodup`.
                                                have hRecTargetInj : ∀ {t₁ t₂ : Sum Nat Nat} {rn : Name},
                                                    Sum.elim (· < types.length) (· < kI.auxSorts.size) t₁ →
                                                    Sum.elim (· < types.length) (· < kI.auxSorts.size) t₂ →
                                                    recTargetName first (types.map (·.name)) t₁ = some rn →
                                                    recTargetName first (types.map (·.name)) t₂ = some rn →
                                                    t₁ = t₂ := by
                                                  intro t₁ t₂ rn hv1 hv2 hr1 hr2
                                                  have hgenAt : ∀ (t : Sum Nat Nat)
                                                      (hv : Sum.elim (· < types.length) (· < kI.auxSorts.size) t)
                                                      (rn : Name),
                                                      recTargetName first (types.map (·.name)) t = some rn →
                                                      let idx := Sum.elim id (types.length + ·) t
                                                      ∃ hlt : idx < (genRecNames types kI.auxSorts.size).length,
                                                        (genRecNames types kI.auxSorts.size)[idx]'hlt = rn := by
                                                    have htypesCons : ∃ restT, types = first :: restT := by
                                                      cases types with
                                                      | nil => cases hhead
                                                      | cons f r => simp at hhead; subst hhead; exact ⟨r, rfl⟩
                                                    obtain ⟨restT, htyCons⟩ := htypesCons
                                                    intro t hv rn' hrt
                                                    cases t with
                                                    | inl s =>
                                                      simp only [Sum.elim_inl] at hv
                                                      simp only [recTargetName, List.getElem?_eq_getElem (by simp; omega : s < (types.map (·.name)).length),
                                                        Option.map_some, Option.some.injEq] at hrt
                                                      refine ⟨by rw [htyCons]; unfold genRecNames; simp; rw [htyCons] at hv; simp at hv; omega, ?_⟩
                                                      simp only [Sum.elim_inl, id_eq, htyCons, genRecNames]
                                                      rw [List.getElem_append_left (by simp; rw [htyCons] at hv; simp at hv; omega)]
                                                      cases s with
                                                      | zero => simpa [htyCons] using hrt
                                                      | succ s' => simpa [htyCons] using hrt
                                                    | inr a =>
                                                      simp only [Sum.elim_inr] at hv
                                                      simp only [recTargetName, Option.some.injEq] at hrt
                                                      refine ⟨by rw [htyCons]; unfold genRecNames; simp; omega, ?_⟩
                                                      simp only [Sum.elim_inr, htyCons, genRecNames]
                                                      rw [List.getElem_append_right (by simp)]
                                                      simpa [htyCons] using hrt
                                                  obtain ⟨h1lt, h1eq⟩ := hgenAt t₁ hv1 rn hr1
                                                  obtain ⟨h2lt, h2eq⟩ := hgenAt t₂ hv2 rn hr2
                                                  have hidxEq : Sum.elim id (types.length + ·) t₁ =
                                                      Sum.elim id (types.length + ·) t₂ := by
                                                    have hfin : (⟨_, h1lt⟩ : Fin (genRecNames types kI.auxSorts.size).length) =
                                                        ⟨_, h2lt⟩ :=
                                                      (List.nodup_iff_injective_getElem.mp hAllParts.2.2) (h1eq.trans h2eq.symm)
                                                    exact Fin.ext_iff.mp hfin
                                                  cases t₁ <;> cases t₂ <;> simp at hv1 hv2 hidxEq ⊢ <;> omega
                                                -- Assemble declarative Steps 1–7 witnesses
                                                have hAdmit1 : AdmitStep1Ind st.table stAcc.table kI types ctors recs kI.auxSorts.size := by
                                                  refine ⟨htok.noNested, htok'.noNested, first, hhead, htu, hcu, hru, hlpNd,
                                                    hty1, hct1, hrc1, hallNd, hallFresh, hclen1, hbij1, hrNd, hrecSub, ?_, ?_⟩
                                                  · intro r hr sNat hrt dep hdep
                                                    have hvalS : Sum.elim (· < types.length) (· < kI.auxSorts.size) sNat := by
                                                      cases sNat with
                                                      | inl s =>
                                                        simp only [Sum.elim_inl]
                                                        simp only [recTargetName] at hrt
                                                        by_contra hge
                                                        have : (types.map (·.name))[s]? = none := List.getElem?_eq_none (by simp; omega)
                                                        rw [this] at hrt; cases hrt
                                                      | inr a =>
                                                        simp only [Sum.elim_inr]
                                                        by_contra hge
                                                        have : kI.auxSorts[a]? = none := Array.getElem?_eq_none (by omega)
                                                        simp [KInductive.recDirectDeps, this] at hdep
                                                    have hrMemFst : r.name ∈ boundRecs.map Prod.fst := by
                                                      rw [hBRMap]; exact List.mem_map_of_mem hr
                                                    obtain ⟨p, hpMem, hpFst⟩ := List.mem_map.mp hrMemFst
                                                    have hpVal : Sum.elim (· < types.length) (· < kI.auxSorts.size) p.2 := by
                                                      have hv := (hRecsV p hpMem).2
                                                      cases h2 : p.2 with
                                                      | inl s => rw [h2] at hv; simp only [Sum.elim_inl]; omega
                                                      | inr a => rw [h2] at hv; simp only [Sum.elim_inr]; exact hv
                                                    have hpTgt : recTargetName first (types.map (·.name)) p.2 = some r.name :=
                                                      hpFst ▸ hBRTarget p hpMem
                                                    have hsEq : sNat = p.2 := hRecTargetInj hvalS hpVal hrt hpTgt
                                                    rw [hsEq] at hdep
                                                    exact hdepsOk p hpMem dep hdep
                                                  · intro rn hrn
                                                    rw [htEq]
                                                    exact insertIndBindings_get?_of_omitted st.table st.ctorOrders st.ctorNames
                                                      st.kE.size types metaOrders boundRecs omittedRecs rn hrn
                                                have hAdmit2 : AdmitStep2Formers st E kI types ctors := by
                                                  have hc2 := checkStep2CtorParams_sound hE hkE hka hdp1 hts1 hs2c
                                                  refine ⟨first, hhead, hkNlEq, firstParamExprs, firstRest, pTele', uP,
                                                    htf1, hnoOcc1, by simpa [hkParamsEq] using htr1,
                                                    by simpa [hkParamsEq] using hdp1, hts1, ?_, ?_⟩
                                                  · intro s ty hsGet
                                                    obtain ⟨_, hniRow, _, _, _, _⟩ := hRows s ty hsGet
                                                    obtain ⟨_, _, kIdxs, kty, ty₀, exp₀, _, _, _, _, hidxAt, htrTy, hdt₀, hdexp₀, _, hteq₀, _⟩ :=
                                                      hTys s ty hsGet
                                                    simp only [Nat.zero_add] at hidxAt
                                                    rw [hidxAt, Option.map_some, Option.some.injEq] at hniRow
                                                    have hcast : ∀ {nl₁ nl₂ : Nat} (heq : nl₁ = nl₂)
                                                        {kty' kexp' : KExpr} {t1 e1 : Expr ζ nl₁ 0},
                                                        KExpr.Denotes E nl₁ 0 kty' t1 →
                                                        KExpr.Denotes E nl₁ 0 kexp' e1 →
                                                        E[.nil] ⊢ t1 ≡ e1 typ →
                                                        ∃ (t2 e2 : Expr ζ nl₂ 0),
                                                          KExpr.Denotes E nl₂ 0 kty' t2 ∧
                                                          KExpr.Denotes E nl₂ 0 kexp' e2 ∧
                                                          E[.nil] ⊢ t2 ≡ e2 typ := by
                                                      intro nl₁ nl₂ heq; subst heq; intro _ _ t1 e1 h1 h2 h3; exact ⟨t1, e1, h1, h2, h3⟩
                                                    obtain ⟨ty₀', exp₀', hdt₀', hdexp₀', hteq₀'⟩ := hcast hkNlEq hdt₀ hdexp₀ hteq₀
                                                    exact ⟨kIdxs, kty, ty₀', exp₀', hidxAt, hniRow, htrTy, hdt₀', hdexp₀', hteq₀'⟩
                                                  · intro c hc
                                                    obtain ⟨cp, cr, cP, ct', pt', h1, h2, h3, h4, h5, h6⟩ := hc2 c hc
                                                    exact ⟨cp, cr, cP, ct', pt', h1, h2, h3, h4, by simpa [hkParamsEq] using h5, h6⟩
                                                have hAdmit3 : AdmitStep3Uniformity types ctors :=
                                                  ⟨first, hhead, checkStep3Uniformity_sound hs3⟩
                                                obtain ⟨rL8, hrL8, haux8, hfields8, hrec8⟩ :=
                                                  checkStep8Universes_sound hwfFt hdenFt (hstFtka.symm ▸ hkaFt) hkNlEq hs8
                                                obtain ⟨ΔP_Ft8, hΔPFt8den, hΔPFt8wf, hPrimB8, hAuxB8⟩ := hfields8
                                                have hΔPFtPair : ∃ ΔP_Ft : Ctx ζFt first.levelParams.length 0 first.numParams,
                                                    KTele.Denotes E_Ft first.levelParams.length 0 first.numParams kParams ΔP_Ft ∧
                                                    E_Ft[ΔP_Ft] ⊢ ok ∧
                                                    (∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
                                                      FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 ΔP_Ft
                                                        (peelForallsDirect bodyRepl).1.toList) ∧
                                                    (∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
                                                      FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 ΔP_Ft
                                                        (peelForallsDirect bodyRepl).1.toList) := by
                                                  have hcast : ∀ {n1 n2 : Nat} (hn : n1 = n2)
                                                      (Δ : Ctx ζFt first.levelParams.length 0 n1),
                                                      KTele.Denotes E_Ft first.levelParams.length 0 n1 kParams Δ →
                                                      E_Ft[Δ] ⊢ ok →
                                                      (∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
                                                        FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 Δ
                                                          (peelForallsDirect bodyRepl).1.toList) →
                                                      (∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
                                                        FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 Δ
                                                          (peelForallsDirect bodyRepl).1.toList) →
                                                      ∃ Δ' : Ctx ζFt first.levelParams.length 0 n2,
                                                        KTele.Denotes E_Ft first.levelParams.length 0 n2 kParams Δ' ∧
                                                        E_Ft[Δ'] ⊢ ok ∧
                                                        (∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
                                                          FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 Δ'
                                                            (peelForallsDirect bodyRepl).1.toList) ∧
                                                        (∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
                                                          FieldSortsBoundedInFTemp stFtemp E_Ft first.levelParams rL8 Δ'
                                                            (peelForallsDirect bodyRepl).1.toList) := by
                                                    rintro _ _ rfl Δ h1 h2 h3 h4; exact ⟨Δ, h1, h2, h3, h4⟩
                                                  have hszEq : kI.params.size = first.numParams := by rw [hkParamsEq]; exact hnpKParams
                                                  exact hcast hszEq ΔP_Ft8 (hkParamsEq ▸ hΔPFt8den) hΔPFt8wf hPrimB8 hAuxB8
                                                obtain ⟨ΔP_Ft, hΔPFtDen, hΔPFtWf, hPrimB_Ft, hAuxB_Ft⟩ := hΔPFtPair
                                                have hniAll : ∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
                                                    (kIndices.map Array.size)[s]? = some ty.numIndices := by
                                                  intro s ty hs
                                                  have h1 := (hRows s ty hs).2.1
                                                  rw [hkIEq] at h1
                                                  simpa [Array.getElem?_map] using h1
                                                obtain ⟨hmoSz, hAuxSz5, hPrimCls5, hAuxCls5⟩ :=
                                                  checkStep5Positivity_sound hwfFt hdenFt (hstFtka.symm ▸ hkaFt)
                                                    hnpKParams hΔPFtDen hΔPFtWf hniAll hPrimB_Ft hAuxB_Ft hs5
                                                have hCoAt : ∀ s < types.length, stAcc.ctorOrders.get? (st.kE.size, s) = metaOrders[s]? := by
                                                  intro s hs
                                                  rw [hcoEq]
                                                  exact insertIndBindings_ctorOrders_get? st.table st.ctorOrders st.ctorNames
                                                    st.kE.size types metaOrders boundRecs omittedRecs s hs hmoSz
                                                have hAdmit4 : AdmitStep4CtorShape st stAcc kI types ctors recs := by
                                                  have hs4' := checkStep4CtorShapes_sound hs4
                                                  refine ⟨first, hhead, ?_, disc, stFPrimary, stFtemp, auxKSpecs, ζF, E_F,
                                                    hdisc, by simpa [hkIEq] using hftemp,
                                                    hwfF, hdenF, hkaF, hstFsz, hstFtab, hCtorsF,
                                                    kEC, tabC, ctorFlatPos, ζC, E_C,
                                                    hpushC, hwfC, hdenC, hstFka ▸ hkaC, ?_, ?_⟩
                                                  · intro s ty hsGet cIdx cn hcn
                                                    have htyMem : ty ∈ types := by
                                                      have hlt : s < types.length := by
                                                        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsGet
                                                      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hsGet
                                                      exact hsGet ▸ List.getElem_mem hlt
                                                    obtain ⟨ctor, hcmem, hcnEq, hind, hcidx, hnp, cp, cr, htf, hnf, hhd, hlen, hpm, hocc⟩ :=
                                                      hs4' ty htyMem cIdx cn hcn
                                                    obtain ⟨_, _, _, _, _, hcnRows⟩ := hRows s ty hsGet
                                                    obtain ⟨_, cs, kc, _, hcs, hkc, _, ⟨ctor2, hfind2, hnf2⟩⟩ := hcnRows cIdx cn hcn
                                                    have hctorEq : ctor.numFields = kc.ordinary.size + kc.recursive.size := by
                                                      have hctorsNd : (ctors.map (·.name)).Nodup := by
                                                        have hsub : ∀ x ∈ types.flatMap (·.ctors), x ∈ ctors.map (·.name) := by
                                                          intro x hx
                                                          obtain ⟨ty', hty', hx'⟩ := List.mem_flatMap.mp hx
                                                          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx'
                                                          obtain ⟨c0, hc0, hnm0, _⟩ := hbij1 ty' hty' i x (by rw [List.getElem?_eq_getElem hi, heq])
                                                          exact List.mem_map.mpr ⟨c0, hc0, hnm0⟩
                                                        have hperm : (ctors.map (·.name)).length = (types.flatMap (·.ctors)).length := by
                                                          simp [hclen1]
                                                        have hcard : (types.flatMap (·.ctors)).length ≤ (ctors.map (·.name)).eraseDups.length := by
                                                          have hsub3 : ∀ x ∈ types.flatMap (·.ctors), x ∈ (ctors.map (·.name)).eraseDups :=
                                                            fun x hx => List.mem_eraseDups.mpr (hsub x hx)
                                                          have hfin : (types.flatMap (·.ctors)).toFinset ⊆ ((ctors.map (·.name)).eraseDups).toFinset :=
                                                            fun x hx => List.mem_toFinset.mpr (hsub3 x (List.mem_toFinset.mp hx))
                                                          have hc1 := Finset.card_le_card hfin
                                                          rw [List.toFinset_card_of_nodup hAllParts.2.1] at hc1
                                                          exact hc1.trans (List.toFinset_card_le _)
                                                        have hle := (eraseDupsBy_loop_len (ctors.map (·.name)) List.nil).1
                                                        have hlenEr : (ctors.map (·.name)).eraseDups.length ≤ (ctors.map (·.name)).length := by
                                                          simpa [List.eraseDups, List.eraseDupsBy] using hle
                                                        exact nodup_of_eraseDups_length (by omega)
                                                      have hmem2 := List.mem_of_find?_eq_some hfind2
                                                      have hnm2 : ctor2.name = cn :=
                                                        beq_iff_eq.mp (List.find?_some (p := fun (x : Export.Constructor) => x.name == cn) hfind2)
                                                      obtain ⟨i1, hi1, heq1⟩ := List.getElem_of_mem hcmem
                                                      obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem hmem2
                                                      have hiEq : i1 = i2 := by
                                                        have h1 : (ctors.map (·.name))[i1]'(by simp; omega) = cn := by simp [heq1, hcnEq]
                                                        have h2 : (ctors.map (·.name))[i2]'(by simp; omega) = cn := by simp [heq2, hnm2]
                                                        have hfin : (⟨i1, by simp; omega⟩ : Fin (ctors.map (·.name)).length) =
                                                            ⟨i2, by simp; omega⟩ :=
                                                          (List.nodup_iff_injective_getElem.mp hctorsNd) (h1.trans h2.symm)
                                                        exact Fin.ext_iff.mp hfin
                                                      subst hiEq
                                                      have : ctor = ctor2 := heq1.symm.trans heq2
                                                      exact this ▸ hnf2
                                                    exact ⟨ctor, hcmem, hcnEq, hind, hcidx, hnp, ⟨kc, by simp [hcs, hkc], hctorEq⟩,
                                                      cp, cr, htf, hnf, hhd, hlen, hpm, hocc⟩
                                                  · intro s ty hs cIdx cn hcn
                                                    simpa using hFlatC s ty hs cIdx cn hcn
                                                  · intro r hr
                                                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
                                                    have hlenBR : boundRecs.length = recs.length := by
                                                      have := congrArg List.length hBRMap; simpa using this
                                                    let sNat := (boundRecs[i]'(by omega)).2
                                                    have hbrFst : (boundRecs[i]'(by omega)).1 = recs[i].name := by
                                                      have h1 : (boundRecs.map Prod.fst)[i]'(by simp; omega) =
                                                          (recs.map (·.name))[i]'(by simp; omega) := by
                                                        simp [hBRMap]
                                                      simpa using h1
                                                    have hmemZip : (recs[i], sNat) ∈ recs.zip (boundRecs.map Prod.snd) := by
                                                      have hzipAt : (recs.zip (boundRecs.map Prod.snd))[i]'(by simp; omega) =
                                                          (recs[i], sNat) := by simp [sNat]
                                                      rw [← hzipAt]; exact List.getElem_mem _
                                                    obtain ⟨krtyC, expRecTyC, rtyC, expC, htrC, hexpC, hdrC, hdeC, heqC⟩ :=
                                                      hRecsC _ hmemZip
                                                    have hbrMem : (recs[i].name, sNat) ∈ boundRecs := by
                                                      have hpair : (recs[i].name, sNat) = boundRecs[i]'(by omega) := by
                                                        ext; exact hbrFst.symm; rfl
                                                      rw [hpair]; exact List.getElem_mem _
                                                    have hnotOmR : recs[i].name ∉ omittedRecs := by
                                                      intro hom
                                                      have h1 := (List.mem_filter.mp hom).2
                                                      have h2 : recs[i].name ∈ recs.map (·.name) :=
                                                        List.mem_map.mpr ⟨recs[i], List.getElem_mem hi, rfl⟩
                                                      simp [h2] at h1
                                                    have htabRec : stAcc.table.get? recs[i].name =
                                                        some (.recr st.kE.size sNat metaOrders) := by
                                                      rw [htEq]
                                                      exact insertIndBindings_get?_of_boundRec st.table st.ctorOrders st.ctorNames
                                                        st.kE.size types metaOrders boundRecs omittedRecs
                                                        recs[i].name sNat (hBRMap ▸ hrNd) hbrMem hnotOmR
                                                    exact ⟨sNat, metaOrders, krtyC, expRecTyC, rtyC, expC,
                                                      htabRec, hCoAt, htrC, hkEq.symm ▸ hexpC, hdrC, hdeC, heqC⟩
                                                have hAuxSzEq : disc.auxQueue.size = kI.auxSorts.size := by
                                                  simpa [hkIEq] using hAuxSzEq0
                                                have hAdmit5 : AdmitStep5Positivity st stAcc kI types ctors := by
                                                  refine ⟨first, hhead, disc, stFPrimary, stFtemp, auxKSpecs, ζFt, E_Ft, ΔP_Ft,
                                                    hdisc, by simpa [hkIEq] using hftemp, hwfFt, hdenFt, hkaFt, hstFtsz,
                                                    hAuxSzEq, hSpecsSz.trans hAuxSzEq,
                                                    by simpa [hkIEq] using hΔPFtDen, hΔPFtWf, ?_, ?_⟩
                                                  · intro s ty hs c cn hcn
                                                    obtain ⟨ctor, kc, restRepl, ctorRestOrig, ordLeanPos, rawRecs, earlierRec,
                                                      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
                                                      hPrimCls5 s ty hs c cn hcn
                                                    have hsLt : s < types.length := by
                                                      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs; cases hs
                                                    rw [← hCoAt s hsLt] at h10
                                                    refine ⟨ctor, kc, restRepl, ctorRestOrig, ordLeanPos, rawRecs, earlierRec,
                                                      h1, h2, by simpa [hkIEq] using h3, h4, h5, h6, h7,
                                                      by simpa [hkIEq] using h8, by simpa [hkIEq] using h9,
                                                      by simpa [hkIEq] using h10, h11, h12, h13, h14,
                                                      by simpa [hkIEq] using h15⟩
                                                  · intro a ha
                                                    have haQ : a < disc.auxQueue.size := hAuxSzEq.symm ▸ ha
                                                    obtain ⟨kaux, spec, kIa, ctorsA, sOrdersA, aRepl,
                                                      hkauxAt, hspecAt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
                                                      hAuxCls5 a haQ
                                                    obtain ⟨_, spec', _, _, _, hspecAt', hcpEq, hsortEq, _⟩ := hSpecs a haQ
                                                    rw [hspecAt, Option.some.injEq] at hspecAt'; subst hspecAt'
                                                    have hkauxEq : kaux = kI.auxSorts[a] := by
                                                      have : kI.auxSorts[a]? = some kaux := by simpa [hkIEq] using hkauxAt
                                                      rw [Array.getElem?_eq_getElem ha, Option.some.injEq] at this
                                                      exact this.symm
                                                    subst hkauxEq
                                                    refine ⟨disc.auxQueue[a], spec, kIa, ctorsA, sOrdersA, aRepl,
                                                      Array.getElem?_eq_getElem haQ, hspecAt, h1, h2, h3, h4, h5,
                                                      hcpEq, hsortEq, h6, h7, h8, h9, h10, h11, ?_⟩
                                                    simpa [hkIEq] using h12
                                                have hAdmit6 : AdmitStep6NestedDiscovery st kI types ctors := by
                                                  refine ⟨first, hhead, ?_⟩
                                                  dsimp only
                                                  refine ⟨disc, stFPrimary, stFtemp, auxKSpecs, ζF, E_F, ΔP_F,
                                                    hdisc, hAuxSzEq, hDiscCap, hDiscNd, hDiscKeys,
                                                    by simpa [hkIEq] using hftemp, hwfF, hdenF, hkaF,
                                                    by simpa [hkIEq] using hΔPFden, hΔPFwf, fun a ha => ?_⟩
                                                  obtain ⟨kIa, spec, rlsAux, hlsSz, hkIa, hspecAt, hcpEq, hsortEq,
                                                    hrlsDen, hpfSz, hpfTr, hDropped⟩ := hSpecs a ha
                                                  obtain ⟨kaux, spec', _, _, _, _, hkauxAt, hspecAt',
                                                    hcpK, hsortK, hniK, hlvK, hpmK, _⟩ := hAuxCls5 a ha
                                                  rw [hspecAt, Option.some.injEq] at hspecAt'; subst hspecAt'
                                                  exact ⟨kIa, spec, kaux, rlsAux, hlsSz, hkIa, hspecAt,
                                                    by simpa [hkIEq] using hkauxAt,
                                                    hcpK.trans hcpEq, hsortK.trans hsortEq, hlvK, hpmK, hniK,
                                                    hrlsDen, hpfSz, hpfTr, hDropped⟩
                                                have hAdmit7 : AdmitStep7KeysAndPresentation st kI types ctors :=
                                                  ⟨first, hhead, disc, hdisc, hAuxSzEq, hDiscCap, hDiscNd,
                                                    hDiscGrps, hDiscCov, hDiscDisjG, hNoOwnPref, hAcyc⟩
                                                have hAdmit8 : AdmitStep8Universes st kI types ctors recs :=
                                                  ⟨first, hhead, rL8, disc, stFPrimary, stFtemp, auxKSpecs, ζFt, E_Ft,
                                                    hrL8, haux8, hdisc, by simpa [hkIEq] using hftemp,
                                                    hwfFt, hdenFt, hkaFt, ⟨ΔP_Ft8, hΔPFt8den, hΔPFt8wf, hPrimB8, hAuxB8⟩, hrec8⟩
                                                have hAdmit9 : AdmitStep9Metadata st stAcc kI types ctors recs := by
                                                  refine ⟨first, hhead, disc, hdisc,
                                                    Prod.ext hIsRecEq.symm hIsReflEq.symm,
                                                    by simp [hkIEq, hIsRecEq],
                                                    fun s ty hs => ?_, fun c hc => ?_, fun r hr => ?_⟩
                                                  · have htyMem : ty ∈ types := by
                                                      have hlt : s < types.length := by
                                                        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs
                                                      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hs
                                                      exact hs ▸ List.getElem_mem hlt
                                                    obtain ⟨h1, h2, h3, hnn, _, _⟩ := hRows s ty hs
                                                    obtain ⟨hlpT, _, hallT, hrT, hrfT⟩ := hty1 ty htyMem
                                                    exact ⟨hlpT, hallT, h1.symm, h2, h3, hnn.symm, hrT, hrfT, htu ty htyMem⟩
                                                  · obtain ⟨hlpC, hnpC⟩ := hct1 c hc
                                                    have hnp0 : kI.params.size = first.numParams := by
                                                      have h0 : types[0]? = some first := by
                                                        cases types with | nil => cases hhead | cons f r => simpa using hhead
                                                      exact (hRows 0 first h0).1
                                                    exact ⟨hlpC, hnpC.trans hnp0.symm, hcu c hc⟩
                                                  · obtain ⟨_, _, hAllR, hNpR, hNmR, hNminR, hKR, sNat, mo, expNi, expCs, hTabR, hSpecR, hNiR, hLenR, hRulesR, _⟩ := hRecs r hr
                                                    exact ⟨hAllR, hNpR, hNmR, hNminR, hKR, hru r hr,
                                                      sNat, mo, expNi, expCs, hTabR, hSpecR, hNiR, hLenR, hRulesR⟩
                                                have hAdmit10 : AdmitStep10RecursorGen st stAcc kI metaOrders types ctors recs := by
                                                  obtain ⟨ζR0, E_R0, hwfR0, hdenR0, hkaR0, hszR0, hnlG, hrecSzG, hgenS⟩ :=
                                                    checkGenRecsInCR0_sound (stC := stC) hwfC hdenC (hstFka ▸ hkaC) hcr0
                                                  have hmatchS := checkSuppliedRecsMatchGen_sound hmatchGen
                                                  refine ⟨first, hhead, disc, stFPrimary, stFtemp, auxKSpecs,
                                                    kEC, tabC, ctorFlatPos, genPkg, stR0, ζC, ζR0, E_C, E_R0,
                                                    hdisc, by simpa [hkIEq] using hftemp, hpushC, hgen, hcr0,
                                                    hwfC, hdenC, hstFka ▸ hkaC, hwfR0, hdenR0, hstFka ▸ hkaR0,
                                                    hszR0, hnlG, hrecSzG, hgenS, fun r hr => ?_⟩
                                                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
                                                  have hbrLen : boundRecs.length = recs.length := by
                                                    have := congrArg List.length hBRMap
                                                    simp only [List.length_map] at this; exact this
                                                  let sNat := (boundRecs[i]'(by omega)).2
                                                  have hbrFst : (boundRecs[i]'(by omega)).1 = recs[i].name := by
                                                    have h1 := congrArg (fun l => l[i]?) hBRMap
                                                    simp only [List.getElem?_map,
                                                      List.getElem?_eq_getElem (by omega : i < boundRecs.length),
                                                      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h1
                                                    exact h1
                                                  have hmemZip : (recs[i], sNat) ∈ recs.zip (boundRecs.map Prod.snd) := by
                                                    have hlenZ : i < (recs.zip (boundRecs.map Prod.snd)).length := by
                                                      rw [List.length_zip, List.length_map]; omega
                                                    have hgetZ : (recs.zip (boundRecs.map Prod.snd))[i]'hlenZ = (recs[i], sNat) := by
                                                      rw [List.getElem_zip]; simp [sNat]
                                                    rw [← hgetZ]; exact List.getElem_mem hlenZ
                                                  have hbrMem : (recs[i].name, sNat) ∈ boundRecs := by
                                                    have hpair : (recs[i].name, sNat) = boundRecs[i]'(by omega) := by
                                                      ext; exact hbrFst.symm; rfl
                                                    rw [hpair]; exact List.getElem_mem _
                                                  have hnotOmR : recs[i].name ∉ omittedRecs := by
                                                    intro hom
                                                    have h1 := (List.mem_filter.mp hom).2
                                                    have h2 : recs[i].name ∈ recs.map (·.name) :=
                                                      List.mem_map.mpr ⟨recs[i], List.getElem_mem hi, rfl⟩
                                                    simp [h2] at h1
                                                  have htabRec : stAcc.table.get? recs[i].name =
                                                      some (.recr st.kE.size sNat metaOrders) := by
                                                    rw [htEq]
                                                    exact insertIndBindings_get?_of_boundRec st.table st.ctorOrders st.ctorNames
                                                      st.kE.size types metaOrders boundRecs omittedRecs
                                                      recs[i].name sNat (hBRMap ▸ hrNd) hbrMem hnotOmR
                                                  obtain ⟨genRec, hgrAt, hnmG, hnlG', htyG, hrLenG, hrulesG⟩ :=
                                                    hmatchS (recs[i], sNat) hmemZip
                                                  exact ⟨sNat, metaOrders, genRec, htabRec, hgrAt, hnmG, hnlG', htyG, hrLenG, hrulesG⟩
                                                have hAdmit13 : AdmitStep13ReservedBuiltins kI.auxSorts.size (.«inductive» types ctors recs) :=
                                                  checkReservedDecl_sound (numNested := kI.auxSorts.size) hres hresRec
                                                have ⟨hindSrcEq, hctorNamesEq, hdefBodiesEq⟩ :=
                                                  updateIndAccelMetaList_indSources_ctorNames stMid st.kE.size 0 types
                                                refine ⟨_, E.snoc entry, .step .refl, hwf',
                                                  hdenAcc,
                                                  hkEq.symm ▸ hadm' hadm,
                                                  hka', htok', hacc',
                                                  ⟨kI, metaOrders, boundRecs,
                                                    hAdmit1, hAdmit2, hAdmit3, hAdmit4, hAdmit5, hAdmit6, hAdmit7,
                                                    hAdmit8, hAdmit9, hAdmit10, hAdmit13,
                                                    hkEq.trans hpush,
                                                    htEq,
                                                    hcoEq,
                                                    hctorNamesEq,
                                                    by
                                                      rw [hindSrcEq]
                                                      cases types with
                                                      | nil => cases hhead
                                                      | cons f r => simp at hhead; subst hhead; rfl,
                                                    hdefBodiesEq,
                                                    hIdxSz, hCtorSz, hBRMap, hRecLen,
                                                    fun s ty hs => by
                                                      obtain ⟨h1, h2, h3, hnn, h4, h5⟩ := hRows s ty hs
                                                      exact ⟨h1, h2, h3, hnn, by rwa [htEq], fun c cn hcn => by
                                                        obtain ⟨mo, _, _, hm, _, _, _, ⟨_, hfind, _⟩⟩ := h5 c cn hcn
                                                        exact ⟨mo, by rwa [htEq], by simp [hfind]⟩⟩,
                                                    fun s ty hs => by
                                                      obtain ⟨_, _, _, kty, ty₀, _, u₀, e', ty', u, _, htr, hdt₀, _, hts₀, _, hde, hdt, hts, het⟩ :=
                                                        hTys s ty hs
                                                      exact ⟨kty, ty₀, u₀, e', ty', u, htr, hdt₀, hts₀,
                                                        by simpa using hde, hdt, hts, het⟩,
                                                    fun ctor hctor => by
                                                      obtain ⟨_, ⟨s, c, mo, h2⟩, h3⟩ := hCtors ctor hctor
                                                      have htyCons2 : ∃ r, types = first :: r := by
                                                        cases types with | nil => cases hhead | cons f r => simp at hhead; subst hhead; exact ⟨r, rfl⟩
                                                      obtain ⟨rT, hrT⟩ := htyCons2
                                                      exact ⟨⟨s, c, mo, by rwa [htEq]⟩, by simpa [stTypes, stMid, full, omittedRecs, hrT, hpush] using h3⟩,
                                                    fun r hr => by
                                                      obtain ⟨_, h1, h2, h3, h4, h5, h6, hrest⟩ := hRecs r hr
                                                      exact ⟨h1, h2, h3, h4, h5, h6, by simpa [stTypesCtors, stTypesCtors0, hpush] using hrest⟩⟩,
                                                  fun _ => .step .refl hnoAx⟩
                                              | _ => cases hmatch

/-- Step-by-step certification witness for a raw `Export.Decl` stream, indexed by both the
starting environment `E₀` and final environment `E₁`. Each `cons` records the actual
`stepRawDecl`, intermediate `EnvWF` / `KEnv.Denotes` / `TableOK` / `AccelTableOK`, and
`RawDeclCertified`. -/
inductive RawStreamCertified :
    RawState → RawState → List Export.Decl → {ζ₀ ζ₁ : Sigs} → Env ζ₀ → Env ζ₁ → Prop where
  | nil {ζ : Sigs} {E : Env ζ} {st : RawState}
      (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E)
      (htok : TableOK st.table st.kE) (hacc : AccelTableOK st.table st.ka) :
    RawStreamCertified st st List.nil E E
  | cons {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
      {st₀ st₁ st₂ : RawState} {d : Export.Decl} {ds : List Export.Decl}
      (hstep : stepRawDecl st₀ d = .ok st₁)
      (pre₁ : E₀.as ⟶ E₁.as) (pre₂ : E₁.as ⟶ E₂.as)
      (hE₁ : EnvWF E₁) (hkE₁ : KEnv.Denotes st₁.kE E₁)
      (htok₁ : TableOK st₁.table st₁.kE) (hacc₁ : AccelTableOK st₁.table st₁.ka)
      (hcert : RawDeclCertified st₀ st₁ d E₀ E₁)
      (hrest : RawStreamCertified st₁ st₂ ds E₁ E₂) :
    RawStreamCertified st₀ st₂ (d :: ds) E₀ E₂

/-- Monotonicity of `kE` and `table` along any certified raw declaration stream. -/
theorem RawStreamCertified.mono {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {st₀ st₁ : RawState} {ds : List Export.Decl}
    (h : RawStreamCertified st₀ st₁ ds E₀ E₁) :
    (∀ (pos : Nat) (e : KEntry), st₀.kE[pos]? = some e → st₁.kE[pos]? = some e) ∧
    (∀ (nm : Name) (b : KBinding), st₀.table.get? nm = some b → st₁.table.get? nm = some b) := by
  induction h with
  | nil => exact ⟨fun _ _ hp => hp, fun _ _ hg => hg⟩
  | cons _ _ _ _ _ _ _ hcert _ ih =>
    have ⟨hk1, ht1⟩ := hcert.mono
    exact ⟨fun p e hp => ih.1 p e (hk1 p e hp), fun nm b hb => ih.2 nm b (ht1 nm b hb)⟩

private theorem forallEnv_trans {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {p₁ : Env.Prefix E₀ E₁} {p₂ : Env.Prefix E₁ E₂}
    (h₁ : Env.Prefix.ForallEnv p p₁) (h₂ : Env.Prefix.ForallEnv p p₂) :
    Env.Prefix.ForallEnv p (p₁.trans p₂) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hx ih => exact .step (ih h₁) hx

/-- Stream soundness from any valid `RawState`: extends `E₀` to a well-formed,
`KEnvAdmissible` logical environment `E₁`, preserves `KAccel.Valid`, `TableOK`, and
`AccelTableOK`, produces the linked `RawStreamCertified` trace, and characterizes exact
axiom provenance. -/
theorem checkRawDeclsFrom_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st₀ st₁ : RawState}
    {ds : List Export.Decl}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st₀.kE E₀)
    (hadm₀ : KEnvAdmissible st₀.kE E₀) (hka₀ : st₀.ka.Valid E₀)
    (htok₀ : TableOK st₀.table st₀.kE) (hacc₀ : AccelTableOK st₀.table st₀.ka)
    (h : checkRawDeclsFrom st₀ ds = .ok st₁) :
    ∃ (ζ₁ : Sigs) (E₁ : Env ζ₁) (pre : E₀.as ⟶ E₁.as),
      EnvWF E₁ ∧
      KEnv.Denotes st₁.kE E₁ ∧
      KEnvAdmissible st₁.kE E₁ ∧
      st₁.ka.Valid E₁ ∧
      TableOK st₁.table st₁.kE ∧
      AccelTableOK st₁.table st₁.ka ∧
      (ds.all (fun d => !isRawAxiom d) = true → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) ∧
      (∀ c isUnsafe, Export.Decl.axiom c isUnsafe ∈ ds →
        isUnsafe = false ∧
        ∃ (pos : Nat) (kty : KExpr) (η : Head ζ₁ (.const .axiom c.levelParams.length)),
          st₁.table.get? c.name = some (.const pos c.levelParams.length) ∧
          st₁.kE[pos]? = some (.axiom c.levelParams.length kty) ∧
          ζ₁.lookup pos = some ⟨.const .axiom c.levelParams.length, η⟩ ∧
          KExpr.Denotes E₁ c.levelParams.length 0 kty (E₁.get η).constType) ∧
      (∀ (pos nlevels : Nat) (η : Head ζ₁ (.const .axiom nlevels)),
        st₀.kE.size ≤ pos →
        ζ₁.lookup pos = some ⟨.const .axiom nlevels, η⟩ →
        ∃ (c : Export.ConstantDecl) (kty : KExpr),
          Export.Decl.axiom c false ∈ ds ∧
          c.levelParams.length = nlevels ∧
          st₁.table.get? c.name = some (.const pos nlevels) ∧
          st₁.kE[pos]? = some (.axiom nlevels kty) ∧
          KExpr.Denotes E₁ nlevels 0 kty (E₁.get η).constType) ∧
      RawStreamCertified st₀ st₁ ds E₀ E₁ := by
  induction ds generalizing ζ₀ E₀ st₀ with
  | nil =>
    simp only [checkRawDeclsFrom, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨ζ₀, E₀, .refl, hE₀, hkE₀, hadm₀, hka₀, htok₀, hacc₀, fun _ => .refl,
      (fun _ _ hm => by cases hm), ?_, RawStreamCertified.nil hE₀ hkE₀ htok₀ hacc₀⟩
    intro pos nlevels η hge hlu
    have hlt := sigs_lookup_lt hlu
    rw [← hkE₀.size] at hlt
    omega
  | cons d ds ih =>
    simp only [checkRawDeclsFrom, Bind.bind, Except.bind] at h
    cases hd : stepRawDecl st₀ d with
    | error _ => rw [hd] at h; cases h
    | «ok» stMid =>
      rw [hd] at h; dsimp only at h
      obtain ⟨ζMid, EMid, pre₁, hEMid, hkMid, hadmMid, hkaMid, htokMid, haccMid, hcert, hnoAx₁⟩ :=
        stepRawDecl_sound hE₀ hkE₀ hadm₀ hka₀ htok₀ hacc₀ hd
      obtain ⟨ζ₁, E₁, pre₂, hE₁, hk₁, hadm₁, hka₁, htok₁, hacc₁, hnoAx₂, hAxFwd, hAxBwd, hrest⟩ :=
        ih hEMid hkMid hadmMid hkaMid htokMid haccMid h
      have ⟨hkMono, htMono⟩ := hrest.mono
      refine ⟨ζ₁, E₁, pre₁.trans pre₂, hE₁, hk₁, hadm₁, hka₁, htok₁, hacc₁, ?_, ?_, ?_,
        .cons hd pre₁ pre₂ hEMid hkMid htokMid haccMid hcert hrest⟩
      · intro hall
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
        exact forallEnv_trans (hnoAx₁ hall.1) (hnoAx₂ hall.2)
      · intro c isUnsafe hmem
        cases hmem with
        | head =>
          obtain ⟨⟨_, rfl, _⟩, _, htabMid, _, _, _, kty, _, _, _, _, _, hpush⟩ := hcert
          have hgetMid : stMid.kE[st₀.kE.size]? = some (.axiom c.levelParams.length kty) := by
            rw [hpush, Array.getElem?_push_size]
          have hgetFinal := hkMono st₀.kE.size _ hgetMid
          have htabMidGet : stMid.table.get? c.name = some (.const st₀.kE.size c.levelParams.length) := by
            rw [htabMid]; exact hashMap_get?_insert_self _ _ _
          have htabFinal := htMono c.name _ htabMidGet
          have hlt : st₀.kE.size < st₁.kE.size := by
            by_contra hge
            simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetFinal
          have hent := hk₁.entries st₀.kE.size hlt
          have hEqGet : st₁.kE[st₀.kE.size]'hlt = .axiom c.levelParams.length kty := by
            have := Array.getElem?_eq_getElem hlt; rw [hgetFinal] at this; exact (Option.some.inj this).symm
          rw [hEqGet] at hent
          cases hent with
          | «axiom» hlu hdt =>
            exact ⟨rfl, st₀.kE.size, kty, _, htabFinal, hgetFinal, hlu, hdt⟩
        | tail _ hmem' => exact hAxFwd c isUnsafe hmem'
      · intro pos nlevels η hge hlu
        by_cases hgeMid : stMid.kE.size ≤ pos
        · obtain ⟨c, kty, hm, hnl, htab, hkget, hdt⟩ := hAxBwd pos nlevels η hgeMid hlu
          exact ⟨c, kty, List.mem_cons_of_mem d hm, hnl, htab, hkget, hdt⟩
        · have hltMid : pos < stMid.kE.size := Nat.lt_of_not_le hgeMid
          have hltFinal : pos < st₁.kE.size := by
            have := sigs_lookup_lt hlu; rwa [← hk₁.size] at this
          have hgetFinalEq : st₁.kE[pos]? = stMid.kE[pos]? := by
            have hmid := Array.getElem?_eq_getElem hltMid
            rw [hkMono pos (stMid.kE[pos]'hltMid) hmid, hmid]
          have hentFinal := hk₁.entries pos hltFinal
          have hAxEntry : ∃ kty, stMid.kE[pos]? = some (.axiom nlevels kty) ∧
              KExpr.Denotes E₁ nlevels 0 kty (E₁.get η).constType := by
            cases hke : st₁.kE[pos]'hltFinal with
            | «axiom» nl kty =>
              rw [hke] at hentFinal
              cases hentFinal with | «axiom» hlu' hdt =>
              rw [hlu] at hlu'
              have hpair := Option.some.inj hlu'
              cases hpair
              have hq : st₁.kE[pos]? = some (.axiom nlevels kty) := by
                rw [Array.getElem?_eq_getElem hltFinal, hke]
              exact ⟨kty, hgetFinalEq.symm.trans hq, hdt⟩
            | «theorem» _ _ =>
              rw [hke] at hentFinal; cases hentFinal with | «theorem» hlu' _ _ =>
              rw [hlu] at hlu'; cases Option.some.inj hlu'
            | «opaque» _ _ =>
              rw [hke] at hentFinal; cases hentFinal with | «opaque» hlu' _ =>
              rw [hlu] at hlu'; cases Option.some.inj hlu'
            | «def» _ _ _ _ =>
              rw [hke] at hentFinal; cases hentFinal with | «def» hlu' _ _ =>
              rw [hlu] at hlu'; cases Option.some.inj hlu'
            | «inductive» _ =>
              rw [hke] at hentFinal; cases hentFinal with | «inductive» hlu' _ =>
              rw [hlu] at hlu'; cases Option.some.inj hlu'
            | quot _ =>
              rw [hke] at hentFinal; cases hentFinal with | quot hlu' =>
              rw [hlu] at hlu'; cases Option.some.inj hlu'
          obtain ⟨kty, hmidAx, hdtFinal⟩ := hAxEntry
          cases d with
          | «axiom» c isUnsafe =>
            obtain ⟨⟨_, rfl, _⟩, _, htabMid, _, _, _, kty0, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq
            rw [hpush, Array.getElem?_push_size, Option.some.injEq] at hmidAx
            cases hmidAx
            have htabMidGet : stMid.table.get? c.name = some (.const st₀.kE.size c.levelParams.length) := by
              rw [htabMid]; exact hashMap_get?_insert_self _ _ _
            exact ⟨c, kty, List.mem_cons_self, rfl, htMono c.name _ htabMidGet,
              hkMono st₀.kE.size _ (by rw [hpush, Array.getElem?_push_size]), hdtFinal⟩
          | «def» c value safety hints =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | «theorem» c value =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | «opaque» c value isUnsafe =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | quot c kind =>
            obtain ⟨_, _, _, _, _, _, _, qpos, hq, _⟩ := hcert
            cases kind with
            | type =>
              obtain ⟨_, eqPos, _, hpush⟩ := hq
              have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
              subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
            | ctor =>
              obtain ⟨_, hkeq⟩ := hq
              rw [hkeq] at hltMid; omega
            | lift | ind =>
              obtain ⟨_, _, hkeq⟩ := hq
              rw [hkeq] at hltMid; omega
          | «inductive» types ctors recs =>
            obtain ⟨kI, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush, _⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx

/-- Headline raw-stream soundness from the initial internal-`PUnit` state: every raw
`Export.Decl` stream accepted by `checkRawDecls fuel ds = .ok st` produces a well-formed,
`KEnvAdmissible` logical environment `E` extending `punitEnv`, with valid acceleration table
`st.ka.Valid E`, `TableOK st.table st.kE`, `AccelTableOK st.table st.ka`, exact bidirectional
axiom correspondence between `ds` and `E`, and a linked step-by-step `RawStreamCertified` trace. -/
theorem checkRawDecls_sound {fuel : Nat} {ds : List Export.Decl} {st : RawState}
    (h : checkRawDecls fuel ds = .ok st) :
    ∃ (ζ : Sigs) (E : Env ζ) (pre : punitEnv.as ⟶ E.as),
      EnvWF E ∧
      KEnv.Denotes st.kE E ∧
      KEnvAdmissible st.kE E ∧
      st.ka.Valid E ∧
      TableOK st.table st.kE ∧
      AccelTableOK st.table st.ka ∧
      (ds.all (fun d => !isRawAxiom d) = true → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) ∧
      (∀ c isUnsafe, Export.Decl.axiom c isUnsafe ∈ ds →
        isUnsafe = false ∧
        ∃ (pos : Nat) (kty : KExpr) (η : Head ζ (.const .axiom c.levelParams.length)),
          st.table.get? c.name = some (.const pos c.levelParams.length) ∧
          st.kE[pos]? = some (.axiom c.levelParams.length kty) ∧
          ζ.lookup pos = some ⟨.const .axiom c.levelParams.length, η⟩ ∧
          KExpr.Denotes E c.levelParams.length 0 kty (E.get η).constType) ∧
      (∀ (pos nlevels : Nat) (η : Head ζ (.const .axiom nlevels)),
        ζ.lookup pos = some ⟨.const .axiom nlevels, η⟩ →
        ∃ (c : Export.ConstantDecl) (kty : KExpr),
          Export.Decl.axiom c false ∈ ds ∧
          c.levelParams.length = nlevels ∧
          st.table.get? c.name = some (.const pos nlevels) ∧
          st.kE[pos]? = some (.axiom nlevels kty) ∧
          KExpr.Denotes E nlevels 0 kty (E.get η).constType) ∧
      RawStreamCertified (RawState.initial fuel) st ds punitEnv E := by
  obtain ⟨ζ, E, pre, hE, hkE, hadm, hka, htok, hacc, hnoAx, hFwd, hBwd, hcert⟩ :=
    checkRawDeclsFrom_sound punitEnv_wf (punitEnv_kEnv_denotes fuel)
      (punitEnv_admissible fuel) (punitEnv_ka_valid fuel) (punitEnv_tableOK fuel)
      (punitEnv_accelTableOK fuel) h
  refine ⟨ζ, E, pre, hE, hkE, hadm, hka, htok, hacc, hnoAx, hFwd, ?_, hcert⟩
  intro pos nlevels η hlu
  have hpos1 : (RawState.initial fuel).kE.size ≤ pos := by
    by_contra hlt
    have hpos0 : pos = 0 := by simp [RawState.initial] at hlt; omega
    subst hpos0
    have hget0 := hcert.mono.1 0 (.inductive kPUnitBlock) (by simp [RawState.initial])
    have hlt0 : 0 < st.kE.size := by
      by_contra hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget0
    have hent := hkE.entries 0 hlt0
    have hEq0 : st.kE[0]'hlt0 = .inductive kPUnitBlock := by
      have := Array.getElem?_eq_getElem hlt0; rw [hget0] at this; exact (Option.some.inj this).symm
    rw [hEq0] at hent
    cases hent with | «inductive» hlu0 _ =>
    rw [hlu] at hlu0; cases Option.some.inj hlu0
  exact hBwd pos nlevels η hpos1 hlu

/-! ### Part 6: Polymorphic Streaming Runner (`checkRawStreamRun`) and CLI Driver (`checkRawStream`) -/

/-- Polymorphic `ForIn` streaming loop shared between the CLI driver `checkRawStream` and the
list-based equivalence theorem `checkRawStreamRun_eq_checkRawDecls`. -/
def checkRawStreamRunFrom {m : Type → Type} {σ : Type} [Monad m] [ForIn m σ Export.Declaration]
    (runStep : Export.Declaration → (Unit → Except Failure RawState) → m RawState)
    (st₀ : RawState) (ds : σ) : m RawState := do
  let mut st := st₀
  for d in ds do
    st ← runStep d (fun () => stepRawDecl st d.decl)
  pure st

def checkRawStreamRun {m : Type → Type} {σ : Type} [Monad m] [ForIn m σ Export.Declaration]
    (runStep : Export.Declaration → (Unit → Except Failure RawState) → m RawState)
    (fuel : Nat) (ds : σ) : m RawState :=
  checkRawStreamRunFrom runStep (RawState.initial fuel) ds

theorem checkRawStreamRunFrom_eq_checkRawDeclsFrom (st₀ : RawState) (ds : List Export.Declaration) :
    checkRawStreamRunFrom (m := Except Failure) (fun _ thunk => thunk ()) st₀ ds =
      checkRawDeclsFrom st₀ (ds.map (·.decl)) := by
  induction ds generalizing st₀ with
  | nil => rfl
  | cons d rest ih =>
    unfold checkRawStreamRunFrom
    simp only [forIn, List.forIn'_cons, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.map_cons, checkRawDeclsFrom]
    cases hs : stepRawDecl st₀ d.decl with
    | error f => rfl
    | «ok» st' => exact ih st'

/-- Exact agreement between the streaming driver's loop `checkRawStreamRun` and the proved
list checker `checkRawDecls`. -/
theorem checkRawStreamRun_eq_checkRawDecls (fuel : Nat) (ds : List Export.Declaration) :
    checkRawStreamRun (m := Except Failure) (fun _ thunk => thunk ()) fuel ds =
      checkRawDecls fuel (ds.map (·.decl)) :=
  checkRawStreamRunFrom_eq_checkRawDeclsFrom (RawState.initial fuel) ds

/-- Headline soundness theorem directly for the streaming driver's loop `checkRawStreamRun`. -/
theorem checkRawStreamRun_sound {fuel : Nat} {ds : List Export.Declaration} {st : RawState}
    (h : checkRawStreamRun (m := Except Failure) (fun _ thunk => thunk ()) fuel ds = .ok st) :
    let rawDecls := ds.map (·.decl)
    ∃ (ζ : Sigs) (E : Env ζ) (pre : punitEnv.as ⟶ E.as),
      EnvWF E ∧
      KEnv.Denotes st.kE E ∧
      KEnvAdmissible st.kE E ∧
      st.ka.Valid E ∧
      TableOK st.table st.kE ∧
      AccelTableOK st.table st.ka ∧
      (rawDecls.all (fun d => !isRawAxiom d) = true → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) ∧
      (∀ c isUnsafe, Export.Decl.axiom c isUnsafe ∈ rawDecls →
        isUnsafe = false ∧
        ∃ (pos : Nat) (kty : KExpr) (η : Head ζ (.const .axiom c.levelParams.length)),
          st.table.get? c.name = some (.const pos c.levelParams.length) ∧
          st.kE[pos]? = some (.axiom c.levelParams.length kty) ∧
          ζ.lookup pos = some ⟨.const .axiom c.levelParams.length, η⟩ ∧
          KExpr.Denotes E c.levelParams.length 0 kty (E.get η).constType) ∧
      (∀ (pos nlevels : Nat) (η : Head ζ (.const .axiom nlevels)),
        ζ.lookup pos = some ⟨.const .axiom nlevels, η⟩ →
        ∃ (c : Export.ConstantDecl) (kty : KExpr),
          Export.Decl.axiom c false ∈ rawDecls ∧
          c.levelParams.length = nlevels ∧
          st.table.get? c.name = some (.const pos nlevels) ∧
          st.kE[pos]? = some (.axiom nlevels kty) ∧
          KExpr.Denotes E nlevels 0 kty (E.get η).constType) ∧
      RawStreamCertified (RawState.initial fuel) st rawDecls punitEnv E := by
  rw [checkRawStreamRun_eq_checkRawDecls] at h
  exact checkRawDecls_sound h

/-- Verified CLI streaming entry point (`metalean value <input>`): runs the exact proved
`checkRawStreamRun` loop over `Export.Declarations`, wrapping each step only with timing and
verbose logging. -/
def checkRawStream (fuel : Nat) (ds : Export.Declarations) : Export.DriverM Unit := do
  let _ ← checkRawStreamRun (fun d thunk => do
    let start ← IO.monoNanosNow
    let st' ← d.check (.ofExcept (thunk ()))
    ds.log d start
    pure st') fuel ds

end Metalean.Checker.Value
