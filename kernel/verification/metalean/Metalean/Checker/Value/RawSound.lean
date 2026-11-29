/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Admission
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Checker.Value.CheckSound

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

/-- Every name bound in `table` resolves to a valid entry of the stated kind in `kE`. -/
def TableOK (table : Std.HashMap Name KBinding) (kE : KEnv) : Prop :=
  ∀ nm b, table.get? nm = some b → b.Valid kE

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

theorem TableOK.push {t : Std.HashMap Name KBinding} {kE : KEnv} {ke : KEntry}
    (ht : TableOK t kE) : TableOK t (kE.push ke) :=
  fun nm b h => (ht nm b h).push

theorem TableOK.insert {t : Std.HashMap Name KBinding} {kE : KEnv} {nm : Name} {b : KBinding}
    (ht : TableOK t kE) (hb : b.Valid kE) : TableOK (t.insert nm b) kE := by
  intro nm' b' hget
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hget
  by_cases heq : (nm == nm') = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
    exact hget ▸ hb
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
  have hv := htok nm (.const pos nl) hget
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

private theorem insertIndBindings_get?_of_not_mem
    (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat)) (nm : Name)
    (hnot : nm ∉ collectIndNames types boundRecs) :
    (insertIndBindings table ctorOrders ctorNames pos types metaOrders boundRecs).1.get? nm =
      table.get? nm := by
  rw [mem_collectIndNames] at hnot
  push Not at hnot
  obtain ⟨hnotTys, hnotRecs⟩ := hnot
  unfold insertIndBindings
  dsimp only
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
        (ctors.find? (·.name == cn)).isSome = true := by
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
            split at h; swap; · cases h
            rename_i hfind
            intro i cn₀ hi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              rw [Nat.add_zero]
              exact ⟨mo, cs, kc, hget, rfl, hkc, hord, hfind⟩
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
          (ctors.find? (·.name == cn)).isSome = true) := by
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
      ty.isReflexive = first.isReflexive ∧
      exprHasRootName "_nested" ty.type = false) ∧
    (∀ c ∈ ctors,
      c.levelParams = lps ∧
      c.numParams = first.numParams ∧
      exprHasRootName "_nested" c.type = false) ∧
    (∀ r ∈ recs,
      r.levelParams.Nodup ∧
      exprHasRootName "_nested" r.type = false ∧
      ∀ rule ∈ r.rules, exprHasRootName "_nested" rule.rhs = false) ∧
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
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
          exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        · intro c hc
          have h1 := List.all_eq_true.mp hcts c hc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
          exact ⟨h1.1.1, h1.1.2, h1.2⟩
        · intro r hr
          have h1 := List.all_eq_true.mp hrcs r hr
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h1
          exact ⟨nodup_of_eraseDups_length h1.1.1, h1.1.2, fun rule hrule => h1.2 rule hrule⟩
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

theorem checkStep1IndPost_sound {table : Std.HashMap Name KBinding}
    {types : List Export.InductiveType} {recs : List Export.Recursor} {numNested : Nat}
    (h : checkStep1IndPost table types recs numNested = .ok ()) :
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
      ∀ rule ∈ r.rules, mentionsAnyName omittedRecNames rule.rhs = false) := by
  unfold checkStep1IndPost at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
  cases hfr : checkFreshNames table (allIndBlockNames types numNested) with
  | error _ => rw [hfr] at h; cases h
  | «ok» _ =>
    rw [hfr] at h; dsimp only at h
    split at h; swap; · cases h
    rename_i hnamesOk
    split at h; swap; · cases h
    rename_i hrecsOk
    refine ⟨checkFreshNames_nodup hfr, fun nm hnm => ?_, fun r hr => ?_⟩
    · have h1 := List.all_eq_true.mp hnamesOk nm hnm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact ⟨checkFreshNames_sound hfr nm hnm, h1.1, h1.2⟩
    · have h1 := List.all_eq_true.mp hrecsOk r hr
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
        Bool.not_eq_true', List.all_eq_true] at h1
      exact ⟨h1.1.1, h1.1.2, fun rule hrule => h1.2 rule hrule⟩

theorem extractFirstParams_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st : RawState}
    {first : Export.InductiveType} {kParams : Array KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (h : extractFirstParams st first = .ok kParams) :
    ∃ (firstParamExprs : Array Export.Expr) (firstRest : Export.Expr)
      (pTele' : Expr ζ₀ first.levelParams.length 0) (uP : Level first.levelParams.length),
      takeForallsDirect? first.numParams first.type = some (firstParamExprs, firstRest) ∧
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
    cases htr : translateParamsInE st first.levelParams (some (KGadgets.detect st.table st.kE)) 0
        firstParamExprs.toList with
    | error _ => rw [htr] at h; cases h
    | «ok» kParamsList =>
      rw [htr] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcl
      injection h with hkEq; subst hkEq
      obtain ⟨pTele', uP, hdp, hts⟩ := checkKClosedType_sound hE₀ hkE₀ hka₀ hcl
      exact ⟨firstParamExprs, firstRest, pTele', uP, rfl, by simpa using htr, hdp, hts⟩

theorem checkStep2CtorParams_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st : RawState}
    {lps : List Name} {nparams : Nat} {kParams : Array KExpr}
    {pTele' : Expr ζ₀ lps.length 0} {uP : Level lps.length}
    {ctors : List Export.Constructor}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st.kE E₀) (hka₀ : st.ka.Valid E₀)
    (hdp : KExpr.Denotes E₀ lps.length 0 (kPiTele kParams (.sort .zero)) pTele')
    (hts : E₀[.nil] ⊢ pTele' : .sort uP)
    (h : checkStep2CtorParams st lps nparams kParams ctors = .ok ()) :
    ∀ c ∈ ctors,
      ∃ (cParamExprs : Array Export.Expr) (cRest : Export.Expr)
        (cParams : Array KExpr) (cTele' pTeleC' : Expr ζ₀ lps.length 0),
        takeForallsDirect? nparams c.type = some (cParamExprs, cRest) ∧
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
      cases htr : translateParamsInE st lps none 0 cParamExprs.toList with
      | error _ => rw [htr] at h; cases h
      | «ok» cParamsList =>
        rw [htr] at h; dsimp only at h
        by_cases hne : (cParamsList.toArray != kParams) = true
        · simp only [hne, ↓reduceIte] at h
          split at h; swap; · cases h
          rename_i hteq
          intro c hc
          cases hc with
          | head =>
            obtain ⟨cTele', pTeleC', hdc, hdpC, htyEq⟩ := checkKTypeEq_sound hE₀ hkE₀ hka₀ hteq
            exact ⟨cParamExprs, cRest, cParamsList.toArray, cTele', pTeleC',
              htf, by simpa using htr, hdc, hdpC, htyEq⟩
          | tail _ hc' => exact ih h c hc'
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          have heq : cParamsList.toArray = kParams := by
            simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
          intro c hc
          cases hc with
          | head =>
            exact ⟨cParamExprs, cRest, kParams, pTele', pTele',
              htf, by simpa [← heq] using htr, hdp, hdp, TypeEq.ofDefEq hts⟩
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
          (ctors.find? (·.name == cn)).isSome = true)) ∧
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
              cases hck : checkKTermTypeStore st'.fuel st'.kE st'.ka kI.nlevels
                  (.head (.ind pos s₀ (FLevel.params kI.nlevels))) kty (Store.staged pos) with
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
                    checkKTermTypeStore_sound hE hkE hka (StoreInv.staged E _ pos) hck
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
                cases hck : checkKTermTypeStore st'.fuel st'.kE st'.ka nlevels kcTerm kcty (Store.staged pos) with
                | false => simp [hck] at h
                | true =>
                  simp only [hck, ↓reduceIte] at h
                  intro c0 hmem
                  cases hmem with
                  | head =>
                    obtain ⟨e', ty', u, hde, hdt, hts, het⟩ :=
                      checkKTermTypeStore_sound hE hkE hka (StoreInv.staged E _ pos) hck
                    exact ⟨beq_iff_eq.mp hnl, ⟨s, c, mo, hget⟩,
                      kcty, kcTerm, e', ty', u, htr1, htr2, hde, hdt, hts, het⟩
                  | tail _ hmem' => exact ih h c0 hmem'
        | _ => rw [hget] at h; simp at h

theorem checkIndRecRulesPost_sound {ζ : Sigs} {E : Env ζ} {st' : RawState}
    {pos : Nat} {kI : KInductive} {expectedNl : Nat} {outerTys : Array KExpr}
    {outerRes : Array KExpr} {sNat : Sum Nat Nat}
    {fls : Array FLevel} {fl : FLevel} {metaOrders : Array (Array (Array Nat))}
    {krTerm : KExpr} {recLps : List Name} {expectedCtors : Array (Name × Nat)}
    {c₀ : Nat} {stStore : Store} {rules : List Export.RecursorRule}
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (houter : buildPermRecrOuterTys st'.kE st'.ctorOrders kI expectedNl pos sNat fls fl metaOrders =
      .ok (outerTys, outerRes))
    (hsStore : StoreInv E expectedNl stStore)
    (h : checkIndRecRulesPost st' kI expectedNl outerTys sNat fls metaOrders krTerm
      recLps expectedCtors c₀ stStore rules = .ok ()) :
    c₀ + rules.length = expectedCtors.size ∧
    ∀ (i : Nat) (rule : Export.RecursorRule), rules[i]? = some rule →
      ∃ expCtor expNfields,
        expectedCtors[c₀ + i]? = some (expCtor, expNfields) ∧
        rule.ctor = expCtor ∧
        rule.nfields = expNfields ∧
        ∃ (krhs expRhs : KExpr) (e₁' e₂' ty' : Expr ζ expectedNl 0),
          translateExportExpr st' recLps List.nil false none 0 rule.rhs = .ok krhs ∧
          buildExpectedRecRuleRhs st' pos kI expectedNl sNat (c₀ + i) fls fl metaOrders
            krTerm recLps expCtor = .ok expRhs ∧
          KExpr.Denotes E expectedNl 0 krhs e₁' ∧
          KExpr.Denotes E expectedNl 0 expRhs e₂' ∧
          E[.nil] ⊢ e₁' : ty' ∧
          E[.nil] ⊢ e₂' : ty' ∧
          E[.nil] ⊢ e₁' ≡ e₂' : ty' := by
  induction rules generalizing c₀ stStore with
  | nil =>
    unfold checkIndRecRulesPost at h
    simp only [Pure.pure, Except.pure, throw_eq_error] at h
    split at h; swap; · cases h
    rename_i hlen
    exact ⟨by simpa using beq_iff_eq.mp hlen, fun _ _ hi => by cases hi⟩
  | cons rule rest ih =>
    unfold checkIndRecRulesPost at h
    simp only [Bind.bind, Except.bind, throw_eq_error] at h
    cases hexp : expectedCtors[c₀]? with
    | none => rw [hexp] at h; simp at h
    | some p =>
      rcases p with ⟨expCtor, expNfields⟩
      rw [hexp] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcn
      split at h; swap; · cases h
      rename_i hnf
      cases htr : translateExportExpr st' recLps List.nil false none 0 rule.rhs with
      | error _ => rw [htr] at h; cases h
      | «ok» krhs =>
        rw [htr] at h; dsimp only at h
        cases hbd : buildExpectedRecRuleRhsWithOuter st' kI outerTys sNat c₀ fls metaOrders
            krTerm recLps expCtor with
        | error _ => rw [hbd] at h; cases h
        | «ok» expRhs =>
          rw [hbd] at h; dsimp only at h
          cases hck : checkKTermEqStore st'.fuel st'.kE st'.ka expectedNl krhs expRhs stStore with
          | mk eqOk stStore' =>
            rw [hck] at h; dsimp only at h
            cases eqOk with
            | false => simp at h
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨hsStore', e₁', e₂', ty', hd1, hd2, ht1, ht2, heq⟩ :=
                checkKTermEqStore_sound hE hkE hka hsStore hck
              obtain ⟨hlen, hrest⟩ := ih hsStore' h
              refine ⟨by simp only [List.length_cons]; omega, fun i r0 hi => ?_⟩
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                have hbdFull : buildExpectedRecRuleRhs st' pos kI expectedNl sNat c₀ fls fl metaOrders
                    krTerm recLps expCtor = .ok expRhs := by
                  unfold buildExpectedRecRuleRhs
                  simp only [Bind.bind, Except.bind, houter, hbd]
                exact ⟨expCtor, expNfields, by simpa using hexp, beq_iff_eq.mp hcn, beq_iff_eq.mp hnf,
                  krhs, expRhs, e₁', e₂', ty', htr, by simpa using hbdFull, hd1, hd2, ht1, ht2, heq⟩
              | succ i =>
                simp only [List.getElem?_cons_succ] at hi
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using hrest i r0 hi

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
        ∃ (krty krTerm : KExpr) (e' ty' : Expr ζ expectedNl 0) (u : Level expectedNl),
          translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type = .ok krty ∧
          translateExportExpr st' recDecl.levelParams List.nil false none 0
            (.const recDecl.name (recDecl.levelParams.map .param)) = .ok krTerm ∧
          KExpr.Denotes E expectedNl 0 krTerm e' ∧
          KExpr.Denotes E expectedNl 0 krty ty' ∧
          E[.nil] ⊢ ty' : .sort u ∧
          E[.nil] ⊢ e' : ty' ∧
          ∀ (i : Nat) (rule : Export.RecursorRule), recDecl.rules[i]? = some rule →
            expectedCtors[i]? = some (rule.ctor, rule.nfields) ∧
            let fls : Array FLevel :=
              if kI.largeElim then Array.ofFn fun j : Fin kI.nlevels => FLevel.param (j.val + 1)
              else FLevel.params kI.nlevels
            let fl : FLevel := if kI.largeElim then .param 0 else .zero
            ∃ (krhs expRhs : KExpr) (e₁' e₂' rty' : Expr ζ expectedNl 0),
              translateExportExpr st' recDecl.levelParams List.nil false none 0 rule.rhs = .ok krhs ∧
              buildExpectedRecRuleRhs st' pos kI expectedNl sNat i fls fl metaOrders
                krTerm recDecl.levelParams rule.ctor = .ok expRhs ∧
              KExpr.Denotes E expectedNl 0 krhs e₁' ∧
              KExpr.Denotes E expectedNl 0 expRhs e₂' ∧
              E[.nil] ⊢ e₁' : rty' ∧
              E[.nil] ⊢ e₂' : rty' ∧
              E[.nil] ⊢ e₁' ≡ e₂' : rty' := by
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
                    cases htr1 : translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type with
                    | error _ => rw [htr1] at h; cases h
                    | «ok» krty =>
                      rw [htr1] at h; dsimp only at h
                      cases htr2 : translateExportExpr st' recDecl.levelParams List.nil false none 0
                          (.const recDecl.name (recDecl.levelParams.map .param)) with
                      | error _ => rw [htr2] at h; cases h
                      | «ok» krTerm =>
                        rw [htr2] at h; dsimp only at h
                        cases hck : checkKTermTypeStore st'.fuel st'.kE st'.ka
                            (if kI.largeElim then kI.nlevels + 1 else kI.nlevels) krTerm krty (Store.staged pos) with
                        | false => simp [hck] at h
                        | true =>
                          simp only [hck, ↓reduceIte] at h
                          split at h
                          · cases h
                          · rename_i outerPair houter
                            rcases outerPair with ⟨outerTys, outerRes⟩
                            dsimp only at h
                            split at h
                            · cases h
                            · rename_i _ hrules
                              intro r0 hmem
                              cases hmem with
                              | head =>
                                obtain ⟨e', ty', u, hde, hdt, hts, het⟩ :=
                                  checkKTermTypeStore_sound hE hkE hka (StoreInv.staged E _ pos) hck
                                have ⟨hrulesLen, hrulesSound⟩ := checkIndRecRulesPost_sound hE hkE hka houter
                                  (StoreInv.empty E _) hrules
                                refine ⟨hu, beq_iff_eq.mp hnl, beq_iff_eq.mp hall, hnp, hnm, hnmin, hk,
                                  sNat, metaOrders, expectedNidx, expectedCtors, hget, hexpPair, hni,
                                  by simpa using hrulesLen,
                                  krty, krTerm, e', ty', u, htr1, htr2, hde, hdt, hts, het, ?_⟩
                                intro i rule hri
                                obtain ⟨expCtor, expNf, hexpAt, hctorEq, hnfEq, krhs, expRhs, e₁', e₂', rty', htrR, hbdR, hd1, hd2, ht1, ht2, heq⟩ :=
                                  hrulesSound i rule hri
                                rw [← hctorEq] at hbdR
                                have hflsEq : (if kI.largeElim = true then (FLevel.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
                                    else (FLevel.zero, FLevel.params kI.nlevels)).2 =
                                    (if kI.largeElim = true then Array.ofFn fun j : Fin kI.nlevels => FLevel.param (j.val + 1)
                                     else FLevel.params kI.nlevels) := by cases kI.largeElim <;> rfl
                                have hflEq : (if kI.largeElim = true then (FLevel.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
                                    else (FLevel.zero, FLevel.params kI.nlevels)).1 =
                                    (if kI.largeElim = true then FLevel.param 0 else FLevel.zero) := by cases kI.largeElim <;> rfl
                                rw [hflsEq, hflEq] at hbdR
                                exact ⟨by simpa [hctorEq, hnfEq] using hexpAt,
                                  krhs, expRhs, e₁', e₂', rty', htrR, by simpa using hbdR, hd1, hd2, ht1, ht2, heq⟩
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
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
    ∃ (kty : KExpr) (ty' : Expr ζ₀ c.levelParams.length 0) (u : Level c.levelParams.length),
      translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      KExpr.Denotes E₀ c.levelParams.length 0 kty ty' ∧
      E₀[.nil] ⊢ ty' : .sort u ∧
      st'.kE = st.kE.push (.axiom c.levelParams.length kty)
  | .«def» c value safety hints =>
    AdmitStep1Decl st.table (.«def» c value safety hints) ∧
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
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
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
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
    st'.table = st.table.insert c.name (.const st.kE.size c.levelParams.length) ∧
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
      let full := insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types metaOrders boundRecs
      let stMid : RawState := { st with kE := kE', table := full.1, ctorOrders := full.2.1, ctorNames := full.2.2 }
      AdmitStep1Ind st.table types ctors recs kI.auxSorts.size ∧
      AdmitStep2Formers st E₀ types ctors ∧
      AdmitStep3Uniformity types ctors ∧
      AdmitStep4CtorShape types ctors ∧
      st'.kE = kE' ∧
      st'.table = stMid.table ∧
      st'.ctorOrders = stMid.ctorOrders ∧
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
          ∃ (krty krTerm : KExpr) (e' ty' : Expr ζ' expectedNl 0) (u : Level expectedNl),
            translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type = .ok krty ∧
            translateExportExpr st' recDecl.levelParams List.nil false none 0
              (.const recDecl.name (recDecl.levelParams.map .param)) = .ok krTerm ∧
            KExpr.Denotes E' expectedNl 0 krTerm e' ∧
            KExpr.Denotes E' expectedNl 0 krty ty' ∧
            E'[.nil] ⊢ ty' : .sort u ∧
            E'[.nil] ⊢ e' : ty' ∧
            ∀ (i : Nat) (rule : Export.RecursorRule), recDecl.rules[i]? = some rule →
              expectedCtors[i]? = some (rule.ctor, rule.nfields) ∧
              let fls : Array FLevel :=
                if kI.largeElim then Array.ofFn fun j : Fin kI.nlevels => FLevel.param (j.val + 1)
                else FLevel.params kI.nlevels
              let fl : FLevel := if kI.largeElim then .param 0 else .zero
              ∃ (krhs expRhs : KExpr) (e₁' e₂' rty' : Expr ζ' expectedNl 0),
                translateExportExpr st' recDecl.levelParams List.nil false none 0 rule.rhs = .ok krhs ∧
                buildExpectedRecRuleRhs st' st.kE.size kI expectedNl sNat i fls fl mo
                  krTerm recDecl.levelParams rule.ctor = .ok expRhs ∧
                KExpr.Denotes E' expectedNl 0 krhs e₁' ∧
                KExpr.Denotes E' expectedNl 0 expRhs e₂' ∧
                E'[.nil] ⊢ e₁' : rty' ∧
                E'[.nil] ⊢ e₂' : rty' ∧
                E'[.nil] ⊢ e₁' ≡ e₂' : rty')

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
    obtain ⟨⟨_, _, _, _, _, hfr⟩, htab, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «def» c _ _ _ =>
    obtain ⟨⟨_, _, _, _, _, _, hfr⟩, htab, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «theorem» c _ =>
    obtain ⟨⟨_, _, _, _, _, hfr⟩, htab, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | «opaque» c _ _ =>
    obtain ⟨⟨_, _, _, _, _, _, hfr⟩, htab, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
    exact ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp,
      fun _ _ hg => htab ▸ hinsMono hfr hg⟩
  | quot c kind =>
    obtain ⟨⟨_, _, _, hfr⟩, _, pos, hq, htab, _⟩ := hcert
    refine ⟨fun _ _ hp => ?_, fun _ _ hg => htab ▸ hinsMono hfr hg⟩
    cases kind with
    | type => obtain ⟨_, _, _, hpush⟩ := hq; exact hpush ▸ array_getElem?_push_of_some hp
    | ctor => obtain ⟨_, hkeq⟩ := hq; exact hkeq ▸ hp
    | lift | ind => obtain ⟨_, _, hkeq⟩ := hq; exact hkeq ▸ hp
  | «inductive» types ctors recs =>
    obtain ⟨kI, metaOrders, boundRecs, hst1, _, _, _, hpush, htab, _, _, _, hbr, _⟩ := hcert
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hfrAll, _, _, _, hrSub⟩ := hst1
    refine ⟨fun _ _ hp => hpush ▸ array_getElem?_push_of_some hp, fun nm b hg => ?_⟩
    rw [htab]
    have hnot : nm ∉ collectIndNames types boundRecs := fun hmem => by
      have hmemAll := mem_allIndBlockNames_of_mem_collectIndNames hbr (fun r hr => (hrSub r hr).1) hmem
      have := (hfrAll nm hmemAll).1; rw [this] at hg; cases hg
    rwa [insertIndBindings_get?_of_not_mem _ _ _ _ _ _ _ nm hnot]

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
  cases d with
  | «axiom» c isUnsafe =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hu : isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hnm : checkNonQuotDeclName c.name with
      | error _ => rw [hnm] at h; cases h
      | «ok» _ =>
        rw [hnm] at h; dsimp only at h
        cases hnest : exprHasRootName "_nested" c.type with
        | true => simp [hnest] at h
        | false =>
          simp only [hnest, Bool.false_eq_true, ↓reduceIte] at h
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
                    hpush ▸ htok.push.insert (hconstValid rfl)
                  exact ⟨_, E.snoc (.axiom t'), .step .refl, hwf', hden',
                    hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                    hacc.mono (hinsMono hfresh),
                    ⟨⟨rfl, hnoN, hnoQ, hnest, checkLevelParamsUnique_sound hlp, hfresh⟩,
                      rfl, kty, t', u, htr, hdt', hts', hpush⟩,
                    fun hax => by simp [isRawAxiom] at hax⟩
  | «def» c value safety hints =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hsaf : safety with
    | «unsafe» | «partial» => simp [hsaf] at h
    | safe =>
      simp only [hsaf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hnm : checkNonQuotDeclName c.name with
      | error _ => rw [hnm] at h; cases h
      | «ok» _ =>
        rw [hnm] at h; dsimp only at h
        cases hnest : (exprHasRootName "_nested" c.type || exprHasRootName "_nested" value) with
        | true => simp [hnest] at h
        | false =>
          simp only [hnest, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at hnest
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
                      defs := st.defs.insert c.name (c.levelParams, value)
                    }
                    have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                    have ⟨hnoN, hnoQ⟩ := checkNonQuotDeclName_sound hnm
                    have hkaMid : stMid.ka.Valid (E.snoc (.def t' v')) := hka.map (.step .refl)
                    have htokMid : TableOK stMid.table kE' :=
                      hpush ▸ htok.push.insert (hconstValid rfl)
                    have haccMid : AccelTableOK stMid.table stMid.ka := hacc.mono (hinsMono hfresh)
                    have ⟨hkEq, htEq, _, hka', hacc'⟩ := updateDefAccelMeta_valid (st := stMid) (name := c.name)
                      (pos := st.kE.size) hwf' hden' htokMid hkaMid haccMid (hashMap_get?_insert_self _ _ _)
                    have hpush' := hkEq.trans hpush
                    have htok' : TableOK (updateDefAccelMeta stMid c.name st.kE.size).table
                        (updateDefAccelMeta stMid c.name st.kE.size).kE := by
                      rw [hkEq, htEq]; exact htokMid
                    exact ⟨_, E.snoc (.def t' v'), .step .refl, hwf',
                      hkEq.symm ▸ hden',
                      hpush' ▸ .snoc_small hadm trivial,
                      hka', htok', hacc',
                      ⟨⟨rfl, hnoN, hnoQ, hnest.1, hnest.2, checkLevelParamsUnique_sound hlp, hfresh⟩,
                        htEq, kty, kval, _, t', v', u, htr1, htr2, hdt', hdv', hts', hvt', hpush'⟩,
                      fun _ => .step .refl nofun⟩
  | «theorem» c value =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hnm : checkNonQuotDeclName c.name with
    | error _ => rw [hnm] at h; cases h
    | «ok» _ =>
      rw [hnm] at h; dsimp only at h
      cases hnest : (exprHasRootName "_nested" c.type || exprHasRootName "_nested" value) with
      | true => simp [hnest] at h
      | false =>
        simp only [hnest, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff] at hnest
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
                    hpush ▸ htok.push.insert (hconstValid rfl)
                  exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                    hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                    hacc.mono (hinsMono hfresh),
                    ⟨⟨hnoN, hnoQ, hnest.1, hnest.2, checkLevelParamsUnique_sound hlp, hfresh⟩,
                      rfl, kty, kval, t', v', htr1, htr2, hdt', hdv', htp', hvt', hpush⟩,
                    fun _ => .step .refl nofun⟩
  | «opaque» c value isUnsafe =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hu : isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hnm : checkNonQuotDeclName c.name with
      | error _ => rw [hnm] at h; cases h
      | «ok» _ =>
        rw [hnm] at h; dsimp only at h
        cases hnest : (exprHasRootName "_nested" c.type || exprHasRootName "_nested" value) with
        | true => simp [hnest] at h
        | false =>
          simp only [hnest, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at hnest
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
                      hpush ▸ htok.push.insert (hconstValid rfl)
                    exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                      hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl), htok',
                      hacc.mono (hinsMono hfresh),
                      ⟨⟨rfl, hnoN, hnoQ, hnest.1, hnest.2, checkLevelParamsUnique_sound hlp, hfresh⟩,
                        rfl, kty, kval, t', v', u, htr1, htr2, hdt', hdv', hts', hvt', hpush⟩,
                      fun _ => .step .refl nofun⟩
  | quot c kind =>
    unfold stepRawDecl at h; dsimp +zetaHave only at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    split at h; swap; · cases h
    rename_i hnmEq
    have hnmEq' : c.name = expectedQuotName kind := beq_iff_eq.mp hnmEq
    cases hnest : exprHasRootName "_nested" c.type with
    | true => simp [hnest] at h
    | false =>
      simp only [hnest, Bool.false_eq_true, ↓reduceIte] at h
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
                cases hget : st.table.get? `Eq with
                | none => rw [hget] at h; cases h
                | some b =>
                  cases b with
                  | ind eqPos s =>
                    cases s with
                    | succ _ => rw [hget] at h; cases h
                    | zero =>
                      rw [hget] at h; simp only at h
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
                        have hfresh := checkFreshNames_sound hfr _ List.mem_cons_self
                        have hka' : st.ka.Valid (E.snoc (.quot ηeq)) := hka.map (.step .refl)
                        obtain ⟨ty₀, u₀, hdt₀, hts₀⟩ := checkKClosedType_sound hE hkE hka hcl
                        have htyck' : checkKTermType st.fuel kE' st.ka c.levelParams.length
                            (.head (.quot st.kE.size .type (FLevel.params c.levelParams.length))) kty = true := by
                          simpa [hnlEq] using htyck
                        obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hwf' hden' hka' htyck'
                        have htok' : TableOK (st.table.insert c.name (.quot st.kE.size .type)) kE' := by
                          rw [hpush]; exact htok.push.insert (by simp [KBinding.Valid])
                        exact ⟨_, E.snoc (.quot ηeq), .step .refl, hwf', hden',
                          hpush ▸ .snoc_small hadm trivial, hka', htok',
                          hacc.mono (hinsMono hfresh),
                          ⟨⟨hnmEq', hnest, hlpNodup, hfresh⟩, hnlEq, st.kE.size,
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
                      have hqVal : (KBinding.quot pos .type).Valid st.kE := htok `Quot _ hget
                      exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                        htok.insert (by simpa [KBinding.Valid] using hqVal),
                        hacc.mono (hinsMono hfresh),
                        ⟨⟨hnmEq', hnest, hlpNodup, hfresh⟩, hnlEq, pos,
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
                            have hqVal : (KBinding.quot pos .type).Valid st.kE := htok `Quot _ hget
                            exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                              htok.insert (by simpa [KBinding.Valid] using hqVal),
                              hacc.mono (hinsMono hfresh),
                              ⟨⟨hnmEq', hnest, hlpNodup, hfresh⟩, hnlEq, pos,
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
                            have hqVal : (KBinding.quot pos .type).Valid st.kE := htok `Quot _ hget
                            exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                              htok.insert (by simpa [KBinding.Valid] using hqVal),
                              hacc.mono (hinsMono hfresh),
                              ⟨⟨hnmEq', hnest, hlpNodup, hfresh⟩, hnlEq, pos,
                                ⟨hget, hgetMk, rfl⟩, rfl,
                                kty, e', ty', u, htr, trivial, hde, hdt, hts, het⟩,
                              fun _ => .refl⟩
                          | _ => rw [hgetMk] at h; cases h
                        | _ => rw [hgetMk] at h; cases h
                    | _ => rw [hget] at h; cases h
                  | _ => rw [hget] at h; cases h
  | «inductive» types ctors recs =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hs1pre : checkStep1IndPre types ctors recs with
    | error _ => rw [hs1pre] at h; cases h
    | «ok» first =>
      rw [hs1pre] at h; dsimp only at h
      cases hfp : extractFirstParams st first with
      | error _ => rw [hfp] at h; cases h
      | «ok» kParams =>
        rw [hfp] at h; dsimp only at h
        cases hs2c : checkStep2CtorParams st first.levelParams first.numParams kParams ctors with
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
              cases han : analyzeRawInductive st first kParams types ctors recs with
              | error _ => rw [han] at h; cases h
              | «ok» res =>
                rcases res with ⟨kI, metaOrders, boundRecs⟩
                rw [han] at h; dsimp only at h
                cases hs1post : checkStep1IndPost st.table types recs kI.auxSorts.size with
                | error _ => rw [hs1post] at h; cases h
                | «ok» _ =>
                  rw [hs1post] at h; dsimp only at h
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
                    set stMid : RawState := {
                      st with
                      kE := kE'
                      table := (insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types metaOrders boundRecs).1
                      ctorOrders := (insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types metaOrders boundRecs).2.1
                      ctorNames := (insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types metaOrders boundRecs).2.2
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
                          set stAcc : RawState := updateIndAccelMetaList stMid st.kE.size 0 types
                          set stTypesCtors : RawState := { stTypesCtors0 with ka := stAcc.ka }
                          cases hpost3 : checkIndRecsPost stTypesCtors stAcc st.kE.size kI types recs with
                          | error _ => rw [hpost3] at h; cases h
                          | «ok» _ =>
                            rw [hpost3] at h; dsimp only at h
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
                              obtain ⟨hallNd, hallFresh, hrecSub⟩ := checkStep1IndPost_sound hs1post
                              obtain ⟨hkNlEq, hkParamsEq, hIdxSz, hCtorSz, _, hBRMap, hRecLen, hRows, hRecsV⟩ :=
                                checkIndShapePost_sound hshape
                              have hfrCollect : ∀ nm ∈ collectIndNames types boundRecs, st.table.get? nm = none :=
                                fun nm hmem =>
                                  (hallFresh nm (mem_allIndBlockNames_of_mem_collectIndNames hBRMap
                                    (fun r hr => (hrecSub r hr).1) hmem)).1
                              have hkaMid : stMid.ka.Valid (E.snoc entry) := hka.map (.step .refl)
                              have haccMid : AccelTableOK stMid.table stMid.ka := hacc.mono fun nm b hg => by
                                have hnot : nm ∉ collectIndNames types boundRecs := fun hmem => by
                                  have := hfrCollect nm hmem; rw [this] at hg; cases hg
                                exact (insertIndBindings_get?_of_not_mem st.table st.ctorOrders st.ctorNames
                                  st.kE.size types metaOrders boundRecs nm hnot).trans hg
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
                                by_cases hmem : nm ∈ collectIndNames types boundRecs
                                · rw [mem_collectIndNames] at hmem
                                  rcases hmem with ⟨ty, htyMem, hnmEq | hcnMem⟩ | ⟨p, hpMem, rfl⟩
                                  · obtain ⟨s, hsLt, hsEq⟩ := List.getElem_of_mem htyMem
                                    have hsGet : types[s]? = some ty := by
                                      rw [List.getElem?_eq_getElem hsLt, hsEq]
                                    obtain ⟨_, _, _, _, htyGet, _⟩ := hRows s ty hsGet
                                    rw [hnmEq] at hget
                                    rw [htyGet, Option.some.injEq] at hget; subst hget
                                    simp only [KBinding.Valid, hpush, Array.getElem?_push_size]
                                    omega
                                  · obtain ⟨s, hsLt, hsEq⟩ := List.getElem_of_mem htyMem
                                    have hsGet : types[s]? = some ty := by
                                      rw [List.getElem?_eq_getElem hsLt, hsEq]
                                    obtain ⟨c, hcLt, hcEq⟩ := List.getElem_of_mem hcnMem
                                    have hcGet : ty.ctors[c]? = some nm := by
                                      rw [List.getElem?_eq_getElem hcLt, hcEq]
                                    obtain ⟨_, _, _, _, _, hcnRows⟩ := hRows s ty hsGet
                                    obtain ⟨mo, cs, kc, hcnGet, hcs, hkc, hord, _⟩ := hcnRows c nm hcGet
                                    rw [hcnGet, Option.some.injEq] at hget; subst hget
                                    simp only [KBinding.Valid, hpush, Array.getElem?_push_size]
                                    exact ⟨cs, kc, hcs, hkc, hord⟩
                                  · obtain ⟨⟨mo, hrGet⟩, hvs⟩ := hRecsV p hpMem
                                    rw [hrGet, Option.some.injEq] at hget; subst hget
                                    simp only [KBinding.Valid, hpush, Array.getElem?_push_size]
                                    exact hvs
                                · have hget' := insertIndBindings_get?_of_not_mem st.table st.ctorOrders st.ctorNames
                                    st.kE.size types metaOrders boundRecs nm hmem
                                  change (insertIndBindings st.table st.ctorOrders st.ctorNames st.kE.size types
                                    metaOrders boundRecs).1.get? nm = some b at hget
                                  rw [hget'] at hget
                                  rw [hpush]
                                  exact (htok nm b hget).push
                              have htok' : TableOK stAcc.table stAcc.kE := by
                                rw [hkEq, htEq]; exact htokMid
                              -- Assemble declarative Steps 1–4 witnesses
                              have hAdmit1 : AdmitStep1Ind st.table types ctors recs kI.auxSorts.size :=
                                ⟨first, hhead, htu, hcu, hru, hlpNd, hty1, hct1, hrc1,
                                  hallNd, hallFresh, hclen1, hbij1, hrNd, hrecSub⟩
                              have hAdmit2 : AdmitStep2Formers st E types ctors := by
                                obtain ⟨firstParamExprs, firstRest, pTele', uP, htf1, htr1, hdp1, hts1⟩ :=
                                  extractFirstParams_sound hE hkE hka hfp
                                have hc2 := checkStep2CtorParams_sound hE hkE hka hdp1 hts1 hs2c
                                refine ⟨first, hhead, firstParamExprs, firstRest, kParams, pTele', uP, kI.level,
                                  htf1, htr1, hdp1, hts1, ?_, hc2⟩
                                intro ty htyMem
                                obtain ⟨s, hsLt, hsEq⟩ := List.getElem_of_mem htyMem
                                have hsGet : types[s]? = some ty := by
                                  rw [List.getElem?_eq_getElem hsLt, hsEq]
                                obtain ⟨_, hniRow, _, _, _, _⟩ := hRows s ty hsGet
                                obtain ⟨_, _, kIdxs, kty, ty₀, exp₀, _, _, _, _, hidxAt, htrTy, hdt₀, hdexp₀, _, hteq₀, _⟩ :=
                                  hTys s ty hsGet
                                simp only [Nat.zero_add] at hidxAt
                                rw [hidxAt, Option.map_some, Option.some.injEq] at hniRow
                                rw [hkParamsEq] at hdexp₀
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
                                exact ⟨kIdxs, kty, ty₀', exp₀', hniRow, htrTy, hdt₀', hdexp₀', hteq₀'⟩
                              have hAdmit3 : AdmitStep3Uniformity types ctors :=
                                ⟨first, hhead, checkStep3Uniformity_sound hs3⟩
                              have hAdmit4 : AdmitStep4CtorShape types ctors :=
                                ⟨first, hhead, checkStep4CtorShapes_sound hs4⟩
                              refine ⟨_, E.snoc entry, .step .refl, hwf',
                                hdenAcc,
                                hkEq.symm ▸ hadm' hadm,
                                hka', htok', hacc',
                                ⟨kI, metaOrders, boundRecs,
                                  hAdmit1, hAdmit2, hAdmit3, hAdmit4,
                                  hkEq.trans hpush,
                                  htEq.trans (by simp [stMid]),
                                  hcoEq.trans (by simp [stMid]),
                                  hIdxSz, hCtorSz, hBRMap, hRecLen,
                                  fun s ty hs => by
                                    obtain ⟨h1, h2, h3, hnn, h4, h5⟩ := hRows s ty hs
                                    exact ⟨h1, h2, h3, hnn, by rwa [htEq], fun c cn hcn => by
                                      obtain ⟨mo, _, _, hm, _, _, _, hfind⟩ := h5 c cn hcn
                                      exact ⟨mo, by rwa [htEq], hfind⟩⟩,
                                  fun s ty hs => by
                                    obtain ⟨_, _, _, kty, ty₀, _, u₀, e', ty', u, _, htr, hdt₀, _, hts₀, _, hde, hdt, hts, het⟩ :=
                                      hTys s ty hs
                                    exact ⟨kty, ty₀, u₀, e', ty', u, htr, hdt₀, hts₀,
                                      by simpa using hde, hdt, hts, het⟩,
                                  fun ctor hctor => by
                                    obtain ⟨_, ⟨s, c, mo, h2⟩, h3⟩ := hCtors ctor hctor
                                    exact ⟨⟨s, c, mo, by rwa [htEq]⟩, by simpa [stTypes, stMid, hpush] using h3⟩,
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
          obtain ⟨⟨rfl, _⟩, htabMid, kty, _, _, _, _, _, hpush⟩ := hcert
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
            obtain ⟨⟨rfl, _⟩, htabMid, kty0, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq
            rw [hpush, Array.getElem?_push_size, Option.some.injEq] at hmidAx
            cases hmidAx
            have htabMidGet : stMid.table.get? c.name = some (.const st₀.kE.size c.levelParams.length) := by
              rw [htabMid]; exact hashMap_get?_insert_self _ _ _
            exact ⟨c, kty, List.mem_cons_self, rfl, htMono c.name _ htabMidGet,
              hkMono st₀.kE.size _ (by rw [hpush, Array.getElem?_push_size]), hdtFinal⟩
          | «def» c value safety hints =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | «theorem» c value =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | «opaque» c value isUnsafe =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpush⟩ := hcert
            have hposEq : pos = st₀.kE.size := by rw [hpush, Array.size_push] at hltMid; omega
            subst hposEq; rw [hpush, Array.getElem?_push_size] at hmidAx; cases hmidAx
          | quot c kind =>
            obtain ⟨_, _, qpos, hq, _⟩ := hcert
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
            obtain ⟨kI, _, _, _, _, _, _, hpush, _⟩ := hcert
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
