/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Raw
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Checker.Value.CheckSound

/-!
# Soundness of the Raw `Export.Decl` Value-Kernel Front End (`RawSound`)

Proves end-to-end soundness of `stepRawDecl` and `checkRawDecls` on raw `Export.Decl`
(lean4export NDJSON) streams:

1. `RawState.initial_valid`: the internal `PUnit` seed environment at position `0` is
   well-formed (`EnvWF punitEnv`), denoted by `(RawState.initial fuel).kE`, admissible
   (`KEnvAdmissible`), and validates `(RawState.initial fuel).ka`.
2. `tryActivateStrAccel_valid`, `updateIndAccelMeta_valid`, `updateDefAccelMeta_valid`:
   every literal and binary `Nat` acceleration slot enabled by `Raw.lean` is backed by a
   verified check in `AccelVerify`, preserving `KAccel.Valid E`.
3. `stepRawDecl_sound` and `checkRawDecls_sound`: every accepted raw `Export.Decl` stream
   produces a well-formed, `KEnvAdmissible` logical environment `E` extending `punitEnv`
   where:
   - non-axiom declarations never introduce a logical `Entry.axiom`,
   - every accepted `axiom`, `def`, `theorem`, `opaque` appends a matching kernel entry
     whose translated type (and value/proof) denotes the logical entry in `E`,
   - every accepted `quot` declaration certifies that its submitted `c.type` is the type
     of the corresponding `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` head in `E`,
   - every accepted `inductive` block certifies that every submitted inductive `ty.type`
     is the type of the admitted inductive head and every submitted `ctor.type` is
     inhabited by the bound constructor term in `E`.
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

/-! ### Part 2: Verified Acceleration Preservation -/

theorem tryActivateStrAccel_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E) :
    (tryActivateStrAccel st).kE = st.kE ∧
    (tryActivateStrAccel st).table = st.table ∧
    (tryActivateStrAccel st).ka.Valid E := by
  unfold tryActivateStrAccel
  cases hsp : st.ka.strPos? with
  | some _ => exact ⟨rfl, rfl, hka⟩
  | none =>
    cases hsa : st.strTrack.toKStrAccel? with
    | none => exact ⟨rfl, rfl, hka⟩
    | some sa =>
      dsimp only
      split
      · rename_i hv
        cases hstr : st.strTrack.stringPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some strPos =>
          simp only [hstr, Option.getD_some] at hv
          have hsaV := verifyStrAccel_sound hE hkE hka hv
          refine ⟨rfl, rfl, { hka with str := fun sp hsp' => ?_ }⟩
          simp only [Option.some.injEq] at hsp'
          subst hsp'
          exact hsaV
      · exact ⟨rfl, rfl, hka⟩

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

theorem updateIndAccelMeta_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {name : Name} {pos : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E) :
    (updateIndAccelMeta st name pos).kE = st.kE ∧
    (updateIndAccelMeta st name pos).table = st.table ∧
    (updateIndAccelMeta st name pos).ka.Valid E := by
  unfold updateIndAccelMeta
  suffices h1 : ∀ st1 : RawState,
      st1.kE = st.kE → st1.table = st.table → st1.ka.Valid E →
      (tryActivateStrAccel st1).kE = st.kE ∧
      (tryActivateStrAccel st1).table = st.table ∧
      (tryActivateStrAccel st1).ka.Valid E by
    apply h1
    · split
      · split
        · split <;> rfl
        · rfl
      · split
        · split
          · split <;> rfl
          · rfl
        · split
          · split
            · split <;> rfl
            · rfl
          · split
            · split
              · split <;> rfl
              · rfl
            · split <;> rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · split
        · split
          · split <;> rfl
          · rfl
        · split
          · split
            · split <;> rfl
            · rfl
          · split
            · split
              · split <;> rfl
              · rfl
            · split <;> rfl
    · split
      · split
        · rename_i kI hnone hget
          split
          · rename_i his
            obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
            obtain rfl := isNatShape_sound hden his
            exact ka_valid_setNat hka hnone hlu
          · exact hka
        · exact hka
      · split
        · split
          · rename_i kI hnone hget
            split
            · rename_i his
              obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hget
              obtain rfl := isBoolShape_sound hden his
              exact ka_valid_setBool hka hnone hlu
            · exact hka
          · exact hka
        · split
          · split
            · split <;> exact hka
            · exact hka
          · split
            · split
              · split <;> exact hka
              · exact hka
            · split <;> exact hka
  intro st1 hk1 ht1 hka1
  have ⟨a, b, c⟩ := tryActivateStrAccel_valid hE (hk1 ▸ hkE) hka1
  exact ⟨a.trans hk1, b.trans ht1, c⟩

theorem updateIndAccelMetaList_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {pos : Nat} {types : List Export.InductiveType}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E) :
    (updateIndAccelMetaList st pos types).kE = st.kE ∧
    (updateIndAccelMetaList st pos types).table = st.table ∧
    (updateIndAccelMetaList st pos types).ka.Valid E := by
  induction types generalizing st with
  | nil => exact ⟨rfl, rfl, hka⟩
  | cons ty rest ih =>
    have ⟨hk1, ht1, hka1⟩ := updateIndAccelMeta_valid (name := ty.name) (pos := pos) hE hkE hka
    have ⟨hk2, ht2, hka2⟩ := ih (hk1 ▸ hkE) hka1
    exact ⟨hk2.trans hk1, ht2.trans ht1, hka2⟩

theorem updateDefAccelMeta_valid {ζ : Sigs} {E : Env ζ} {st : RawState}
    {name : Name} {pos : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E) (hka : st.ka.Valid E) :
    (updateDefAccelMeta st name pos).kE = st.kE ∧
    (updateDefAccelMeta st name pos).table = st.table ∧
    (updateDefAccelMeta st name pos).ka.Valid E := by
  unfold updateDefAccelMeta
  suffices h1 : ∀ st1 : RawState,
      (st1.kE = st.kE ∧ st1.table = st.table ∧ st1.ka.Valid E) →
      (tryActivateStrAccel st1).kE = st.kE ∧
      (tryActivateStrAccel st1).table = st.table ∧
      (tryActivateStrAccel st1).ka.Valid E by
    apply h1
    by_cases hC1 : (name == ``Char.ofNat) = true
    · rw [ite_eq_left hC1]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC1]
    by_cases hC2 : (name == ``String.ofList) = true
    · rw [ite_eq_left hC2]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC2]
    by_cases hC3 : (name == ``Nat.pred) = true
    · rw [ite_eq_left hC3]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC3]
    by_cases hC4 : (name == ``Nat.add) = true
    · rw [ite_eq_left hC4]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        dsimp only
        by_cases hv : verifyNatAdd st.fuel st.kE st.ka p pos = true
        · rw [ite_eq_left hv]
          obtain ⟨ηNat, hluN⟩ := hka.nat p hn
          obtain ⟨ηOp, hluOp, heq⟩ := verifyNatAdd_sound hE hkE hka hluN hv
          exact ⟨rfl, rfl, { hka with add := (fun q hq => by
            simp only [Option.some.injEq] at hq; subst hq
            exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) }⟩
        · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC4]
    by_cases hC5 : (name == ``Nat.sub) = true
    · rw [ite_eq_left hC5]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases hpr : st.strTrack.natPredPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some predPos =>
          dsimp only
          by_cases hv : verifyNatSub st.fuel st.kE st.ka p predPos pos = true
          · rw [ite_eq_left hv]
            obtain ⟨ηNat, hluN⟩ := hka.nat p hn
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatSub_sound hE hkE hka hluN hv
            exact ⟨rfl, rfl, { hka with sub := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC5]
    by_cases hC6 : (name == ``Nat.mul) = true
    · rw [ite_eq_left hC6]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases ha : st.ka.addPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some addPos =>
          dsimp only
          by_cases hv : verifyNatMul st.fuel st.kE st.ka p addPos pos = true
          · rw [ite_eq_left hv]
            obtain ⟨p', ηNat, _, ηAdd, hn', hluN, hluAdd, hAdd⟩ := hka.add addPos ha
            rw [hn] at hn'; cases Option.some.inj hn'
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatMul_sound hE hkE hka hluN hluAdd hAdd hv
            exact ⟨rfl, rfl, { hka with mul := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC6]
    by_cases hC7 : (name == ``Nat.pow) = true
    · rw [ite_eq_left hC7]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases hm : st.ka.mulPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some mulPos =>
          dsimp only
          by_cases hv : verifyNatPow st.fuel st.kE st.ka p mulPos pos = true
          · rw [ite_eq_left hv]
            obtain ⟨p', ηNat, _, ηMul, hn', hluN, hluMul, hMul⟩ := hka.mul mulPos hm
            rw [hn] at hn'; cases Option.some.inj hn'
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatPow_sound hE hkE hka hluN hluMul hMul hv
            exact ⟨rfl, rfl, { hka with pow := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC7]
    by_cases hC8 : (name == ``Nat.beq) = true
    · rw [ite_eq_left hC8]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases hb : st.ka.boolPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some b =>
          dsimp only
          by_cases hv : verifyNatBeq st.fuel st.kE st.ka p b pos = true
          · rw [ite_eq_left hv]
            obtain ⟨ηNat, hluN⟩ := hka.nat p hn
            obtain ⟨ηBool, hluB⟩ := hka.bool b hb
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatBeq_sound hE hkE hka hluN hluB hv
            exact ⟨rfl, rfl, { hka with beq := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, b, ηNat, ηBool, .def, ηOp, hn, hb, hluN, hluB, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC8]
    by_cases hC9 : (name == ``Nat.ble) = true
    · rw [ite_eq_left hC9]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases hb : st.ka.boolPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some b =>
          dsimp only
          by_cases hv : verifyNatBle st.fuel st.kE st.ka p b pos = true
          · rw [ite_eq_left hv]
            obtain ⟨ηNat, hluN⟩ := hka.nat p hn
            obtain ⟨ηBool, hluB⟩ := hka.bool b hb
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatBle_sound hE hkE hka hluN hluB hv
            exact ⟨rfl, rfl, { hka with ble := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, b, ηNat, ηBool, .def, ηOp, hn, hb, hluN, hluB, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC9]
    by_cases hC10 : (name == ``Nat.shiftLeft) = true
    · rw [ite_eq_left hC10]
      cases hn : st.ka.natPos? with
      | none => exact ⟨rfl, rfl, hka⟩
      | some p =>
        cases hm : st.ka.mulPos? with
        | none => exact ⟨rfl, rfl, hka⟩
        | some mulPos =>
          dsimp only
          by_cases hv : verifyNatShiftLeft st.fuel st.kE st.ka p mulPos pos = true
          · rw [ite_eq_left hv]
            obtain ⟨p', ηNat, _, ηMul, hn', hluN, hluMul, hMul⟩ := hka.mul mulPos hm
            rw [hn] at hn'; cases Option.some.inj hn'
            obtain ⟨ηOp, hluOp, heq⟩ := verifyNatShiftLeft_sound hE hkE hka hluN hluMul hMul hv
            exact ⟨rfl, rfl, { hka with shl := (fun q hq => by
              simp only [Option.some.injEq] at hq; subst hq
              exact ⟨p, ηNat, .def, ηOp, hn, hluN, hluOp, heq⟩) }⟩
          · rw [ite_eq_right hv]; exact ⟨rfl, rfl, hka⟩
    rw [ite_eq_right hC10]
    exact ⟨rfl, rfl, hka⟩
  intro st1 ⟨hk1, ht1, hka1⟩
  have ⟨a, b, c⟩ := tryActivateStrAccel_valid hE (hk1 ▸ hkE) hka1
  exact ⟨a.trans hk1, b.trans ht1, c⟩

private theorem throw_eq_error {ε α : Type _} (e : ε) : (throw e : Except ε α) = .error e := rfl

/-! ### Part 3: Post-Check Soundness for Inductive Types and Constructors -/

theorem checkIndTypesPost_sound {ζ : Sigs} {E : Env ζ} {st' : RawState}
    {pos nlevels s₀ : Nat} {types : List Export.InductiveType}
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (h : checkIndTypesPost st' pos nlevels s₀ types = .ok ()) :
    ∀ (i : Nat) (ty : Export.InductiveType), types[i]? = some ty →
      ty.isUnsafe = false ∧ ty.levelParams.length = nlevels ∧
      ∃ (kty : KExpr) (e' ty' : Expr ζ nlevels 0) (u : Level nlevels),
        translateExportExpr st' ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
        KExpr.Denotes E nlevels 0 (.head (.ind pos (s₀ + i) (FLevel.params nlevels))) e' ∧
        KExpr.Denotes E nlevels 0 kty ty' ∧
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
      cases hnl : (ty.levelParams.length == nlevels) with
      | false => simp [hnl] at h
      | true =>
        simp only [hnl, ↓reduceIte] at h
        cases htr : translateExportExpr st' ty.levelParams List.nil false none 0 ty.type with
        | error _ => rw [htr] at h; cases h
        | «ok» kty =>
          rw [htr] at h; dsimp only at h
          cases hck : checkKTermType st'.fuel st'.kE st'.ka nlevels
              (.head (.ind pos s₀ (FLevel.params nlevels))) kty with
          | false => simp [hck] at h
          | true =>
            simp only [hck, ↓reduceIte] at h
            intro i ty₀ hi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka hck
              exact ⟨hu, beq_iff_eq.mp hnl, kty, e', ty', u, htr, by simpa using hde, hdt, hts, het⟩
            | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              have hr := ih h i ty₀ hi
              simpa [Nat.add_assoc, Nat.add_comm 1 i] using hr

theorem checkIndCtorsPost_sound {ζ : Sigs} {E : Env ζ} {st' : RawState}
    {pos nlevels : Nat} {ctors : List Export.Constructor}
    (hE : EnvWF E) (hkE : KEnv.Denotes st'.kE E) (hka : st'.ka.Valid E)
    (h : checkIndCtorsPost st' pos nlevels ctors = .ok ()) :
    ∀ ctor ∈ ctors,
      ctor.levelParams.length = nlevels ∧
      ∃ (kcty kcTerm : KExpr) (e' ty' : Expr ζ nlevels 0) (u : Level nlevels),
        translateExportExpr st' ctor.levelParams List.nil false none 0 ctor.type = .ok kcty ∧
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
            cases htr1 : translateExportExpr st' ctor.levelParams List.nil false none 0 ctor.type with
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
                    obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka hck
                    exact ⟨beq_iff_eq.mp hnl, kcty, kcTerm, e', ty', u, htr1, htr2, hde, hdt, hts, het⟩
                  | tail _ hmem' => exact ih h c0 hmem'
        | _ => rw [hget] at h; simp at h

/-! ### Part 4: Declaration Certification and End-to-End Stream Soundness -/

/-- Whether a raw `Export.Decl` is an axiom declaration. -/
def isRawAxiom : Export.Decl → Bool
  | .«axiom» _ _ => true
  | _ => false

/-- Certification tying an accepted raw `Export.Decl` to its kernel entry and logical
derivation in `E'`. -/
def RawDeclCertified {ζ' : Sigs} (st st' : RawState) (d : Export.Decl) (E' : Env ζ') : Prop :=
  match d with
  | .«axiom» c isUnsafe =>
    isUnsafe = false ∧
    ∃ kty, translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      st'.kE = st.kE.push (.axiom c.levelParams.length kty)
  | .«def» c value safety _ =>
    safety = .safe ∧
    ∃ kty kval ht, translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      st'.kE = st.kE.push (.def c.levelParams.length kty kval ht)
  | .«theorem» c value =>
    ∃ kty kval, translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      st'.kE = st.kE.push (.theorem c.levelParams.length kty)
  | .«opaque» c value isUnsafe =>
    isUnsafe = false ∧
    ∃ kty kval, translateExportExpr st c.levelParams List.nil false none 0 c.type = .ok kty ∧
      translateExportExpr st c.levelParams List.nil false none 0 value = .ok kval ∧
      st'.kE = st.kE.push (.opaque c.levelParams.length kty)
  | .quot c kind =>
    c.levelParams.length = (match kind with | .lift => 2 | _ => 1) ∧
    (match kind with
     | .type => ∃ eqPos, st'.kE = st.kE.push (.quot eqPos)
     | _ => st'.kE = st.kE) ∧
    ∃ (pos : Nat) (kty : KExpr) (e' ty' : Expr ζ' c.levelParams.length 0)
      (u : Level c.levelParams.length),
      translateExportExpr st' c.levelParams List.nil false none 0 c.type = .ok kty ∧
      KExpr.Denotes E' c.levelParams.length 0
        (.head (.quot pos (exportQuotKindToK kind) (FLevel.params c.levelParams.length))) e' ∧
      KExpr.Denotes E' c.levelParams.length 0 kty ty' ∧
      E'[.nil] ⊢ ty' : .sort u ∧
      E'[.nil] ⊢ e' : ty'
  | .«inductive» types ctors _ =>
    ∃ (kI : KInductive) (stMid : RawState),
      stMid.kE = st.kE.push (.inductive kI) ∧
      st'.kE = stMid.kE ∧
      st'.table = stMid.table ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        ty.isUnsafe = false ∧ ty.levelParams.length = kI.nlevels ∧
        ∃ (kty : KExpr) (e' ty' : Expr ζ' kI.nlevels 0) (u : Level kI.nlevels),
          translateExportExpr stMid ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
          KExpr.Denotes E' kI.nlevels 0 (.head (.ind st.kE.size s (FLevel.params kI.nlevels))) e' ∧
          KExpr.Denotes E' kI.nlevels 0 kty ty' ∧
          E'[.nil] ⊢ ty' : .sort u ∧
          E'[.nil] ⊢ e' : ty') ∧
      (∀ ctor ∈ ctors,
        ctor.levelParams.length = kI.nlevels ∧
        ∃ (kcty kcTerm : KExpr) (e' ty' : Expr ζ' kI.nlevels 0) (u : Level kI.nlevels),
          translateExportExpr stMid ctor.levelParams List.nil false none 0 ctor.type = .ok kcty ∧
          translateExportExpr stMid ctor.levelParams List.nil false none 0
            (.const ctor.name (ctor.levelParams.map .param)) = .ok kcTerm ∧
          KExpr.Denotes E' kI.nlevels 0 kcTerm e' ∧
          KExpr.Denotes E' kI.nlevels 0 kcty ty' ∧
          E'[.nil] ⊢ ty' : .sort u ∧
          E'[.nil] ⊢ e' : ty')

/-- Single-declaration soundness for raw `Export.Decl` admission via `stepRawDecl`. -/
theorem stepRawDecl_sound {ζ : Sigs} {E : Env ζ} {st st' : RawState} {d : Export.Decl}
    (hE : EnvWF E) (hkE : KEnv.Denotes st.kE E)
    (hadm : KEnvAdmissible st.kE E) (hka : st.ka.Valid E)
    (h : stepRawDecl st d = .ok st') :
    ∃ (ζ' : Sigs) (E' : Env ζ') (pre : E.as ⟶ E'.as),
      EnvWF E' ∧
      KEnv.Denotes st'.kE E' ∧
      KEnvAdmissible st'.kE E' ∧
      st'.ka.Valid E' ∧
      RawDeclCertified st st' d E' ∧
      (isRawAxiom d = false → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) := by
  cases d with
  | «axiom» c isUnsafe =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hu : isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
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
              obtain ⟨sig, entry, ke, hpush, hmatch, _, hwf', hden', hadm'⟩ :=
                checkDecl_sound hE hkE hka hck
              cases ke with
              | «axiom» nl t =>
                obtain ⟨rfl, rfl⟩ := hmatch
                exact ⟨_, E.snoc entry, .step .refl, hwf', hden', hadm' hadm, hka.map (.step .refl),
                  ⟨rfl, t, htr, hpush⟩, fun hax => by simp [isRawAxiom] at hax⟩
              | _ => cases hmatch
  | «def» c value safety hints =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hsaf : safety with
    | «unsafe» | «partial» => simp [hsaf] at h
    | safe =>
      simp only [hsaf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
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
              cases hck : checkDecl st.fuel st.kE (KDecl.def c.levelParams.length kty kval) st.ka with
              | none => rw [hck] at h; cases h
              | some kE' =>
                rw [hck] at h; dsimp only at h
                injection h with hst'; subst hst'
                obtain ⟨t', v', _, hwf', hden', hpush⟩ :=
                  checkDecl_def_sound hE hkE hka hck
                set stMid : RawState := {
                  st with
                  kE := kE'
                  table := st.table.insert c.name (.const st.kE.size c.levelParams.length)
                  defs := st.defs.insert c.name (c.levelParams, value)
                }
                have hkaMid : stMid.ka.Valid (E.snoc (.def t' v')) := hka.map (.step .refl)
                have ⟨hkEq, _, hka'⟩ := updateDefAccelMeta_valid (st := stMid) (name := c.name)
                  (pos := st.kE.size) hwf' hden' hkaMid
                have hpush' := hkEq.trans hpush
                exact ⟨_, E.snoc (.def t' v'), .step .refl, hwf',
                  hkEq.symm ▸ hden',
                  hpush' ▸ .snoc_small hadm trivial,
                  hka',
                  ⟨rfl, kty, kval, _, htr1, htr2, hpush'⟩,
                  fun _ => .step .refl nofun⟩
  | «theorem» c value =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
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
              obtain ⟨t', _, _, _, _, _, _, hwf', hden', hpush⟩ :=
                checkDecl_theorem_sound hE hkE hka hck
              exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl),
                ⟨kty, kval, htr1, htr2, hpush⟩, fun _ => .step .refl nofun⟩
  | «opaque» c value isUnsafe =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hu : isUnsafe with
    | true => simp [hu] at h
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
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
                obtain ⟨t', _, hwf', hden', hpush⟩ :=
                  checkDecl_opaque_sound hE hkE hka hck
                exact ⟨_, E.snoc (.opaque t'), .step .refl, hwf', hden',
                  hpush ▸ .snoc_small hadm trivial, hka.map (.step .refl),
                  ⟨rfl, kty, kval, htr1, htr2, hpush⟩, fun _ => .step .refl nofun⟩
  | quot c kind =>
    unfold stepRawDecl at h; dsimp +zetaHave only at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases hlp : checkLevelParamsUnique c.levelParams with
    | error _ => rw [hlp] at h; cases h
    | «ok» _ =>
      rw [hlp] at h; dsimp only at h
      cases kind with
      | type =>
        dsimp only at h
        cases hnl : (c.levelParams.length == 1) with
        | false => rw [hnl] at h; simp at h
        | true =>
          rw [hnl] at h; simp only [↓reduceIte] at h
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            have hnlEq : c.levelParams.length = 1 := beq_iff_eq.mp hnl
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
                    set stMid : RawState := { st with kE := kE', table := st.table.insert c.name (.quot st.kE.size .type) }
                    cases htr : translateExportExpr stMid c.levelParams List.nil false none 0 c.type with
                    | error _ => rw [htr] at h; cases h
                    | «ok» kty =>
                      rw [htr] at h; dsimp only at h
                      split at h
                      · rename_i htyck
                        injection h with hst'; subst hst'
                        obtain ⟨ηeq, _, hwf', hden', hpush⟩ := checkDecl_quot_sound hE hkE hck
                        have hka' : stMid.ka.Valid (E.snoc (.quot ηeq)) := hka.map (.step .refl)
                        have htyck' : checkKTermType stMid.fuel stMid.kE stMid.ka c.levelParams.length
                            (.head (.quot st.kE.size .type (FLevel.params c.levelParams.length))) kty = true := by
                          simpa [hnlEq, stMid, exportQuotKindToK] using htyck
                        obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hwf' hden' hka' htyck'
                        exact ⟨_, E.snoc (.quot ηeq), .step .refl, hwf', hden',
                          hpush ▸ .snoc_small hadm trivial, hka',
                          ⟨hnlEq, ⟨eqPos, hpush⟩, st.kE.size, kty, e', ty', u, htr, hde, hdt, hts, het⟩,
                          fun _ => .step .refl nofun⟩
                      · cases h
              | _ => rw [hget] at h; cases h
      | ctor | lift | ind =>
        dsimp only at h
        split at h
        · rename_i hnl
          have hnlEq : c.levelParams.length = _ := beq_iff_eq.mp hnl
          cases hfr : checkFreshNames st.table (c.name :: List.nil) with
          | error _ => rw [hfr] at h; cases h
          | «ok» _ =>
            rw [hfr] at h; dsimp only at h
            cases hget : st.table.get? `Quot with
            | none => rw [hget] at h; cases h
            | some b =>
              cases b with
              | quot pos qk =>
                cases qk with
                | type =>
                  rw [hget] at h; simp only at h
                  split at h
                  · cases h
                  · rename_i kty htr
                    split at h
                    · rename_i htyck
                      injection h with hst'; subst hst'
                      rw [← hnlEq] at htyck
                      obtain ⟨e', ty', u, hde, hdt, hts, het⟩ := checkKTermType_sound hE hkE hka htyck
                      exact ⟨_, E, .refl, hE, hkE, hadm, hka,
                        ⟨hnlEq, rfl, pos, kty, e', ty', u, htr, hde, hdt, hts, het⟩,
                        fun _ => .refl⟩
                    · cases h
                | _ => rw [hget] at h; cases h
              | _ => rw [hget] at h; cases h
        · cases h
  | «inductive» types ctors recNames =>
    unfold stepRawDecl at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw_eq_error] at h
    cases han : analyzeRawInductive st types ctors recNames with
    | error _ => rw [han] at h; cases h
    | «ok» res =>
      rcases res with ⟨kI, metaOrders, boundRecs⟩
      rw [han] at h; dsimp only at h
      cases hfr : checkFreshNames st.table _ with
      | error _ => rw [hfr] at h; cases h
      | «ok» _ =>
        rw [hfr] at h; dsimp only at h
        cases hck : checkDecl st.fuel st.kE (KDecl.inductive kI) st.ka with
        | none => rw [hck] at h; cases h
        | some kE' =>
          rw [hck] at h; dsimp only at h
          set stMid : RawState := {
            st with
            kE := kE'
            table := (insertIndBindings st.table st.ctorOrders st.kE.size types metaOrders boundRecs).1
            ctorOrders := (insertIndBindings st.table st.ctorOrders st.kE.size types metaOrders boundRecs).2
          }
          cases hpost1 : checkIndTypesPost stMid st.kE.size kI.nlevels 0 types with
          | error _ => rw [hpost1] at h; cases h
          | «ok» _ =>
            rw [hpost1] at h; dsimp only at h
            cases hpost2 : checkIndCtorsPost stMid st.kE.size kI.nlevels ctors with
            | error _ => rw [hpost2] at h; cases h
            | «ok» _ =>
              rw [hpost2] at h; dsimp only at h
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
                have hkaMid : stMid.ka.Valid (E.snoc entry) := hka.map (.step .refl)
                have hTys := checkIndTypesPost_sound (st' := stMid) hwf' hden' hkaMid hpost1
                have hCtors := checkIndCtorsPost_sound (st' := stMid) hwf' hden' hkaMid hpost2
                have ⟨hkEq, htEq, hka'⟩ :=
                  updateIndAccelMetaList_valid (st := stMid) (pos := st.kE.size) (types := types) hwf' hden' hkaMid
                exact ⟨_, E.snoc entry, .step .refl, hwf',
                  hkEq.symm ▸ hden',
                  hkEq.symm ▸ hadm' hadm,
                  hka',
                  ⟨kI, stMid, hpush, hkEq, htEq,
                    fun s ty hs => by simpa using hTys s ty hs,
                    hCtors⟩,
                  fun _ => .step .refl hnoAx⟩
              | _ => cases hmatch

/-- Step-by-step certification witness for a raw `Export.Decl` stream. -/
inductive RawStreamCertified : RawState → RawState → List Export.Decl → {ζ : Sigs} → Env ζ → Prop where
  | nil {ζ : Sigs} {E : Env ζ} {st : RawState} :
    RawStreamCertified st st List.nil E
  | cons {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
      {st₀ st₁ st₂ : RawState} {d : Export.Decl} {ds : List Export.Decl}
      (_ : E₀.as ⟶ E₁.as) (_ : E₁.as ⟶ E₂.as)
      (hcert : RawDeclCertified st₀ st₁ d E₁)
      (hrest : RawStreamCertified st₁ st₂ ds E₂) :
    RawStreamCertified st₀ st₂ (d :: ds) E₂

private theorem forallEnv_trans {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {p₁ : Env.Prefix E₀ E₁} {p₂ : Env.Prefix E₁ E₂}
    (h₁ : Env.Prefix.ForallEnv p p₁) (h₂ : Env.Prefix.ForallEnv p p₂) :
    Env.Prefix.ForallEnv p (p₁.trans p₂) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hx ih => exact .step (ih h₁) hx

/-- Stream soundness from any valid `RawState`: every accepted list of raw `Export.Decl`s
extends `E₀` to a well-formed, `KEnvAdmissible` logical environment `E₁`, preserves `KAccel.Valid`,
adds no logical axioms if no raw axioms were submitted, and certifies every declaration in `ds`. -/
theorem checkRawDeclsFrom_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {st₀ st₁ : RawState}
    {ds : List Export.Decl}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes st₀.kE E₀)
    (hadm₀ : KEnvAdmissible st₀.kE E₀) (hka₀ : st₀.ka.Valid E₀)
    (h : checkRawDeclsFrom st₀ ds = .ok st₁) :
    ∃ (ζ₁ : Sigs) (E₁ : Env ζ₁) (pre : E₀.as ⟶ E₁.as),
      EnvWF E₁ ∧
      KEnv.Denotes st₁.kE E₁ ∧
      KEnvAdmissible st₁.kE E₁ ∧
      st₁.ka.Valid E₁ ∧
      (ds.all (fun d => !isRawAxiom d) = true → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) ∧
      RawStreamCertified st₀ st₁ ds E₁ := by
  induction ds generalizing ζ₀ E₀ st₀ with
  | nil =>
    simp only [checkRawDeclsFrom, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨ζ₀, E₀, .refl, hE₀, hkE₀, hadm₀, hka₀, fun _ => .refl, .nil⟩
  | cons d ds ih =>
    simp only [checkRawDeclsFrom, Bind.bind, Except.bind] at h
    cases hd : stepRawDecl st₀ d with
    | error _ => rw [hd] at h; cases h
    | «ok» stMid =>
      rw [hd] at h; dsimp only at h
      obtain ⟨ζMid, EMid, pre₁, hEMid, hkMid, hadmMid, hkaMid, hcert, hnoAx₁⟩ :=
        stepRawDecl_sound hE₀ hkE₀ hadm₀ hka₀ hd
      obtain ⟨ζ₁, E₁, pre₂, hE₁, hk₁, hadm₁, hka₁, hnoAx₂, hrest⟩ :=
        ih hEMid hkMid hadmMid hkaMid h
      refine ⟨ζ₁, E₁, pre₁.trans pre₂, hE₁, hk₁, hadm₁, hka₁, ?_, .cons pre₁ pre₂ hcert hrest⟩
      intro hall
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
      exact forallEnv_trans (hnoAx₁ hall.1) (hnoAx₂ hall.2)

/-- Headline raw-stream soundness from the initial internal-`PUnit` state: every raw
`Export.Decl` stream accepted by `checkRawDecls fuel ds = .ok st` produces a well-formed,
`KEnvAdmissible` logical environment `E` extending `punitEnv`, with valid acceleration table
`st.ka.Valid E`, no logical axioms when `ds` contains no raw axioms, and every declaration
certified. -/
theorem checkRawDecls_sound {fuel : Nat} {ds : List Export.Decl} {st : RawState}
    (h : checkRawDecls fuel ds = .ok st) :
    ∃ (ζ : Sigs) (E : Env ζ) (pre : punitEnv.as ⟶ E.as),
      EnvWF E ∧
      KEnv.Denotes st.kE E ∧
      KEnvAdmissible st.kE E ∧
      st.ka.Valid E ∧
      (ds.all (fun d => !isRawAxiom d) = true → Env.Prefix.ForallEnv (fun _ e => ¬ IsAxiom e) pre) ∧
      RawStreamCertified (RawState.initial fuel) st ds E :=
  checkRawDeclsFrom_sound punitEnv_wf (punitEnv_kEnv_denotes fuel)
    (punitEnv_admissible fuel) (punitEnv_ka_valid fuel) h

end Metalean.Checker.Value
