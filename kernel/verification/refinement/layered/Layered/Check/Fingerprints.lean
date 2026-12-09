import Layered.Check.InputShape
import Layered.Check.MapSpec
import Layered.Check.EnvInsert
import Layered.Check.NativeFrame
import LeapRefinement.EndStatement.Statement

/-!
# Structural fingerprints of an input

The structural fingerprint of each name, universe, constant identity and expression of an input (`NameFp`, `LevelFp`, `ConstantFp`, `ExprFp`), the validity of a fingerprint cache (`FingerprintsValidFor`), its transport along inputs that agree on the cells a fingerprint reads (`FingerprintsAgree`), and the soundness of the fingerprint loops: `fingerprint_of` writes only the caches and keeps them valid on either verdict, and `forget_fingerprints` resets them to valid empty caches.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (arenaCell arenaLen)
open Layered.Terms Layered.Check

namespace Layered.Check

/-! #### Structural Fingerprint Specifications (`ConstantFp`, `NameFp`, `LevelFp`, `ExprFp`) -/

/-- Exact structural fingerprint of a constant's `declaration_identity`
(`declaration/identical.rs:201-215`). -/
def ConstantFp (inp : parse.Input) (n : U32) (h : U128) : Prop :=
  ∃ di : parse.DeclarationIdentity,
    parse.views.Input.declaration_identity inp n = Result.ok (some di) ∧
    match di.module with
    | .Native module =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 40#u64
        let s ← core.str.Str.as_bytes module
        let h0 ← declaration.identical.absorb_bytes i s
        let i1 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i1) = Result.ok h
    | .Local slot =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 41#u64
        let i1 ← lift (UScalar.cast .U64 slot)
        let h0 ← declaration.identical.absorb i i1
        let i2 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i2) = Result.ok h

/-- Exact structural fingerprint of a universe-parameter `Name` by its `NameKey` components
(`declaration/identical.rs:217-243`). -/
inductive NameFp (ev : env.Environment) : U32 → U128 → Prop where
  | root {n h} :
      env.Environment.name_key ev n = Result.ok .Root →
      declaration.identical.absorb declaration.identical.SEED 30#u64 = Result.ok h →
      NameFp ev n h
  | str {n p s hp h} :
      env.Environment.name_key ev n = Result.ok (.Str p s) →
      NameFp ev p hp →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 31#u64
        let i2 ← declaration.identical.absorb_wide i hp
        let s3 ← lift (alloc.sync.Arc.deref s)
        let s4 ← core.str.Str.as_bytes s3
        declaration.identical.absorb_bytes i2 s4) = Result.ok h →
      NameFp ev n h
  | num {n p k hp h} :
      env.Environment.name_key ev n = Result.ok (.Num p k) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 32#u64
        let i3 ← declaration.identical.absorb_wide i1 hp
        declaration.identical.absorb_nat i3 k) = Result.ok h →
      NameFp ev n h

/-- Exact structural fingerprint of a universe level handle (`declaration/identical.rs:244-272`). -/
inductive LevelFp (t : term.Terms) (ev : env.Environment) : U32 → U128 → Prop where
  | zero {l h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok .Zero →
      declaration.identical.absorb declaration.identical.SEED 0#u64 = Result.ok h →
      LevelFp t ev l h
  | param {l p hp h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Param p) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 1#u64
        declaration.identical.absorb_wide i1 hp) = Result.ok h →
      LevelFp t ev l h
  | succ {l a ha h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Succ a) →
      LevelFp t ev a ha →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 2#u64
        declaration.identical.absorb_wide i1 ha) = Result.ok h →
      LevelFp t ev l h
  | max {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Max a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 3#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h
  | imax {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.IMax a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 4#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h

/-- Exact structural fold of a `Const`'s universe arguments (`declaration/identical.rs:277-281`). -/
inductive ConstArgsFp (t : term.Terms) (ev : env.Environment) : List U32 → U128 → U128 → Prop where
  | nil {h} : ConstArgsFp t ev List.nil h h
  | cons {u us h₀ hu h₁ h₂} :
      LevelFp t ev u hu →
      declaration.identical.absorb_wide h₀ hu = Result.ok h₁ →
      ConstArgsFp t ev us h₁ h₂ →
      ConstArgsFp t ev (u :: us) h₀ h₂

/-- Exact structural fingerprint of an expression handle (`declaration/identical.rs:283-331`). -/
inductive ExprFp (inp : parse.Input) : U32 → U128 → Prop where
  | bound {e idx h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Bound idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 10#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | free {e idx h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Free idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 11#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | sort {e l hl h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Sort l)) →
      LevelFp inp.t inp.env l hl →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 12#u64
        declaration.identical.absorb_wide i2 hl) = Result.ok h →
      ExprFp inp e h
  | const {e n us sl hc h₀ h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Const n us)) →
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok sl →
      ConstantFp inp n hc →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 13#u64
        let i1 ← declaration.identical.absorb_wide i hc
        let i3 ← lift (UScalar.cast .U64 (Slice.len sl))
        declaration.identical.absorb i1 i3) = Result.ok h₀ →
      ConstArgsFp inp.t inp.env sl.val h₀ h →
      ExprFp inp e h
  | app {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.App a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 14#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | lam {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Lam a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 15#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | pi {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Pi a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 16#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | letE {e a b c ha hb hc h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Let a b c)) →
      ExprFp inp a ha → ExprFp inp b hb → ExprFp inp c hc →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 17#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        let i6 ← declaration.identical.absorb_wide i4 hb
        declaration.identical.absorb_wide i6 hc) = Result.ok h →
      ExprFp inp e h
  | proj {e n idx a hn ha h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Proj n idx a)) →
      ConstantFp inp n hn → ExprFp inp a ha →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 18#u64
        let i4 ← declaration.identical.absorb_wide i3 hn
        let i5 ← lift (UScalar.cast .U64 idx)
        let i6 ← declaration.identical.absorb i4 i5
        declaration.identical.absorb_wide i6 ha) = Result.ok h →
      ExprFp inp e h
  | nat {e n h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Nat n)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 19#u64
        let bu ← lift (alloc.sync.Arc.deref n)
        declaration.identical.absorb_nat i2 bu) = Result.ok h →
      ExprFp inp e h
  | str {e s h} :
      verified_arena.Arena.try_get inp.t.scope (UScalar.cast .Usize e) =
        Result.ok (some (.Str s)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 20#u64
        let s4 ← lift (alloc.sync.Arc.deref s)
        let s5 ← alloc.string.String.as_str s4
        let s6 ← core.str.Str.as_bytes s5
        declaration.identical.absorb_bytes i2 s6) = Result.ok h →
      ExprFp inp e h

/-- Determinism of `ConstantFp`. -/
theorem ConstantFp.det {inp : parse.Input} {n : U32} {h₁ h₂ : U128}
    (h1 : ConstantFp inp n h₁) (h2 : ConstantFp inp n h₂) : h₁ = h₂ := by
  obtain ⟨di1, hd1, hf1⟩ := h1
  obtain ⟨di2, hd2, hf2⟩ := h2
  have hdi : di1 = di2 := Option.some.inj (Result.ok_injective (hd1.symm.trans hd2))
  subst hdi
  cases hm : di1.module with
  | Native m =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)
  | Local s =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)

/-- Determinism of `NameFp`. -/
theorem NameFp.det {ev : env.Environment} {n : U32} {h₁ h₂ : U128}
    (h1 : NameFp ev n h₁) (h2 : NameFp ev n h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | root hk hf =>
    cases h2 with
    | root _ hf2 => exact Result.ok_injective (hf.symm.trans hf2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | str hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | num hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)

/-- Determinism of `LevelFp`. -/
theorem LevelFp.det {t : term.Terms} {ev : env.Environment} {l : U32} {h₁ h₂ : U128}
    (h1 : LevelFp t ev l h₁) (h2 : LevelFp t ev l h₂) : h₁ = h₂ := by
  sorry

/-- Determinism of `ConstArgsFp`. -/
theorem ConstArgsFp.det {t : term.Terms} {ev : env.Environment} {us : List U32} {h₀ h₁ h₂ : U128}
    (h1 : ConstArgsFp t ev us h₀ h₁) (h2 : ConstArgsFp t ev us h₀ h₂) : h₁ = h₂ := by
  sorry

/-- Determinism of `ExprFp`. -/
theorem ExprFp.det {inp : parse.Input} {e : U32} {h₁ h₂ : U128}
    (h1 : ExprFp inp e h₁) (h2 : ExprFp inp e h₂) : h₁ = h₂ := by
  sorry

/-- Structural fingerprint agreement (works for both unpacked and mapped inputs): `inp₂` agrees
with `inp₁` on every occupied node/level/name-key read and every defined `declaration_identity`. -/
def FingerprintsAgree (inp₁ inp₂ : parse.Input) : Prop :=
  (∀ (e : U32) nd, verified_arena.Arena.try_get inp₁.t.scope (UScalar.cast .Usize e) = Result.ok (some nd) →
    verified_arena.Arena.try_get inp₂.t.scope (UScalar.cast .Usize e) = Result.ok (some nd)) ∧
  (∀ (l : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₁.t.u.levels (UScalar.cast .Usize l) = Result.ok u →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₂.t.u.levels (UScalar.cast .Usize l) = Result.ok u) ∧
  (∀ n k, env.Environment.name_key inp₁.env n = Result.ok k →
    env.Environment.name_key inp₂.env n = Result.ok k) ∧
  (∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
    parse.views.Input.declaration_identity inp₂ n = Result.ok (some d))

theorem FingerprintsAgree.refl (inp : parse.Input) : FingerprintsAgree inp inp :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem FingerprintsAgree.trans {a b c : parse.Input}
    (h1 : FingerprintsAgree a b) (h2 : FingerprintsAgree b c) : FingerprintsAgree a c :=
  ⟨fun e nd h => h2.1 e nd (h1.1 e nd h),
   fun l u h => h2.2.1 l u (h1.2.1 l u h),
   fun n k h => h2.2.2.1 n k (h1.2.2.1 n k h),
   fun n d h => h2.2.2.2 n d (h1.2.2.2 n d h)⟩

theorem FingerprintsAgree.of_arenaExtends {inp₁ inp₂ : parse.Input}
    (hN : TermArenasExtend inp₁.t.scope inp₂.t.scope)
    (hL : ArenaExtends inp₁.t.u.levels inp₂.t.u.levels)
    (hK : ArenaExtends inp₁.env.name_keys inp₂.env.name_keys)
    (hwN1 : TermStoreWF inp₁.t.scope) (hwN2 : TermStoreWF inp₂.t.scope)
    (_hwL1 : InMemoryArenaWF inp₁.t.u.levels) (_hwL2 : InMemoryArenaWF inp₂.t.u.levels)
    (_hwK1 : InMemoryArenaWF inp₁.env.name_keys) (_hwK2 : InMemoryArenaWF inp₂.env.name_keys)
    (hId : ∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
      parse.views.Input.declaration_identity inp₂ n = Result.ok (some d)) :
    FingerprintsAgree inp₁ inp₂ := by
  sorry

theorem ConstantFp.mono {inp₁ inp₂ : parse.Input} {n : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (hc : ConstantFp inp₁ n h) : ConstantFp inp₂ n h := by
  obtain ⟨di, hdi, hf⟩ := hc
  exact ⟨di, ha.2.2.2 n di hdi, hf⟩

theorem NameFp.mono {ev₁ ev₂ : env.Environment} {n : U32} {h : U128}
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hn : NameFp ev₁ n h) : NameFp ev₂ n h := by
  induction hn with
  | root hk hf => exact .root (hK _ _ hk) hf
  | str hk _ hf ih => exact .str (hK _ _ hk) ih hf
  | num hk _ hf ih => exact .num (hK _ _ hk) ih hf

theorem LevelFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {l : U32} {h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hl : LevelFp t₁ ev₁ l h) : LevelFp t₂ ev₂ l h := by
  sorry

theorem ConstArgsFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {us : List U32} {h₀ h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (ha : ConstArgsFp t₁ ev₁ us h₀ h) : ConstArgsFp t₂ ev₂ us h₀ h := by
  sorry

theorem ExprFp.mono {inp₁ inp₂ : parse.Input} {e : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (he : ExprFp inp₁ e h) : ExprFp inp₂ e h := by
  sorry

/-- **Real Structural Cache Validity (`FingerprintsValidFor`):**
every cached entry in `f.{constants, names, levels, exprs}` equals the genuine structural
128-bit fingerprint (`ConstantFp` / `NameFp` / `LevelFp` / `ExprFp`) of its handle in `inp`. -/
def FingerprintsValidFor (inp : parse.Input) (f : declaration.identical.Fingerprints) : Prop :=
  (∀ n h, fxGetU32 f.constants n = some h → ConstantFp inp n h) ∧
  (∀ n h, fxGetU32 f.names n = some h → NameFp inp.env n h) ∧
  (∀ l h, fxGetU32 f.levels l = some h → LevelFp inp.t inp.env l h) ∧
  (∀ e h, fxGetU32 f.exprs e = some h → ExprFp inp e h)

theorem FingerprintsValidFor.empty {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok f) :
    FingerprintsValidFor inp f := by
  unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨hm, hhm, hdef⟩ := bind_eq_ok hdef
  simp only [hhm, bind_ok] at hdef
  cases Result.ok_injective hdef
  have hEmpty : ∀ k h, fxGetU32 hm k = some h → False := by
    intro k h hk
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    simp [fxGetU32, KernelModel.FiniteMap.empty] at hk
  exact ⟨fun n h hk => (hEmpty n h hk).elim,
    fun n h hk => (hEmpty n h hk).elim,
    fun l h hk => (hEmpty l h hk).elim,
    fun e h hk => (hEmpty e h hk).elim⟩

theorem FingerprintsValidFor.mono {inp₁ inp₂ : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp₁ f) (hagree : FingerprintsAgree inp₁ inp₂) :
    FingerprintsValidFor inp₂ f :=
  ⟨fun n h hk => (hf.1 n h hk).mono hagree,
   fun n h hk => (hf.2.1 n h hk).mono hagree.2.2.1,
   fun l h hk => (hf.2.2.1 l h hk).mono hagree.2.1 hagree.2.2.1,
   fun e h hk => (hf.2.2.2 e h hk).mono hagree⟩

/-- Elimination lemma: any cached expression fingerprint in a valid `Fingerprints` cache
satisfies `ExprFp inp e h`. -/
theorem FingerprintsValidFor.elim_expr {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp f) {e : U32} {h : U128}
    (hk : fxGetU32 f.exprs e = some h) : ExprFp inp e h := by
  sorry

/-- `declaration_identity` depends only on `env.decls` and `views.{owners, base, identities}`. -/
theorem declaration_identity_congr {a b : parse.Input} (n : U32)
    (hd : a.env.decls = b.env.decls)
    (how : a.views.owners = b.views.owners)
    (hba : a.views.base = b.views.base)
    (hid : a.views.identities = b.views.identities) :
    parse.views.Input.declaration_identity a n = parse.views.Input.declaration_identity b n := by
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, how, hba, hid]

/-! ### 5. Structural Fingerprint Soundness (`fingerprint_of` and `forget_fingerprints`) -/

private theorem fx_get_eq (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 m k = Result.ok (fxGetU32 m k) := by
  simpa [fxGetU32] using
    hashmap_get rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher core.cmp.EqU32
      U32.Insts.CoreHashHash (f := id) (fun _ => rfl) U32.Insts.CoreHashHash lawfulEq_u32 m k

private theorem fx_index_some {m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128}
    (h : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k = Result.ok v) :
    fxGetU32 m k = some v := by
  unfold std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at h
  rw [fx_get_eq, bind_ok] at h
  cases hfg : fxGetU32 m k with
  | none => rw [hfg] at h; simp at h
  | some w => rw [hfg] at h; cases Result.ok_injective h; rfl

private theorem fx_insert_get {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) (q : U32) :
    fxGetU32 m' q = if q = k then some v else fxGetU32 m q := by
  have hc := hashmap_insert rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 h
  unfold fxGetU32
  rw [hc]
  by_cases hqk : q = k
  · subst hqk
    simp [KernelModel.FiniteMap.put]
  · have hfilt : ∀ (pred f : U32 × U128 → Bool) (l : List (U32 × U128)),
        (∀ x, f x = true → pred x = true) →
        (l.filter pred).find? f = l.find? f := by
      intro pred f l hp
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hph : pred hd with
        | true =>
          simp only [List.filter, hph, List.find?]
          cases f hd with
          | true => rfl
          | false => exact ih
        | false =>
          have hfh : f hd = false := by
            cases hf : f hd with
            | false => rfl
            | true => have := hp hd hf; rw [hph] at this; cases this
          simp only [List.filter, hph, List.find?, hfh]
          exact ih
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.find?,
      decide_eq_false (Ne.symm hqk), hqk, ↓reduceIte]
    exact congrArg (Option.map Prod.snd) (hfilt _ _ m.contents.entries (fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun hxk => hqk (hx.symm.trans hxk)))

private theorem fx_insert_preserves {P : U32 → U128 → Prop}
    {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (hm : ∀ q w, fxGetU32 m q = some w → P q w)
    (hv : P k v)
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) :
    ∀ q w, fxGetU32 m' q = some w → P q w := by
  intro q w hq
  rw [fx_insert_get h q] at hq
  by_cases hqk : q = k
  · subst hqk; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq; exact hv
  · simp only [hqk, ↓reduceIte] at hq; exact hm q w hq

private theorem fingerprints_constant_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {n : U32} {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.constant f inp n = Result.ok (r, f')) :
    FingerprintsValidFor inp f' ∧ (∀ hval, r = .Ok hval → ConstantFp inp n hval) := by
  unfold declaration.identical.Fingerprints.constant at h
  rw [fx_get_eq, bind_ok] at h
  cases hget : fxGetU32 f.constants n with
  | some hv =>
    rw [hget] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hf, fun hval heq => by cases core.result.Result.Ok.inj heq; exact hf.1 n hv hget⟩
  | none =>
    rw [hget] at h
    obtain ⟨odi, hodi, h⟩ := bind_eq_ok h
    cases odi with
    | none =>
      iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hf, fun _ hc => by cases hc⟩
    | some di =>
      cases hmod : di.module with
      | Native module =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hs, hh0, hi1, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩
      | Local slot =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hi1, hh0, hi2, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩

private theorem fingerprints_name_loop_sound {inp : parse.Input} :
    ∀ todo f ev root f',
      ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.name_loop todo f ev root = Result.ok f' →
      FingerprintsValidFor inp f' := by
  partial_induct declaration.identical.Fingerprints.name_loop
  intro loop ih todo f ev root f' hev hf h
  subst hev
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hf
  | some p =>
    rcases p with ⟨n, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∀ td, s = Sum.inl td → FingerprintsValidFor inp f) ∧
        (∀ f1 e1 r1 td1, s = Sum.inr (f1, e1, r1, td1) →
          e1 = inp.env ∧ FingerprintsValidFor inp f1) := by
      cases b with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
      | false =>
        obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
        obtain ⟨pre, hpre, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inr v =>
          cases Result.ok_injective hs
          exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
        | inl _ =>
          obtain ⟨hv, hhv, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨_, hm⟩, hins, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          have hnfp : NameFp inp.env n hv := by
            cases key with
            | Root => exact .root hkey hhv
            | Str p1 s2 =>
              obtain ⟨i, hi, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s3, hs3, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s4, hs4, hhv⟩ := bind_eq_ok hhv
              exact .str hkey (hf.2.1 p1 i1 (fx_index_some hi1))
                (by simp only [hi, hi2, hs3, hs4, hhv, bind_ok])
            | Num p1 k =>
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i3, hi3, hhv⟩ := bind_eq_ok hhv
              exact .num hkey (hf.2.1 p1 i2 (fx_index_some hi2))
                (by simp only [hi1, hi3, hhv, bind_ok])
          exact ⟨(fun _ hc => by cases hc), fun _ _ _ _ he => by
            obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Sum.inr.inj he)
            obtain ⟨rfl, _⟩ := Prod.mk.inj hrest
            exact ⟨rfl, ⟨hf.1, fx_insert_preserves hf.2.1 hnfp hins, hf.2.2.1, hf.2.2.2⟩⟩⟩
    cases s with
    | inl td => exact ih td f inp.env root f' rfl (hsSpec.1 td rfl) h
    | inr q =>
      rcases q with ⟨f1, e1, r1, td1⟩
      obtain ⟨he1, hf1⟩ := hsSpec.2 f1 e1 r1 td1 rfl
      exact ih td1 f1 e1 r1 f' he1 hf1 h

private theorem fingerprints_name_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.name f inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ NameFp inp.env root hv := by
  unfold declaration.identical.Fingerprints.name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hv1 := fingerprints_name_loop_sound _ f inp.env root f1 rfl hf hf1
  exact ⟨hv1, hv1.2.1 root i (fx_index_some hi)⟩

private theorem fingerprints_level_loop_sound {inp : parse.Input} :
    ∀ todo f f',
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.level_loop todo f inp.t inp.env = Result.ok f' →
      FingerprintsValidFor inp f' := by
  sorry

private theorem fingerprints_level_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.level f inp.t inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ LevelFp inp.t inp.env root hv := by
  sorry

private theorem fingerprints_constant_expr_loop_sound {args : Slice U32} {inp : parse.Input} :
    ∀ f h0 idx f' h1,
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.constant_expr_loop args f inp h0 idx = Result.ok (f', h1) →
      FingerprintsValidFor inp f' ∧ ConstArgsFp inp.t inp.env (args.val.drop idx.val) h0 h1 := by
  sorry

theorem fingerprints_expr_loop_sound {inp : parse.Input} :
    ∀ todo f i root t ev r f',
      i = inp → t = inp.t → ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.expr_loop todo f i root t ev = Result.ok (r, f') →
      FingerprintsValidFor inp f' ∧ (∀ hv, r = .Ok hv → ExprFp inp root hv) := by
  sorry

/-- `fingerprint_of` writes only the fingerprint caches; from a valid entry cache it returns a valid cache on either verdict, and a returned value is the expression's fingerprint at both inputs. -/
theorem fingerprint_of_valid {inp inp' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of inp e = Result.ok (r, inp')) :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    (FingerprintsValidFor inp inp.fingerprints →
      FingerprintsValidFor inp' inp'.fingerprints ∧ (∀ fp, r = .Ok fp → ExprFp inp' e fp ∧ ExprFp inp e fp)) := by
  sorry

/-- `forget_fingerprints` resets the caches to valid empty caches. -/
theorem forget_fingerprints_valid {inp inp' : parse.Input}
    (h : declaration.identical.Input.forget_fingerprints inp = Result.ok inp') :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧ FingerprintsValidFor inp' inp'.fingerprints := by
  unfold declaration.identical.Input.forget_fingerprints at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, FingerprintsValidFor.empty hf⟩

end Layered.Check
