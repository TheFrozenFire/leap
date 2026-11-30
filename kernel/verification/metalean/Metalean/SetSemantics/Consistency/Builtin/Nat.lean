/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Blocks
public import Metalean.Checker.Acceleration.Operations
public import Metalean.SetSemantics.Consistency.Builtin.Bool
public import Metalean.SetSemantics.Consistency.Builtin.Eq
public import Metalean.SetSemantics.Consistency.RelativeSoundness
import Mathlib.Tactic.FinCases

/-!
# Arithmetic transfer for canonical `Nat` (NT1–NT4)

- **NT1**: unique bijection `ν : ℕ ≃ {x // x ∈ N}` with `ν 0 = z` and `ν (n + 1) = s (ν n)`.
- **NT2**: both `Expr.natLit ηN k` and the `ExprDenotes` expansion `N(k)` denote `ν k`.
- **NT3**: `Nat.rec` recursion equations in the model.
- **NT4**: binary function symbol transfer from `NatOpEq`, `BoolOpEq`, or closed recursive
  `Eq`-proofs in `E`.
-/

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace Expr

/-- The η-expanded `Nat.succ` constructor head `λ n : Nat, Nat.succ n` (matching
`(ctorHeadSpec E η 0 1 ![] (Perm.id 1) #t[Expr.nat η]).term`). -/
abbrev natSuccHead {ζ : Sigs} {ℓ n : Nat} (η : Head ζ (.inductive Nat.sig)) : Expr ζ ℓ n :=
  .lam (Expr.nat η) (.ctor η 0 1 ![] ![] ![] ![.var (Fin.last n)])

/-- The `ExprDenotes` numeral expansion `N(k)`: `N(0) = Nat.zero`, `N(k + 1) = C(Nat.succ, []) (N(k))`. -/
@[simp] def natExpansion {ζ : Sigs} {ℓ n : Nat} (η : Head ζ (.inductive Nat.sig)) :
    Nat → Expr ζ ℓ n
  | 0 => Expr.zero η
  | k + 1 => .app (natSuccHead η) (natExpansion η k)

end Expr

namespace Nat

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Nat.sig)}

/-- Semantic interpretation of a canonical `Nat` inductive head (NT1). -/
structure Sem (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig)) : Prop where
  sort_mem : ε (.ind η 0 ![] ![] ![]) ∈ S_ 1
  zero_mem : ε (.ctor η 0 0 ![] ![] ![] ![]) ∈ ε (.ind η 0 ![] ![] ![])
  succ_mem : ∀ x ∈ ε (.ind η 0 ![] ![] ![]),
    ε (.ctor η 0 1 ![] ![] ![] ![x]) ∈ ε (.ind η 0 ![] ![] ![])
  zero_ne_succ : ∀ x ∈ ε (.ind η 0 ![] ![] ![]),
    ε (.ctor η 0 0 ![] ![] ![] ![]) ≠ ε (.ctor η 0 1 ![] ![] ![] ![x])
  succ_inj : ∀ x ∈ ε (.ind η 0 ![] ![] ![]), ∀ y ∈ ε (.ind η 0 ![] ![] ![]),
    ε (.ctor η 0 1 ![] ![] ![] ![x]) = ε (.ctor η 0 1 ![] ![] ![] ![y]) → x = y
  surj : ∀ v ∈ ε (.ind η 0 ![] ![] ![]),
    ∃ n : ℕ, v = Nat.rec (ε (.ctor η 0 0 ![] ![] ![] ![]))
      (fun _ ih => ε (.ctor η 0 1 ![] ![] ![] ![ih])) n

namespace Sem

/-- The canonical embedding `ν : ℕ → ZFSet` of standard natural numbers into the model's `Nat`. -/
def numeral (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig)) : ℕ → ZFSet.{u}
  | 0 => ε (.ctor η 0 0 ![] ![] ![] ![])
  | n + 1 => ε (.ctor η 0 1 ![] ![] ![] ![numeral ε η n])

@[simp] theorem numeral_zero :
    numeral ε η 0 = ε (.ctor η 0 0 ![] ![] ![] ![]) := rfl

@[simp] theorem numeral_succ (n : ℕ) :
    numeral ε η (n + 1) = ε (.ctor η 0 1 ![] ![] ![] ![numeral ε η n]) := rfl

/-- Uniqueness of `ν` (NT1). -/
theorem numeral_unique {f : ℕ → ZFSet.{u}}
    (h0 : f 0 = ε (.ctor η 0 0 ![] ![] ![] ![]))
    (hs : ∀ n, f (n + 1) = ε (.ctor η 0 1 ![] ![] ![] ![f n])) :
    f = numeral ε η := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs n, ih, numeral_succ]

theorem numeral_mem (h : Sem ε η) (n : ℕ) :
    numeral ε η n ∈ ε (.ind η 0 ![] ![] ![]) := by
  induction n with
  | zero => exact h.zero_mem
  | succ n ih => exact h.succ_mem _ ih

theorem numeral_injective (h : Sem ε η) : Function.Injective (numeral ε η) := by
  intro a b hab
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact absurd hab (h.zero_ne_succ _ (h.numeral_mem b))
  | succ a ih =>
    cases b with
    | zero => exact absurd hab.symm (h.zero_ne_succ _ (h.numeral_mem a))
    | succ b =>
      exact congrArg Nat.succ (ih (h.succ_inj _ (h.numeral_mem a) _ (h.numeral_mem b) hab))

theorem numeral_surjective (h : Sem ε η) :
    ∀ v ∈ ε (.ind η 0 ![] ![] ![]), ∃ n : ℕ, v = numeral ε η n := by
  intro v hv
  obtain ⟨n, hn⟩ := h.surj v hv
  refine ⟨n, hn.trans ?_⟩
  clear hn hv v
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- NT1: Bijection `ℕ ≃ {x // x ∈ N}` sending `0 ↦ z` and `n + 1 ↦ s (ν n)`. -/
noncomputable def equiv (h : Sem ε η) : ℕ ≃ {x : ZFSet.{u} // x ∈ ε (.ind η 0 ![] ![] ![])} :=
  Equiv.ofBijective (fun n => ⟨numeral ε η n, h.numeral_mem n⟩)
    ⟨fun _ _ hab => h.numeral_injective (Subtype.ext_iff.mp hab),
      fun ⟨v, hv⟩ => by
        obtain ⟨n, rfl⟩ := h.numeral_surjective v hv
        exact ⟨n, rfl⟩⟩

private theorem recField_instType (hblock : (E.get η).block = Nat.block) {n : Nat}
    (f : Fin (Nat.sig.ctors 0 1).nrecFields) :
    (((E.get η).block.ctors 0 1).recursive f).instantiatedType (E.get η).block η ![] ![]
      (Fin.append ![] ![]) = (Expr.nat η : Expr ζ 0 n) := by
  obtain rfl := Fin.eq_zero f
  rw [hblock]
  simp [RecField.instantiatedType, RecField.instantiatedTelescope, Inductive.sortType,
    Matrix.empty_eq, Expr.nat]

/-- Construct `Nat.Sem` for any model of an environment containing canonical `Nat.block` (NT1). -/
theorem of_model (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block) :
    Sem m.atoms η := by
  have hpub := m.sound.inductivePublic η ![]
  have hatoms : AtomsMap (.refl : ζ ⟶ ζ) m.atoms m.atoms :=
    funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
  have hrules := hpub.rules .refl hatoms
  have hnz : (E.get η).block.level{(![] : Fin 0 → Level 0)}.eval ![] ≠ 0 := by
    simp [hblock, Nat.block]
  have hpack0 : m.atoms (.ctor η 0 0 ![] ![] ![] ![]) =
      entryValue (tagOf (nctors := Nat.sig.nctors) 0 0) (packFin ![] (tuple ![])) :=
    hpub.ctorPack 0 0 ![] ![] ![] hnz (by rw [hblock]; exact nofun) nofun
  have hpack1 : ∀ x ∈ m.atoms (.ind η 0 ![] ![] ![]),
      m.atoms (.ctor η 0 1 ![] ![] ![] ![x]) =
        entryValue (tagOf (nctors := Nat.sig.nctors) 0 1) (packFin ![] (tuple ![x])) := fun x hx =>
    hpub.ctorPack 0 1 ![] ![] ![x] hnz (by rw [hblock]; exact nofun) fun r => by
      obtain rfl := Fin.eq_zero r
      have hty := recField_instType hblock (n := 0) 0
      have hsub : (fun p : Fin 0 => (Expr.var (p.castAdd 0) : Expr ζ 0 0)) = ![] :=
        Subsingleton.elim _ _
      have hsid : (Subst.id : Subst ζ 0 0 0) = Fin.append ![] ![] := Subsingleton.elim _ _
      rw [hsub, hsid, hty]
      simpa [Expr.nat, Expr.denote, Matrix.empty_eq] using hx
  refine
    { sort_mem := by
        have hind := hrules.ind (γ := ![]) (s := 0) (ps₁ := ![]) (ps₂ := ![])
          (is₁ := ![]) (is₂ := ![]) nofun nofun
        simpa! [Env.Prefix.sigs, Head.map, hblock, Nat.block, Expr.denote, Matrix.empty_eq] using
          hind.mem
      zero_mem := by
        have hctor := hrules.ctor (γ := ![]) (s := 0) (c := 0) (ps₁ := ![]) (ps₂ := ![])
          (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) nofun nofun nofun
        simpa! [Env.Prefix.sigs, Head.map, Expr.denote, Matrix.empty_eq] using hctor.mem
      succ_mem := fun x hx => by
        have hrec : ∀ f : Fin (Nat.sig.ctors 0 1).nrecFields,
            m.atoms[![x]] ⊨ (![.var ⟨0, by decide⟩] f : Expr ζ 0 1) ≡ ![.var ⟨0, by decide⟩] f :
              (((E.get η).block.ctors 0 1).recursive f).instantiatedType
                (E.get η).block η ![] ![] (Fin.append ![] ![]) := fun f => by
          obtain rfl := Fin.eq_zero f
          refine ⟨rfl, ?_⟩
          rw [recField_instType hblock 0]
          simpa [Expr.nat, Expr.denote, Matrix.empty_eq] using hx
        have hctor := hrules.ctor (γ := ![x]) (s := 0) (c := 1) (ps₁ := ![]) (ps₂ := ![])
          (fds₁ := ![]) (fds₂ := ![])
          (recFds₁ := ![.var ⟨0, by decide⟩]) (recFds₂ := ![.var ⟨0, by decide⟩])
          nofun nofun (by simpa [Env.Prefix.sigs, Head.map] using hrec)
        simpa! [Env.Prefix.sigs, Head.map, Expr.denote, Matrix.empty_eq, Fin.const_fin_one] using
          hctor.mem
      zero_ne_succ := fun x hx heq => by
        rw [hpack0, hpack1 x hx] at heq
        have hc : (0 : Fin 2) = 1 := entryValue_packFin_inj heq
        exact absurd hc (by decide)
      succ_inj := fun x hx y hy heq => by
        rw [hpack1 x hx, hpack1 y hy] at heq
        have ⟨_, hrec⟩ := entryValue_packFin_eq_fields heq
        exact congrFun hrec 0
      surj := fun v hv => by
        revert hv
        refine WellFounded.induction
          (C := fun v => v ∈ m.atoms (.ind η 0 ![] ![] ![]) →
            ∃ n : ℕ, v = Nat.rec (m.atoms (.ctor η 0 0 ![] ![] ![] ![]))
              (fun _ ih => m.atoms (.ctor η 0 1 ![] ![] ![] ![ih])) n)
          (InvImage.wf ZFSet.rank Ordinal.lt_wf) v ?_
        intro v ih hv
        obtain ⟨c, vfds, vrecFds, _, hrec, _, hvEq⟩ :=
          hpub.posDecode 0 ![] ![] v hnz (by rw [hblock]; exact nofun) hv
        fin_cases c
        · refine ⟨0, ?_⟩
          simp [hvEq, hpack0, Subsingleton.elim vfds ![], Subsingleton.elim vrecFds ![]]
        · dsimp only at vfds vrecFds hrec hvEq
          have hw : vrecFds 0 ∈ m.atoms (.ind η 0 ![] ![] ![]) := by
            have hr : vrecFds 0 ∈ m.atoms[Fin.append ![] vfds]⟦
                (((E.get η).block.ctors 0 1).recursive 0).instantiatedType (E.get η).block η ![]
                  (fun p => Expr.var (Fin.castAdd 0 p)) Subst.id⟧ := hrec 0
            have hty := recField_instType hblock (n := 0) 0
            have hsub : (fun p : Fin 0 => (Expr.var (p.castAdd 0) : Expr ζ 0 0)) = ![] :=
              Subsingleton.elim _ _
            have hsid : (Subst.id : Subst ζ 0 0 0) = Fin.append ![] ![] := Subsingleton.elim _ _
            rw [hsub, hsid, hty] at hr
            simpa [Expr.nat, Expr.denote, Matrix.empty_eq] using hr
          have hrank : ZFSet.rank (vrecFds 0) < ZFSet.rank v := by
            rw [hvEq]
            exact rank_lt_entryValue_rec _ vfds vrecFds 0
          obtain ⟨n, hn⟩ := ih (vrecFds 0) hrank hw
          refine ⟨n + 1, ?_⟩
          have hvrec : vrecFds = ![vrecFds 0] := by
            funext i; obtain rfl := Fin.eq_zero i; rfl
          rw [hvEq, Subsingleton.elim vfds ![], hvrec, hn]
          exact (hpack1 _ (hn ▸ hw)).symm }

/-! ## NT2: Literals and `ExprDenotes` expansion -/

/-- NT2a: `Expr.natLit η k` denotes `ν k`. -/
@[simp] theorem denote_natLit {n : Nat} (γ : Slots.{u} n) (k : ℕ) :
    ε[γ]⟦Expr.natLit η k⟧ = numeral ε η k := by
  induction k with
  | zero => simp [Expr.natLit, Expr.zero, Expr.denote, Matrix.empty_eq]
  | succ k ih =>
    simp [Expr.natLit, Expr.succ, Expr.denote, Matrix.empty_eq, ih, Fin.const_fin_one]

/-- NT2b: The `ExprDenotes` expansion `N(k)` built with the η-expanded `Nat.succ` head
also denotes `ν k`. -/
@[simp] theorem denote_natExpansion (h : Sem ε η) {n : Nat} (γ : Slots.{u} n) (k : ℕ) :
    ε[γ]⟦Expr.natExpansion η k⟧ = numeral ε η k := by
  induction k with
  | zero => simp [Expr.natExpansion, Expr.zero, Expr.denote, Matrix.empty_eq]
  | succ k ih =>
    simp only [Expr.natExpansion, Expr.natSuccHead, Expr.denote, ih, Matrix.empty_eq]
    rw [Aczel.app_lam (h.numeral_mem k)]
    simp [Expr.denote, Fin.const_fin_one]

end Sem

/-! ## NT3: `Nat.rec` recursion equations in the model -/

section Recursor

/-- The recursor atom on `Nat` for motive `motive`, base case `base`, step case `step`,
at elimination level `l`. -/
def recVal (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig)) (l : Level 0)
    (motive base step x : ZFSet.{u}) : ZFSet.{u} :=
  ε (.recr η (.inl 0) ![] l ![] (fun _ => motive)
    (fun s c => match s with
      | .inl _ => Fin.cases base (fun _ => step) c
      | .inr a => Fin.elim0 a)
    ![] x)

private theorem nat_recAllowed (l : Level 0) :
    (Nat.block (ζ := ζ)).RecAllowed ![] l :=
  .inr (Level.le_imax_iff.mpr fun _ h => by simp at h)

private theorem rec_premises (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun x => Aczel.pi (Aczel.app motive x)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![x])))))
    {n : Nat} (γ : Slots.{u} (n + 3))
    (hγ0 : γ ⟨0, by omega⟩ = motive) (hγ1 : γ ⟨1, by omega⟩ = base)
    (hγ2 : γ ⟨2, by omega⟩ = step) :
    let ms : Nat.sig.SortIdx → Expr ζ 0 (n + 3) := fun _ => .var ⟨0, by omega⟩
    let mins : (t : Nat.sig.SortIdx) → Fin (Nat.sig.allNctors t) → Expr ζ 0 (n + 3) :=
      fun t c => match t with
        | .inl _ => Fin.cases (.var ⟨1, by omega⟩) (fun _ => .var ⟨2, by omega⟩) c
        | .inr a => Fin.elim0 a
    (∀ t, m.atoms[γ] ⊨ ms t ≡ ms t : E.allMotiveType η ![] ![] l t) ∧
    (∀ t c, m.atoms[γ] ⊨ mins t c ≡ mins t c : E.allCaseFnType η ![] ![] ms t c) := by
  intro ms mins
  constructor
  · intro t
    cases t with
    | inr a => exact Fin.elim0 a
    | inl s =>
      obtain rfl := Fin.eq_zero s
      refine ⟨rfl, ?_⟩
      change γ ⟨0, by omega⟩ ∈ m.atoms[γ]⟦(E.get η).block.motiveType η ![] ![] l 0⟧
      rw [hγ0, hblock]
      simpa [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele,
        Inductive.sortType, Ctx.pi, Expr.denote, Matrix.empty_eq] using hmotive
  · intro t c
    cases t with
    | inr a => exact Fin.elim0 a
    | inl s =>
      obtain rfl := Fin.eq_zero s
      fin_cases c
      · refine ⟨rfl, ?_⟩
        change γ ⟨1, by omega⟩ ∈ m.atoms[γ]⟦(E.get η).block.caseFnType η ![] ![] ms 0 0⟧
        rw [hγ1, hblock]
        have hγ0' : γ 0 = motive := hγ0
        simpa [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
          Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
          Ctor.recursiveFieldTeleAux, Ctor.ihTele, Inductive.motiveResult, Ctx.pi,
          Tele.foldr, Expr.denote, Matrix.empty_eq, ms, hγ0'] using hbase
      · refine ⟨rfl, ?_⟩
        change γ ⟨2, by omega⟩ ∈ m.atoms[γ]⟦(E.get η).block.caseFnType η ![] ![] ms 0 1⟧
        rw [hγ2, hblock]
        have hγ0' : γ 0 = motive := hγ0
        have hsn1 : ∀ x : ZFSet.{u}, Slots.snoc γ x (Fin.natAdd (n + 3) (0 : Fin 1)) = x := fun x => by
          have : Fin.natAdd (n + 3) (0 : Fin 1) = Fin.last (n + 3) := by ext; simp
          simp [Slots.snoc, this]
        have hsn2 : ∀ x y : ZFSet.{u},
            (fun i : Fin 1 => Slots.snoc (Slots.snoc γ x) y (Fin.natAdd (n + 3) i.castSucc)) = ![x] :=
          fun x y => by
            funext i; obtain rfl := Fin.eq_zero i
            have : Fin.natAdd (n + 3) (0 : Fin 2) = (Fin.last (n + 3)).castSucc := by ext; simp
            simp [Slots.snoc, this]
        simpa! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
          Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
          Ctor.recursiveFieldTeleAux, Ctor.ihTele, Ctor.ihType, Ctor.ihTypeWith,
          RecField.ihType, CtorSig.fieldRecursive, CtorSig.caseRecursive,
          RecField.instantiatedType, RecField.instantiatedTelescope, RecField.instantiatedIndices,
          Inductive.motiveResult, Inductive.sortType, Ctx.pi, Tele.foldr, Expr.denote,
          Matrix.empty_eq, Fin.const_fin_one, ms, hγ0', hsn1, hsn2] using hstep

/-- NT3a: `Nat.rec` on `0` equals `base`. -/
theorem recVal_zero (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun x => Aczel.pi (Aczel.app motive x)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![x]))))) :
    recVal m.atoms η l motive base step (Nat.Sem.numeral m.atoms η 0) = base := by
  have hatoms : AtomsMap (.refl : ζ ⟶ ζ) m.atoms m.atoms :=
    funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
  have hrules := m.sound.inductiveRules η ![] .refl hatoms
  let ms : Nat.sig.SortIdx → Expr ζ 0 3 := fun _ => .var ⟨0, by decide⟩
  let mins : (t : Nat.sig.SortIdx) → Fin (Nat.sig.allNctors t) → Expr ζ 0 3 :=
    fun t c => match t with
      | .inl _ => Fin.cases (.var ⟨1, by decide⟩) (fun _ => .var ⟨2, by decide⟩) c
      | .inr a => Fin.elim0 a
  have ⟨hms, hmins⟩ := rec_premises m hblock l hmotive hbase hstep (n := 0)
    ![motive, base, step] rfl rfl rfl
  have hiota := hrules.iota (γ := ![motive, base, step]) (l := l) (ps := ![])
    (ms := ms) (mins := mins) (s := 0) (c := 0) (fds := ![]) (recFds := ![])
    (by simp [Env.Prefix.sigs, Head.map, hblock, nat_recAllowed])
    nofun
    (by simpa [Env.Prefix.sigs, Head.map, ms] using hms)
    (by simpa [Env.Prefix.sigs, Head.map, ms, mins] using hmins)
    nofun nofun
  have heq := hiota.eq
  have hminsEq : (fun t c => m.atoms[![motive, base, step]]⟦mins t c⟧) =
      (fun s c => match s with
        | .inl _ => Fin.cases base (fun _ => step) c
        | .inr a => Fin.elim0 a) := by
    funext t c
    cases t with
    | inr a => exact Fin.elim0 a
    | inl s => fin_cases c <;> rfl
  have hmsEq : (fun t => m.atoms[![motive, base, step]]⟦ms t⟧) = fun _ => motive := by
    funext t; rfl
  simp only [Env.Prefix.sigs, Head.map, id_eq, Inductive.iotaLhs, Inductive.iotaRhs,
    Expr.denote_apps, Expr.denote, Aczel.apps, Fin.foldl_zero, Matrix.empty_eq,
    hmsEq, hminsEq] at heq
  simpa [recVal, mins, Expr.denote] using heq

/-- NT3b: `Nat.rec` on `succ x` equals `step x (Nat.rec x)` for every `x ∈ N`. -/
theorem recVal_succ (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step x : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun y => Aczel.pi (Aczel.app motive y)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![y])))))
    (hx : x ∈ m.atoms (.ind η 0 ![] ![] ![])) :
    recVal m.atoms η l motive base step (m.atoms (.ctor η 0 1 ![] ![] ![] ![x])) =
      Aczel.app (Aczel.app step x) (recVal m.atoms η l motive base step x) := by
  have hatoms : AtomsMap (.refl : ζ ⟶ ζ) m.atoms m.atoms :=
    funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
  have hrules := m.sound.inductiveRules η ![] .refl hatoms
  let γ : Slots.{u} 4 := ![motive, base, step, x]
  let ms : Nat.sig.SortIdx → Expr ζ 0 4 := fun _ => .var ⟨0, by decide⟩
  let mins : (t : Nat.sig.SortIdx) → Fin (Nat.sig.allNctors t) → Expr ζ 0 4 :=
    fun t c => match t with
      | .inl _ => Fin.cases (.var ⟨1, by decide⟩) (fun _ => .var ⟨2, by decide⟩) c
      | .inr a => Fin.elim0 a
  have ⟨hms, hmins⟩ := rec_premises m hblock l hmotive hbase hstep (n := 1) γ rfl rfl rfl
  have hrec : ∀ f : Fin (Nat.sig.ctors 0 1).nrecFields,
      m.atoms[γ] ⊨ (![.var ⟨3, by decide⟩] f : Expr ζ 0 4) ≡ ![.var ⟨3, by decide⟩] f :
        (((E.get η).block.ctors 0 1).recursive f).instantiatedType
          (E.get η).block η ![] ![] (Fin.append ![] ![]) := fun f => by
    obtain rfl := Fin.eq_zero f
    refine ⟨rfl, ?_⟩
    rw [Sem.recField_instType hblock 0]
    simpa [γ, Expr.nat, Expr.denote, Matrix.empty_eq] using hx
  have hiota := hrules.iota (γ := γ) (l := l) (ps := ![])
    (ms := ms) (mins := mins) (s := 0) (c := 1) (fds := ![]) (recFds := ![.var ⟨3, by decide⟩])
    (by simp [Env.Prefix.sigs, Head.map, hblock, nat_recAllowed])
    nofun
    (by simpa [Env.Prefix.sigs, Head.map, ms] using hms)
    (by simpa [Env.Prefix.sigs, Head.map, ms, mins] using hmins)
    nofun (by simpa [Env.Prefix.sigs, Head.map] using hrec)
  have heq := hiota.eq
  have hminsEq : (fun t c => m.atoms[γ]⟦mins t c⟧) =
      (fun s c => match s with
        | .inl _ => Fin.cases base (fun _ => step) c
        | .inr a => Fin.elim0 a) := by
    funext t c
    cases t with
    | inr a => exact Fin.elim0 a
    | inl s => fin_cases c <;> rfl
  have hmsEq : (fun t => m.atoms[γ]⟦ms t⟧) = fun _ => motive := by
    funext t; rfl
  have hihEq : m.atoms[γ]⟦(E.get η).block.iotaIHs η ![] l ![] ms mins 0 1 ![] ![.var ⟨3, by decide⟩] 0⟧ =
      recVal m.atoms η l motive base step x := by
    rw [hblock]
    simp only [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, RecField.instantiatedTelescope,
      Matrix.cons_val_zero, Ctx.substN_zero, Ctx.lam, Tele.foldr, Expr.denote, Matrix.empty_eq]
    have hms' : (fun s => m.atoms[γ]⟦(ms s).wkN 0⟧) = fun _ => motive := by
      funext t; rw [Expr.denote_wkN (n := 4) (k := 0)]; rfl
    have hmins' : (fun s c => m.atoms[γ]⟦(mins s c).wkN 0⟧) =
        (fun s c => match s with
          | .inl _ => Fin.cases base (fun _ => step) c
          | .inr a => Fin.elim0 a) := by
      funext t c
      rw [Expr.denote_wkN (n := 4) (k := 0)]
      cases t with
      | inr a => exact Fin.elim0 a
      | inl s => fin_cases c <;> rfl
    have hx' : m.atoms[γ]⟦(Expr.var ⟨3, by decide⟩ : Expr ζ 0 4).applyBound 0⟧ = x := by
      rw [Expr.denote_applyBound (n := 4) (k := 0)]; rfl
    rw [hms', hmins', hx']
    rfl
  have hstepVal : m.atoms[γ]⟦mins (.inl 0) 1⟧ = step := rfl
  simp only [Env.Prefix.sigs, Head.map, id_eq, Inductive.iotaLhs, Inductive.iotaRhs,
    Expr.denote_apps, Expr.denote, Aczel.apps, Fin.foldl_succ, Fin.foldl_zero,
    Matrix.empty_eq, Fin.const_fin_one, hmsEq, hminsEq, hihEq, hstepVal] at heq
  have hxVal : m.atoms[![motive, base, step, x]]⟦(Expr.var 3 : Expr ζ 0 4)⟧ = x := rfl
  simpa [recVal, Fin.const_fin_one, hxVal, γ] using heq

/-- NT3c: `Nat.rec` on `ν (n + 1)` equals `step (ν n) (Nat.rec (ν n))`. -/
theorem recVal_numeral_succ (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun y => Aczel.pi (Aczel.app motive y)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![y])))))
    (n : ℕ) :
    recVal m.atoms η l motive base step (Nat.Sem.numeral m.atoms η (n + 1)) =
      Aczel.app (Aczel.app step (Nat.Sem.numeral m.atoms η n))
        (recVal m.atoms η l motive base step (Nat.Sem.numeral m.atoms η n)) :=
  recVal_succ m hblock l hmotive hbase hstep ((Nat.Sem.of_model m hblock).numeral_mem n)

/-- NT3d: `Nat.rec` is uniquely determined on numerals by its recursion equations. -/
theorem recVal_numeral_eq (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun y => Aczel.pi (Aczel.app motive y)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![y])))))
    {f : ℕ → ZFSet.{u}} (hf0 : f 0 = base)
    (hfs : ∀ n, f (n + 1) = Aczel.app (Aczel.app step (Nat.Sem.numeral m.atoms η n)) (f n))
    (n : ℕ) :
    recVal m.atoms η l motive base step (Nat.Sem.numeral m.atoms η n) = f n := by
  induction n with
  | zero => rw [recVal_zero m hblock l hmotive hbase hstep, hf0]
  | succ n ih => rw [recVal_numeral_succ m hblock l hmotive hbase hstep n, ih, hfs n]

/-- NT3e: `Nat.rec` on `ν n` inhabits the motive at `ν n`. -/
theorem recVal_numeral_mem (m : Env.Model.{u} E) (hblock : (E.get η).block = Nat.block)
    (l : Level 0) {motive base step : ZFSet.{u}}
    (hmotive : motive ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => S_ (l.eval ![])))
    (hbase : base ∈ Aczel.app motive (m.atoms (.ctor η 0 0 ![] ![] ![] ![])))
    (hstep : step ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![]))
      (fun y => Aczel.pi (Aczel.app motive y)
        (fun _ => Aczel.app motive (m.atoms (.ctor η 0 1 ![] ![] ![] ![y])))))
    (n : ℕ) :
    recVal m.atoms η l motive base step (Nat.Sem.numeral m.atoms η n) ∈
      Aczel.app motive (Nat.Sem.numeral m.atoms η n) := by
  have hNat := Nat.Sem.of_model m hblock
  induction n with
  | zero =>
    rw [recVal_zero m hblock l hmotive hbase hstep]
    exact hbase
  | succ n ih =>
    rw [recVal_numeral_succ m hblock l hmotive hbase hstep n]
    have h1 := Aczel.app_mem hstep (hNat.numeral_mem n)
    rw [app_map (hNat.numeral_mem n)] at h1
    have h2 := Aczel.app_mem h1 ih
    rwa [app_map ih] at h2

end Recursor

/-! ## NT4: Function symbols (`NatOpEq`, `BoolOpEq`, and closed recursive equations) -/

/-- A closed term `g` semantically computes `F : ℕ → ℕ → ℕ` on the model's `Nat` numerals. -/
def NatBinOpSem (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Nat.sig))
    (g : Expr ζ 0 0) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b : ℕ,
    Aczel.app (Aczel.app (ε[![]]⟦g⟧) (Nat.Sem.numeral ε η a)) (Nat.Sem.numeral ε η b) =
      Nat.Sem.numeral ε η (F a b)

/-- A closed term `g` semantically computes `F : ℕ → ℕ → Bool` on the model's `Nat` numerals. -/
def BoolBinOpSem (ε : Atom ζ 0 → ZFSet.{u}) (ηN : Head ζ (.inductive Nat.sig))
    (ηB : Head ζ (.inductive Bool.sig)) (g : Expr ζ 0 0) (F : ℕ → ℕ → Bool) : Prop :=
  ∀ a b : ℕ,
    Aczel.app (Aczel.app (ε[![]]⟦g⟧) (Nat.Sem.numeral ε ηN a)) (Nat.Sem.numeral ε ηN b) =
      Bool.Sem.val ε ηB (F a b)

/-- NT4(a): Any constant satisfying `NatOpEq` computes `F` in every model of `E`. -/
theorem NatBinOpSem.of_natOpEq {kind : ConstKind} {ηg : Head ζ (.const kind 0)}
    {F : ℕ → ℕ → ℕ} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hOp : Checker.Acceleration.NatOpEq E η ηg F) :
    NatBinOpSem m.atoms η (.const ηg ![]) F := fun a b => by
  have heq := (soundness m.semDecls m.semDeclRules hE (hOp .nil a b) ![] .nil).eq
  simpa [Expr.op₂, Expr.appList, Expr.denote, Nat.Sem.denote_natLit] using heq

/-- NT4(a) for booleans: Any constant satisfying `BoolOpEq` computes `F` in every model of `E`. -/
theorem BoolBinOpSem.of_boolOpEq {ηB : Head ζ (.inductive Bool.sig)}
    {kind : ConstKind} {ηg : Head ζ (.const kind 0)} {F : ℕ → ℕ → Bool}
    (hE : EnvWF E) (m : Env.Model.{u} E)
    (hOp : Checker.Acceleration.BoolOpEq E η ηB ηg F) :
    BoolBinOpSem m.atoms η ηB (.const ηg ![]) F := fun a b => by
  have heq := (soundness m.semDecls m.semDeclRules hE (hOp .nil a b) ![] .nil).eq
  simpa [Expr.op₂, Expr.appList, Expr.denote, Nat.Sem.denote_natLit, Bool.Sem.denote_boolLit] using
    heq

/-- NT4(b) helper: A closed `∀ a : Nat, lhs = rhs` proof in `E` equates `⟦lhs⟧` and `⟦rhs⟧`
at every numeral `ν a` in every model. -/
theorem eq_of_forall_nat_eq_proof {ηEq : Head ζ (.inductive Eq.sig)} {lhs rhs : Expr ζ 0 1}
    {p : Expr ζ 0 0} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hN : (E.get η).block = Nat.block) (hEq : (E.get ηEq).block = Eq.block)
    (hp : E[.nil] ⊢ p : .forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η) lhs rhs))
    (hlhs : ∀ a : ℕ, m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦lhs⟧ ∈ m.atoms (.ind η 0 ![] ![] ![]))
    (hrhs : ∀ a : ℕ, m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦rhs⟧ ∈ m.atoms (.ind η 0 ![] ![] ![]))
    (a : ℕ) :
    m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦lhs⟧ = m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦rhs⟧ := by
  have hNat := Nat.Sem.of_model m hN
  have hEqSem := Eq.Sem.of_model m hEq
  have hm := (soundness m.semDecls m.semDeclRules hE hp ![] .nil).mem
  simp only [Expr.nat, Expr.denote, Matrix.empty_eq] at hm
  have ha := Aczel.app_mem hm (hNat.numeral_mem a)
  rw [app_map (hNat.numeral_mem a)] at ha
  have hsnoc : Fin.snoc ![] (Nat.Sem.numeral m.atoms η a) = ![Nat.Sem.numeral m.atoms η a] := by
    funext i; obtain rfl := Fin.eq_zero i; rfl
  have hps : (fun i : Fin 2 =>
      m.atoms[Fin.snoc ![] (Nat.Sem.numeral m.atoms η a)]⟦(![Expr.nat η, lhs] : Fin 2 → Expr ζ 0 1) i⟧) =
      ![m.atoms (.ind η 0 ![] ![] ![]), m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦lhs⟧] := by
    funext i; fin_cases i
    · simp [Expr.nat, Expr.denote, Matrix.empty_eq]
    · simp [hsnoc]
  have his : (fun i : Fin 1 =>
      m.atoms[Fin.snoc ![] (Nat.Sem.numeral m.atoms η a)]⟦(![rhs] : Fin 1 → Expr ζ 0 1) i⟧) =
      ![m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦rhs⟧] := by
    funext i; obtain rfl := Fin.eq_zero i; simp [hsnoc]
  have hls : (![Level.succ .zero] : Fin 1 → Level 0) = fun _ => .succ .zero := by
    funext i; obtain rfl := Fin.eq_zero i; rfl
  rw [hps, his, hls] at ha
  exact hEqSem.separates (.succ .zero) _ hNat.sort_mem _ (hlhs a) _ (hrhs a) _ ha

/-- NT4(b) helper: A closed `∀ a b : Nat, lhs = rhs` proof in `E` equates `⟦lhs⟧` and `⟦rhs⟧`
at all numerals `ν a, ν b` in every model. -/
theorem eq_of_forall₂_nat_eq_proof {ηEq : Head ζ (.inductive Eq.sig)} {lhs rhs : Expr ζ 0 2}
    {p : Expr ζ 0 0} (hE : EnvWF E) (m : Env.Model.{u} E)
    (hN : (E.get η).block = Nat.block) (hEq : (E.get ηEq).block = Eq.block)
    (hp : E[.nil] ⊢ p : .forallE (Expr.nat η) (.forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η) lhs rhs)))
    (hlhs : ∀ a b : ℕ,
      m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦lhs⟧ ∈
        m.atoms (.ind η 0 ![] ![] ![]))
    (hrhs : ∀ a b : ℕ,
      m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦rhs⟧ ∈
        m.atoms (.ind η 0 ![] ![] ![]))
    (a b : ℕ) :
    m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦lhs⟧ =
      m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦rhs⟧ := by
  have hNat := Nat.Sem.of_model m hN
  have hEqSem := Eq.Sem.of_model m hEq
  have hm := (soundness m.semDecls m.semDeclRules hE hp ![] .nil).mem
  simp only [Expr.nat, Expr.denote, Matrix.empty_eq] at hm
  have ha := Aczel.app_mem hm (hNat.numeral_mem a)
  rw [app_map (hNat.numeral_mem a)] at ha
  have hab := Aczel.app_mem ha (hNat.numeral_mem b)
  rw [app_map (hNat.numeral_mem b)] at hab
  have hsnoc : Fin.snoc (Fin.snoc ![] (Nat.Sem.numeral m.atoms η a)) (Nat.Sem.numeral m.atoms η b) =
      ![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b] := by
    funext i; fin_cases i <;> rfl
  have hps : (fun i : Fin 2 =>
      m.atoms[Fin.snoc (Fin.snoc ![] (Nat.Sem.numeral m.atoms η a)) (Nat.Sem.numeral m.atoms η b)]⟦
        (![Expr.nat η, lhs] : Fin 2 → Expr ζ 0 2) i⟧) =
      ![m.atoms (.ind η 0 ![] ![] ![]),
        m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦lhs⟧] := by
    funext i; fin_cases i
    · simp [Expr.nat, Expr.denote, Matrix.empty_eq]
    · simp
  have his : (fun i : Fin 1 =>
      m.atoms[Fin.snoc (Fin.snoc ![] (Nat.Sem.numeral m.atoms η a)) (Nat.Sem.numeral m.atoms η b)]⟦
        (![rhs] : Fin 1 → Expr ζ 0 2) i⟧) =
      ![m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦rhs⟧] := by
    funext i; obtain rfl := Fin.eq_zero i; simp
  have hls : (![Level.succ .zero] : Fin 1 → Level 0) = fun _ => .succ .zero := by
    funext i; obtain rfl := Fin.eq_zero i; rfl
  rw [hps, his, hls] at hab
  exact hEqSem.separates (.succ .zero) _ hNat.sort_mem _ (hlhs a b) _ (hrhs a b) _ hab

/-- NT4(b): Any closed `g : Nat → Nat → Nat` whose primitive-recursive equations on the second
argument are proved in `E` computes `F` in every model of `E`. -/
theorem NatBinOpSem.of_rec_eq_proofs {ηEq : Head ζ (.inductive Eq.sig)}
    {g pBase pStep : Expr ζ 0 0} {eBase : Expr ζ 0 1} {eStep : Expr ζ 0 3}
    {F : ℕ → ℕ → ℕ} {base : ℕ → ℕ} {step : ℕ → ℕ → ℕ → ℕ}
    (hE : EnvWF E) (m : Env.Model.{u} E)
    (hN : (E.get η).block = Nat.block) (hEq : (E.get ηEq).block = Eq.block)
    (hg : E[.nil] ⊢ g : Expr.natToNatToNat η)
    (hF0 : ∀ a, F a 0 = base a) (hFs : ∀ a b, F a (b + 1) = step a b (F a b))
    (heBase : ∀ a, m.atoms[![Nat.Sem.numeral m.atoms η a]]⟦eBase⟧ = Nat.Sem.numeral m.atoms η (base a))
    (heStep : ∀ a b c,
      m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b,
        Nat.Sem.numeral m.atoms η c])]⟦eStep⟧ =
        Nat.Sem.numeral m.atoms η (step a b c))
    (hpBase : E[.nil] ⊢ pBase : .forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η)
        (.app (.app g.wkClosed #0) (Expr.zero η)) eBase))
    (hpStep : E[.nil] ⊢ pStep : .forallE (Expr.nat η) (.forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η)
        (.app (.app g.wkClosed #0) (Expr.succ η #1))
        (eStep.subst ![#0, #1, .app (.app g.wkClosed #0) #1])))) :
    NatBinOpSem m.atoms η g F := by
  have hNat := Nat.Sem.of_model m hN
  have hgmem : m.atoms[![]]⟦g⟧ ∈ Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ =>
      Aczel.pi (m.atoms (.ind η 0 ![] ![] ![])) (fun _ => m.atoms (.ind η 0 ![] ![] ![]))) := by
    have hm := (soundness m.semDecls m.semDeclRules hE hg ![] .nil).mem
    simpa [Expr.natToNatToNat, Expr.natToNat, Expr.nat, Expr.denote, Matrix.empty_eq] using hm
  have hgm (x y : ZFSet.{u}) (hx : x ∈ m.atoms (.ind η 0 ![] ![] ![]))
      (hy : y ∈ m.atoms (.ind η 0 ![] ![] ![])) :
      Aczel.app (Aczel.app (m.atoms[![]]⟦g⟧) x) y ∈ m.atoms (.ind η 0 ![] ![] ![]) := by
    have h1 := Aczel.app_mem hgmem hx
    rw [app_map hx] at h1
    have h2 := Aczel.app_mem h1 hy
    rwa [app_map hy] at h2
  intro a b
  induction b with
  | zero =>
    have h0 := eq_of_forall_nat_eq_proof (p := pBase) hE m hN hEq hpBase
      (fun k => by
        simpa [Expr.zero, Expr.denote, Matrix.empty_eq] using
          hgm _ _ (hNat.numeral_mem k) hNat.zero_mem)
      (fun k => by rw [heBase k]; exact hNat.numeral_mem (base k)) a
    rw [hF0 a, ← heBase a]
    simpa [Expr.zero, Expr.denote, Matrix.empty_eq] using h0
  | succ b ih =>
    have hs := eq_of_forall₂_nat_eq_proof (p := pStep) hE m hN hEq hpStep
      (fun k j => by
        simpa [Expr.succ, Expr.denote, Matrix.empty_eq, Fin.const_fin_one] using
          hgm _ _ (hNat.numeral_mem k) (hNat.numeral_mem (j + 1)))
      (fun k j => by
        rw [Expr.denote_subst]
        have hsub : (fun v : Fin 3 =>
            m.atoms[(![Nat.Sem.numeral m.atoms η k, Nat.Sem.numeral m.atoms η j])]⟦
              (![#0, #1, .app (.app g.wkClosed #0) #1] : Fin 3 → Expr ζ 0 2) v⟧) =
            ![Nat.Sem.numeral m.atoms η k, Nat.Sem.numeral m.atoms η j,
              Aczel.app (Aczel.app (m.atoms[![]]⟦g⟧) (Nat.Sem.numeral m.atoms η k))
                (Nat.Sem.numeral m.atoms η j)] := by
          funext v; fin_cases v <;> simp [Expr.denote]
        rw [hsub]
        obtain ⟨c, hc⟩ := hNat.numeral_surjective _ (hgm _ _ (hNat.numeral_mem k) (hNat.numeral_mem j))
        rw [hc, heStep k j c]
        exact hNat.numeral_mem _) a b
    have hs' : Aczel.app (Aczel.app (m.atoms[![]]⟦g⟧) (Nat.Sem.numeral m.atoms η a))
        (Nat.Sem.numeral m.atoms η (b + 1)) =
        m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b,
          Aczel.app (Aczel.app (m.atoms[![]]⟦g⟧) (Nat.Sem.numeral m.atoms η a))
            (Nat.Sem.numeral m.atoms η b)])]⟦eStep⟧ := by
      rw [Expr.denote_subst] at hs
      have hsub : (fun v : Fin 3 =>
          m.atoms[(![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b])]⟦
            (![#0, #1, .app (.app g.wkClosed #0) #1] : Fin 3 → Expr ζ 0 2) v⟧) =
          ![Nat.Sem.numeral m.atoms η a, Nat.Sem.numeral m.atoms η b,
            Aczel.app (Aczel.app (m.atoms[![]]⟦g⟧) (Nat.Sem.numeral m.atoms η a))
              (Nat.Sem.numeral m.atoms η b)] := by
        funext v; fin_cases v <;> simp [Expr.denote]
      rw [hsub] at hs
      simpa [Expr.succ, Expr.denote, Matrix.empty_eq, Fin.const_fin_one] using hs
    rw [hs', ih, heStep a b (F a b), hFs a b]

/-- NT4(b) example: Closed proofs of `∀ a, g a 0 = a` and `∀ a b, g a (succ b) = succ (g a b)`
imply `g` computes `(+)` in every model. -/
theorem NatBinOpSem.of_add_eq_proofs {ηEq : Head ζ (.inductive Eq.sig)}
    {g pBase pStep : Expr ζ 0 0}
    (hE : EnvWF E) (m : Env.Model.{u} E)
    (hN : (E.get η).block = Nat.block) (hEq : (E.get ηEq).block = Eq.block)
    (hg : E[.nil] ⊢ g : Expr.natToNatToNat η)
    (hpBase : E[.nil] ⊢ pBase : .forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η)
        (.app (.app g.wkClosed #0) (Expr.zero η)) #0))
    (hpStep : E[.nil] ⊢ pStep : .forallE (Expr.nat η) (.forallE (Expr.nat η)
      (Expr.eq ηEq (.succ .zero) (Expr.nat η)
        (.app (.app g.wkClosed #0) (Expr.succ η #1))
        (Expr.succ η (.app (.app g.wkClosed #0) #1))))) :
    NatBinOpSem m.atoms η g (· + ·) :=
  NatBinOpSem.of_rec_eq_proofs (eBase := #0) (eStep := Expr.succ η #2)
    (base := fun a => a) (step := fun _ _ c => c + 1)
    hE m hN hEq hg (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl)
    (fun _ _ _ => by simp [Expr.denote, Matrix.empty_eq, Fin.const_fin_one])
    hpBase
    (by simpa [Expr.succ, Matrix.empty_eq, Fin.const_fin_one] using hpStep)

end Nat

end Metalean
