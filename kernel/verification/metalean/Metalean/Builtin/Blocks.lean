/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Prelude
public import Metalean.Typing.Env.Defs
import Metalean.Level.Quot.Order

@[expose] public section

/-!
# Canonical inductive blocks for core prelude types

Canonical positional `Inductive` definitions for `False`, `True`, `Bool`, `Nat`, `And`, `Or`,
and `Exists`, alongside `Eq.block` (`Syntax/Eq.lean`) and `Iff.block`/`Nonempty.block`
(`Builtin/Env.lean`).
-/

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ}

namespace False

/-- `False : Prop` -/
@[reducible] def block : Inductive ζ False.sig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ c := Fin.elim0 c
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    exact Fin.elim0 c
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.nil, fun _ => .nil, fun _ c => Fin.elim0 c, fun a => Fin.elim0 a⟩

end False

namespace True

@[reducible] def ctorSig : CtorSig 1 0 where
  nfields := 0
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors a := Fin.elim0 a

/-- `True : Prop | intro : True` -/
@[reducible] def block : Inductive ζ sig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary f := Fin.elim0 f
    recursive f := Fin.elim0 f
    targetIndices := ![]
  }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun i => Fin.elim0 i) c
    dsimp [Ctor.map]
    congr <;> exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.nil, fun _ => .nil,
    fun _ _ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩,
    fun a => Fin.elim0 a⟩

end True

namespace Bool

/-- `Bool : Type 0 | false : Bool | true : Bool` -/
@[reducible] def block : Inductive ζ Bool.sig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => {
        ordinary f := Fin.elim0 f
        recursive f := Fin.elim0 f
        targetIndices := ![]
      }
    | ⟨0, _⟩, ⟨1, _⟩ => {
        ordinary f := Fin.elim0 f
        recursive f := Fin.elim0 f
        targetIndices := ![]
      }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun i => Fin.elim0 i) c) c
    · dsimp [Ctor.map]
      congr <;> exact Subsingleton.elim _ _
    · dsimp [Ctor.map]
      congr <;> exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.nil, fun _ => .nil,
    fun
      | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
      | ⟨0, _⟩, ⟨1, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩,
    fun a => Fin.elim0 a⟩

end Bool

namespace Nat

/-- `Nat : Type 0 | zero : Nat | succ : Nat → Nat` -/
@[reducible] def block : Inductive ζ Nat.sig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => {
        ordinary f := Fin.elim0 f
        recursive f := Fin.elim0 f
        targetIndices := ![]
      }
    | ⟨0, _⟩, ⟨1, _⟩ => {
        ordinary f := Fin.elim0 f
        recursive | ⟨0, _⟩ => ⟨.nil, nofun, nofun⟩
        targetIndices := ![]
      }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun i => Fin.elim0 i) c) c
    · dsimp [Ctor.map]
      congr <;> exact Subsingleton.elim _ _
    · dsimp [Ctor.map]
      congr 1
      · exact Subsingleton.elim _ _
      · funext r
        refine Fin.cases ?_ (fun i => Fin.elim0 i) r
        dsimp [RecField.map]
        congr 1
        exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.nil, fun _ => .nil,
    fun
      | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
      | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun f => Fin.elim0 f, fun | ⟨0, _⟩ => ⟨.nil, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩,
    fun a => Fin.elim0 a⟩

end Nat

namespace And

@[reducible] def ctorSig : CtorSig 1 0 where
  nfields := 2
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 2
  nsorts := 1
  nnested := 0
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors a := Fin.elim0 a

/-- `And (a b : Prop) : Prop | intro (left : a) (right : b) : And a b` -/
@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨.var ⟨0, by simp⟩, .zero⟩
      | ⟨1, _⟩ => ⟨.var ⟨1, by simp⟩, .zero⟩
    recursive f := Fin.elim0 f
    targetIndices := ![]
  }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun i => Fin.elim0 i) c
    dsimp [Ctor.map, Field.map]
    congr
    · funext f
      refine Fin.cases ?_ (fun f => Fin.cases ?_ (fun i => Fin.elim0 i) f) f <;> simp
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩,
    fun _ => .nil,
    fun _ _ => {
      ordinary
        | ⟨0, _⟩ => ⟨.var .sortDF⟩
        | ⟨1, _⟩ => ⟨.var .sortDF⟩
      recursive f := Fin.elim0 f
      targetIndices i := Fin.elim0 i
    },
    fun a => Fin.elim0 a⟩

end And

namespace Or

@[reducible] def inlSig : CtorSig 1 0 where
  nfields := 1
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def inrSig : CtorSig 1 0 where
  nfields := 1
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 2
  nsorts := 1
  nnested := 0
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => inlSig
    | 1 => inrSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors a := Fin.elim0 a

/-- `Or (a b : Prop) : Prop | inl (h : a) : Or a b | inr (h : b) : Or a b` -/
@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  indices _ := .nil
  level := .zero
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => {
        ordinary _ := ⟨.var ⟨0, by simp⟩, .zero⟩
        recursive f := Fin.elim0 f
        targetIndices := ![]
      }
    | ⟨0, _⟩, ⟨1, _⟩ => {
        ordinary _ := ⟨.var ⟨1, by simp⟩, .zero⟩
        recursive f := Fin.elim0 f
        targetIndices := ![]
      }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun i => Fin.elim0 i) c) c
    · dsimp [Ctor.map, Field.map]
      congr <;> exact Subsingleton.elim _ _
    · dsimp [Ctor.map, Field.map]
      congr <;> exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩,
    fun _ => .nil,
    fun
      | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var .sortDF⟩, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
      | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var .sortDF⟩, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩,
    fun a => Fin.elim0 a⟩

end Or

namespace Exists

@[reducible] def ctorSig : CtorSig 1 0 where
  nfields := 2
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 2
  nsorts := 1
  nnested := 0
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors a := Fin.elim0 a

/-- `Exists.{u} (α : Sort u) (p : α → Prop) : Prop | intro (w : α) (h : p w) : Exists α p` -/
@[reducible] def block : Inductive ζ sig where
  params := #t[.sort (.param ⟨0, by decide⟩), .forallE #0 .prop]
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨.var ⟨0, by simp⟩, .param ⟨0, by decide⟩⟩
      | ⟨1, _⟩ => ⟨.app (.var ⟨1, by simp⟩) (.var ⟨2, by simp⟩), .zero⟩
    recursive f := Fin.elim0 f
    targetIndices := ![]
  }
  auxSorts a := Fin.elim0 a

@[simp] theorem block_map (pre : ζ₁ ⟶ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  dsimp [Inductive.map, block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun i => Fin.elim0 i) c
    dsimp [Ctor.map, Field.map]
    congr
    · funext f
      refine Fin.cases ?_ (fun f => Fin.cases ?_ (fun i => Fin.elim0 i) f) f <;> simp
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

variable (E) in
theorem wf : InductiveBlockWF E block :=
  ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩)
      ⟨_, trivial, .forallEDF (.var .sortDF) .sortDF .sortDF⟩,
    fun _ => .nil,
    fun _ _ => {
      ordinary
        | ⟨0, _⟩ => ⟨.var .sortDF⟩
        | ⟨1, _⟩ =>
          ⟨by
            let Γ : Ctx ζ 1 0 3 := #t[.sort (.param ⟨0, by decide⟩), .forallE #0 .prop, #0]
            have hα : E[Γ] ⊢ #0 : .sort (.param ⟨0, by decide⟩) := .var .sortDF
            have hp : E[Γ] ⊢ #1 : .forallE #0 .prop := .var (.forallEDF hα .sortDF .sortDF)
            have hw : E[Γ] ⊢ #2 : #0 := .var hα
            exact .appDF (t' := .prop) hα .sortDF hp hw .sortDF⟩
      recursive f := Fin.elim0 f
      targetIndices i := Fin.elim0 i
    },
    fun a => Fin.elim0 a⟩

end Exists

namespace Expr

variable {ℓ n : Nat}

abbrev true (η : Head ζ (.inductive True.sig)) : Expr ζ ℓ n :=
  .ind η 0 ![] ![] ![]

abbrev and (η : Head ζ (.inductive And.sig)) (a b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η 0 ![] ![a, b] ![]

abbrev or (η : Head ζ (.inductive Or.sig)) (a b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η 0 ![] ![a, b] ![]

abbrev existsE (η : Head ζ (.inductive Exists.sig)) (l : Level ℓ) (α p : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind η 0 ![l] ![α, p] ![]

end Expr

end Metalean
