import Proof.Nbe.DeclSyntax

namespace Kernel.Proof.Nbe

/-! # The declarative typing and equality judgments

Inductive judgments over source expressions in telescopes: context formation,
typing, and typed equality. Equality has reflexivity, symmetry and
transitivity, conversion of its type, congruence for Π, λ and application,
and β. They are not indexed by execution cost: the universe of a type records
its formation. Every rule that goes under a binder states the binder's
formation, so the metatheory needs no inversion. -/

/-- The forms of the declarative judgments. -/
inductive DForm where
  | ctx (Γ : Tele)
  | typed (Γ : Tele) (a A : SExpr)
  | eq (Γ : Tele) (a b A : SExpr)

/-- The declarative judgments. -/
inductive DJ : DForm → Prop
  | nil : DJ (.ctx [])
  | cons {Γ A u} : DJ (.typed Γ A (.sort u)) → DJ (.ctx (A :: Γ))
  | var {Γ i A} : DJ (.ctx Γ) → Γ.lookup i = some A → DJ (.typed Γ (.var i) A)
  | sort {Γ u} : DJ (.ctx Γ) → DJ (.typed Γ (.sort u) (.sort u.succ))
  | pi {Γ A B u v} : DJ (.typed Γ A (.sort u)) → DJ (.typed (A :: Γ) B (.sort v)) →
      DJ (.typed Γ (.pi A B) (.sort (u.imax v)))
  | lam {Γ A B b u v} : DJ (.typed Γ A (.sort u)) → DJ (.typed (A :: Γ) B (.sort v)) →
      DJ (.typed (A :: Γ) b B) → DJ (.typed Γ (.lam A b) (.pi A B))
  | app {Γ A B f a u v} : DJ (.typed Γ A (.sort u)) → DJ (.typed (A :: Γ) B (.sort v)) →
      DJ (.typed Γ f (.pi A B)) → DJ (.typed Γ a A) → DJ (.typed Γ (.app f a) (B.inst1 a))
  | conv {Γ a A B u} : DJ (.typed Γ a A) → DJ (.eq Γ A B (.sort u)) → DJ (.typed Γ a B)
  | refl {Γ a A} : DJ (.typed Γ a A) → DJ (.eq Γ a a A)
  | symm {Γ a b A} : DJ (.eq Γ a b A) → DJ (.eq Γ b a A)
  | trans {Γ a b c A} : DJ (.eq Γ a b A) → DJ (.eq Γ b c A) → DJ (.eq Γ a c A)
  | eqConv {Γ a b A B u} : DJ (.eq Γ a b A) → DJ (.eq Γ A B (.sort u)) → DJ (.eq Γ a b B)
  | piCong {Γ A A' B B' u v} : DJ (.typed Γ A (.sort u)) → DJ (.eq Γ A A' (.sort u)) →
      DJ (.eq (A :: Γ) B B' (.sort v)) → DJ (.eq Γ (.pi A B) (.pi A' B') (.sort (u.imax v)))
  | lamCong {Γ A A' B b b' u v} : DJ (.typed Γ A (.sort u)) → DJ (.eq Γ A A' (.sort u)) →
      DJ (.typed (A :: Γ) B (.sort v)) → DJ (.eq (A :: Γ) b b' B) →
      DJ (.eq Γ (.lam A b) (.lam A' b') (.pi A B))
  | appCong {Γ A B f f' a a' u v} : DJ (.typed Γ A (.sort u)) →
      DJ (.typed (A :: Γ) B (.sort v)) → DJ (.eq Γ f f' (.pi A B)) → DJ (.eq Γ a a' A) →
      DJ (.eq Γ (.app f a) (.app f' a') (B.inst1 a))
  | beta {Γ A B b a u v} : DJ (.typed Γ A (.sort u)) → DJ (.typed (A :: Γ) B (.sort v)) →
      DJ (.typed (A :: Γ) b B) → DJ (.typed Γ a A) →
      DJ (.eq Γ (.app (.lam A b) a) (b.inst1 a) (B.inst1 a))

/-- `A` is a type of universe `u` in `Γ`. -/
abbrev Formed (Γ : Tele) (A : SExpr) (u : Lvl) : Prop := DJ (.typed Γ A (.sort u))

/-- `a : A` in `Γ`. -/
abbrev Typed (Γ : Tele) (a A : SExpr) : Prop := DJ (.typed Γ a A)

/-- Equal types of universe `u` in `Γ`. -/
abbrev TyEq (Γ : Tele) (A B : SExpr) (u : Lvl) : Prop := DJ (.eq Γ A B (.sort u))

/-- Equal terms of type `A` in `Γ`. -/
abbrev TmEq (Γ : Tele) (a b A : SExpr) : Prop := DJ (.eq Γ a b A)

/-- A renaming from `Γ` into the well-formed telescope `Δ`, preserving the
types of variables. -/
def RenOK (Δ Γ : Tele) (ρ : Nat → Nat) : Prop :=
  DJ (.ctx Δ) ∧ ∀ i A, Γ.lookup i = some A → Δ.lookup (ρ i) = some (A.rename ρ)

/-- A substitution from `Γ` into the well-formed telescope `Δ`: each variable's
substitute has the variable's type, substituted. -/
def SubOK (Δ Γ : Tele) (σ : Nat → SExpr) : Prop :=
  DJ (.ctx Δ) ∧ ∀ i A, Γ.lookup i = some A → Typed Δ (σ i) (A.subst σ)

/-- Equal substitutions from `Γ` into `Δ`, slot by slot at the left
substitution's types. -/
def SubEq (Δ Γ : Tele) (σ τ : Nat → SExpr) : Prop :=
  SubOK Δ Γ σ ∧ ∀ i A, Γ.lookup i = some A → TmEq Δ (σ i) (τ i) (A.subst σ)

end Kernel.Proof.Nbe
