import JS.Shallow.Rep
import JS.Shallow.Pure

/-!
# Simulation judgments

`SimPure Δ scs e f`: in every state the scopes `scs` represent, where the shallow expression `f`
has a value, the deep expression `e` evaluates without effects to its encoding (`evalP`).

`Sim Δ scs st m scsN A`: from every state the scopes `scs` represent where the shallow
statement `m` is not stuck, the deep statement `st` completes the way `m` does: normally in a
state that `scsN` represents, or by `break`, `continue` or `return` in a state that scopes
satisfying `A` represent, returning the encoding of the shallow return value. `Sims` is the same
for statement lists.

Each construct has one lemma that derives the judgment of a statement from those of its parts;
a function body's judgment is a tree of these lemmas.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Encodings of shallow values -/

/-- The deep value of a shallow scalar, and the representation invariant of its type. -/
class Enc (α : Type) where
  enc : α → Value
  ok : α → Prop

instance : Enc Number := ⟨.number, fun _ => True⟩
instance : Enc Int := ⟨fun k => .number (.ofInt k), fun k => k.natAbs ≤ 2^53⟩
instance : Enc Bool := ⟨.bool, fun _ => True⟩
/-- The value of a call of a function without a result. -/
instance : Enc Unit := ⟨fun _ => .undefined, fun _ => True⟩
/-- An integer or `null`, the values of `number | null`. -/
instance : Enc (Option Int) := ⟨fun | some k => .number (.ofInt k) | none => .null,
  fun | some k => k.natAbs ≤ 2^53 | none => True⟩
/-- An array read: `undefined` outside the array. -/
instance : Enc (Option Number) := ⟨fun | some n => .number n | none => .undefined, fun _ => True⟩

/-- A scalar type of variables. -/
class Slotted (α : Type) extends Enc α where
  toS : α → SVal
  enc_toS : ∀ a l, (toS a).enc l = enc a
  ok_toS : ∀ a, ok a → ∀ k, toS a = .int k → k.natAbs ≤ 2^53
  ok_of_toS : ∀ a, (∀ k, toS a = .int k → k.natAbs ≤ 2^53) → ok a
  scalar : ∀ a b, toS a ≠ .arr b

instance : Slotted Number where
  toS := .num
  enc_toS _ _ := rfl
  ok_toS _ _ _ h := by cases h
  ok_of_toS _ _ := trivial
  scalar _ _ h := by cases h

instance : Slotted Int where
  toS := .int
  enc_toS _ _ := rfl
  ok_toS _ h _ e := by cases e; exact h
  ok_of_toS a h := h a rfl
  scalar _ _ h := by cases h

instance : Slotted Bool where
  toS := .bool
  enc_toS _ _ := rfl
  ok_toS _ _ _ h := by cases h
  ok_of_toS _ _ := trivial
  scalar _ _ h := by cases h

/-- The deep value a shallow return value encodes, given the locations of the array variables,
and the representation invariant of returned values. -/
class RetEnc (ρ ν : Type) where
  renc : (ν → Loc) → ρ → Value
  rok : ρ → Prop

instance {ν : Type} : RetEnc Number ν := ⟨fun _ => .number, fun _ => True⟩
instance {ν : Type} : RetEnc Int ν := ⟨fun _ k => .number (.ofInt k), fun k => k.natAbs ≤ 2^53⟩
instance {ν : Type} : RetEnc Bool ν := ⟨fun _ => .bool, fun _ => True⟩
instance {ν : Type} : RetEnc Unit ν := ⟨fun _ _ => .undefined, fun _ => True⟩
/-- `T | null`. -/
instance {ρ ν : Type} [RetEnc ρ ν] : RetEnc (Option ρ) ν :=
  ⟨fun L r => match r with | some r => RetEnc.renc L r | none => .null,
   fun r => match r with | some r => RetEnc.rok (ν := ν) r | none => True⟩
/-- An array variable, returned by identity. -/
instance {ν : Type} : RetEnc ν ν := ⟨fun L x => .object (L x), fun _ => True⟩

theorem RetEnc.renc_optInt {ν : Type} (L : ν → Loc) (a : Option Int) : RetEnc.renc L a = Enc.enc a := by
  cases a <;> rfl

theorem RetEnc.rok_optInt {ν : Type} {a : Option Int} (h : RetEnc.rok (ν := ν) a) : Enc.ok a := by
  cases a <;> exact h

section judgments

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [RetEnc ρ ν]

/-- The deep postcondition of a statement whose shallow outcome is `r`. -/
def outPost (Δ : Fn ν) (Es : List EnvLoc) (scsN : List (Scope ν)) (A : List (Scope ν) → Prop) :
    Res σ ρ Unit → StmtPost
  | .ok () s' => ⟨fun st' => Rep Δ Es scsN s' st', fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ => False⟩
  | .brk l s' => ⟨fun _ => False, fun _ _ => False, fun l' st' => l' = l ∧ ∃ scs', A scs' ∧ Rep Δ Es scs' s' st',
      fun _ _ => False, fun _ _ => False⟩
  | .cont l s' => ⟨fun _ => False, fun _ _ => False, fun _ _ => False,
      fun l' st' => l' = l ∧ ∃ scs', A scs' ∧ Rep Δ Es scs' s' st', fun _ _ => False⟩
  | .ret r s' => ⟨fun _ => False, fun v st' => ∃ L scs', A scs' ∧ RepL Δ L Es scs' s' st' ∧ v = RetEnc.renc L r ∧
      RetEnc.rok (ν := ν) r,
      fun _ _ => False, fun _ _ => False, fun _ _ => False⟩
  | .stuck => ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True⟩

/-- A statement simulates its shallow model. -/
def Sim (Δ : Fn ν) (scs : List (Scope ν)) (st : Stmt) (m : SM σ ρ Unit) (scsN : List (Scope ν))
    (A : List (Scope ν) → Prop) : Prop :=
  ∀ E es s σ', Rep Δ (E :: es) scs s σ' → m s ≠ .stuck →
    Total (evalStmt · E st) (outPost Δ (E :: es) scsN A (m s)).post σ'

/-- A statement list simulates its shallow model. -/
def Sims (Δ : Fn ν) (scs : List (Scope ν)) (sts : List Stmt) (m : SM σ ρ Unit) (scsN : List (Scope ν))
    (A : List (Scope ν) → Prop) : Prop :=
  ∀ E es s σ', Rep Δ (E :: es) scs s σ' → m s ≠ .stuck →
    Total (evalStmts · E sts) (outPost Δ (E :: es) scsN A (m s)).post σ'

/-- An expression without effects has the encoding of the shallow expression's value. -/
def SimPure {α : Type} [Enc α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option α) : Prop :=
  ∀ L E es s σ' a, RepL Δ L (E :: es) scs s σ' → f s = some a →
    evalP σ' E e = some (Enc.enc a) ∧ Enc.ok a

end judgments

end JS.Shallow
