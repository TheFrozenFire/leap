import Proof.Spec.Read

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- An assignment of naturals to universe parameters. -/
abbrev Assign := ConLeche.Name → Nat

/-- A universe level by its value at every assignment. Two store levels the
kernel's level constructions identify up to equivalence have one code. -/
abbrev Lvl := Assign → Nat

/-- The assignment a universe substitution induces: each parameter of `ps`
takes the value of its first matching level of `us`; every other parameter
keeps its value. -/
def substOf (ps : List ConLeche.Name) (us : List Lvl) (φ : Assign) : Assign :=
  fun p => match (ps.zip us).find? (·.1 == p) with
    | some (_, u) => u φ
    | none => φ p

mutual

/-- The head of a neutral value. Rigid variables and stored locals are
distinct namespaces; each carries the type the store records for it. A
constant keeps the evaluation class it was created with. -/
inductive CHead where
  /-- A fresh variable of binder depth `level` and type `ty`. -/
  | rigid (level : Nat) (ty : CVal)
  /-- The store's local `id`, for term-level local `index`, of type `ty`, with
  its let value term. -/
  | loc (id index : Nat) (ty : CVal) (value : Option Std.U32)
  | const (n : Std.U32) (levels : List Lvl) (cls : nbe.Class)

/-- One elimination of a neutral spine. -/
inductive CElim where
  | app (a : CVal)
  | proj (n : Std.U32) (field : Nat)

/-- The logical content of a store value: its structure, captured
environments and the types of its heads, without memo fields or value
identities. Terms are handles into the frozen term storage. -/
inductive CVal where
  /-- A head and its eliminations, first to last. -/
  | neutral (head : CHead) (spine : List CElim)
  | lam (dom : Std.U32) (env : CEnv) (body : Std.U32)
  | pi (dom : Std.U32) (env : CEnv) (body : Std.U32)
  /-- A lambda's type: its domain value and the suspended inference of its
  body under the captured environment. -/
  | lamType (dom : CVal) (env : CEnv) (body : Std.U32)
  | sort (u : Lvl)
  | nat (n : Nat)
  | str (e : Std.U32)
  | unused

/-- A captured environment: its universe substitution, and its cells,
innermost first; a pruned environment has no value for the cells it dropped. -/
inductive CEnv where
  | mk (subst : Assign → Assign) (cells : List (Option CVal))

end

namespace CEnv

def subst : CEnv → Assign → Assign
  | mk s _ => s

def cells : CEnv → List (Option CVal)
  | mk _ c => c

/-- The value of de Bruijn index `i`, if present. -/
def cell (σ : CEnv) (i : Nat) : Option CVal := (σ.cells[i]?).join

/-- Extension by one innermost value, keeping the substitution. -/
def push (σ : CEnv) (a : CVal) : CEnv := mk σ.subst (some a :: σ.cells)

@[simp] theorem cell_push_zero (σ : CEnv) (a : CVal) : (σ.push a).cell 0 = some a := rfl

@[simp] theorem cell_push_succ (σ : CEnv) (a : CVal) (i : Nat) :
    (σ.push a).cell (i + 1) = σ.cell i := rfl

@[simp] theorem subst_push (σ : CEnv) (a : CVal) : (σ.push a).subst = σ.subst := rfl

/-- The environment of a constant's type: no cells, and the substitution of
the constant's parameters by its universe arguments. -/
def root (ps : List ConLeche.Name) (us : List Lvl) : CEnv := mk (substOf ps us) []

end CEnv

/-- The rigid variable a binder of domain `d` introduces at depth `k`. -/
def CVal.rigidVar (k : Nat) (d : CVal) : CVal := .neutral (.rigid k d) []

end Kernel.Proof.Nbe
