module

public import SessionTheory.Inductive.Syntax

@[expose] public section

/-!
# The generated recursor package

`GenerateViews` is the term construction of the recursor package on opened binder lists: motives,
minor premises with their induction hypotheses, recursor types and computation rules. `GenInputWF`
relates the binder lists to the former metadata and to the recursive shape of each selected field.
-/

namespace Leap.SessionTheory

set_option autoImplicit false

variable {H : Type}

/-- One generated recursor row. -/
structure GeneratedMember (H : Type) where
  name : H
  universes : List H
  type : BlockRaw H
  owner : H
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (H × Nat × BlockRaw H)

/-- The generated recursors, in member order. -/
abbrev GeneratedPackage (H : Type) := List (GeneratedMember H)

/-- An induction hypothesis of a constructor field. -/
structure GenIH (H : Type) (k nf : Nat) where
  field : Fin nf
  target : Fin k
  args : List (OpenBinder H)
  indices : List (BlockRaw H)
  ihId : H

/-- A constructor with its fields, return indices, induction hypotheses and minor premise local. -/
structure GenCtor (H : Type) (k : Nat) where
  name : H
  fields : List (OpenBinder H)
  resultIndices : List (BlockRaw H)
  ihs : List (GenIH H k fields.length)
  minorId : H

/-- A member with its family, recursor name, index binders, major and motive locals, and constructors. -/
structure GenSort (H : Type) (k : Nat) where
  family : H
  recName : H
  indices : List (OpenBinder H)
  majorId : H
  motiveId : H
  ctors : List (GenCtor H k)

/-- The locals of opened binders. -/
def vars (bs : List (OpenBinder H)) : List (BlockRaw H) := bs.map (fun b => .free b.1)

/-- The recursor package built from the opened binders. -/
def GenerateViews [DecidableEq H] {k : Nat} (P : List (OpenBinder H)) (sorts : Fin k → GenSort H k)
    (blockLevels recLevels recNames : List H) (elim : H) (kFlag : Bool) : GeneratedPackage H :=
  let ids := List.ofFn (fun j : Fin k => j)
  let major := fun j =>
    ((sorts j).majorId, apps (.const (sorts j).family blockLevels) (vars P ++ vars (sorts j).indices))
  let M := ids.map fun j =>
    ((sorts j).motiveId, bindRaw false ((sorts j).indices ++ [major j]) (.sort elim))
  let fx := fun (c : GenCtor H k) (h : GenIH H k c.fields.length) =>
    apps (.free (c.fields[h.field]).1) (vars h.args)
  let minor := fun j (c : GenCtor H k) =>
    let cv := apps (.const c.name blockLevels) (vars P ++ vars c.fields)
    let target := apps (.free (sorts j).motiveId) (c.resultIndices ++ [cv])
    let hs := c.ihs.map fun h =>
      (h.ihId, bindRaw false h.args (apps (.free (sorts h.target).motiveId) (h.indices ++ [fx c h])))
    (c.minorId, bindRaw false (c.fields ++ hs) target)
  let m := ids.flatMap fun j => (sorts j).ctors.map (minor j)
  let pre := P ++ M ++ m
  let rule := fun (c : GenCtor H k) =>
    let hs := c.ihs.map fun h =>
      bindRaw true h.args (apps (.const (sorts h.target).recName recLevels)
        (vars pre ++ h.indices ++ [fx c h]))
    (c.name, c.fields.length, bindRaw true (pre ++ c.fields) (apps (.free c.minorId) (vars c.fields ++ hs)))
  ids.map fun j =>
    let s := sorts j
    { name := s.recName, universes := recNames, owner := s.family, nparams := P.length,
      nindices := s.indices.length, nmotives := k, nminors := m.length, k := kFlag,
      type := bindRaw false (pre ++ s.indices ++ [major j])
        (apps (.free s.motiveId) (vars s.indices ++ [.free s.majorId])),
      rules := s.ctors.map rule }

/-- A tree whose free locals are among `xs` and whose bound indices are below `d`. -/
def Scoped (xs : List H) (d : Nat) : BlockRaw H → Prop
  | .bound i => i < d
  | .free x => x ∈ xs
  | .app f a => Scoped xs d f ∧ Scoped xs d a
  | .pi a b | .lam a b => Scoped xs d a ∧ Scoped xs (d + 1) b
  | .letE t v b => Scoped xs d t ∧ Scoped xs d v ∧ Scoped xs (d + 1) b
  | .proj _ _ b => Scoped xs d b
  | .sort _ | .const _ _ | .natLit _ | .strLit _ => True

/-- Each binder's domain is scoped by `xs` and the earlier binders. -/
def BinderScope (xs : List H) : List (OpenBinder H) → Prop
  | List.nil => True
  | (x, t) :: bs => Scoped xs 0 t ∧ BinderScope (x :: xs) bs

/-- Every local the generator binds. -/
def genBinderIds {k : Nat} (P : List (OpenBinder H)) (s : Fin k → GenSort H k) : List H :=
  P.map Prod.fst ++ (List.finRange k).flatMap fun j =>
    (s j).indices.map Prod.fst ++ [(s j).majorId, (s j).motiveId] ++
    (s j).ctors.flatMap fun c => c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]

/-- The generator's binder lists match the former arities and the recursive shape of each field. -/
def GenInputWF {k : Nat} (P : List (OpenBinder H)) (s : Fin k → GenSort H k)
    (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) →
      Fin ((s j).ctors[c].fields.length) → Option Nat) : Prop :=
  let ps := P.map Prod.fst
  (genBinderIds P s).Nodup ∧ BinderScope List.nil P ∧ ∀ j,
    (s j).indices.length = arity j ∧ BinderScope ps (s j).indices ∧
    ∀ ci : Fin (s j).ctors.length,
      let c := (s j).ctors[ci]
      let fs := c.fields.map Prod.fst
      BinderScope ps c.fields ∧ c.resultIndices.length = arity j ∧
      (∀ e ∈ c.resultIndices, Scoped (ps ++ fs) 0 e) ∧
      c.ihs.map GenIH.field = (List.finRange c.fields.length).filter
        (fun f => (shape j ci f).isSome) ∧
      ∀ h ∈ c.ihs,
        let pfx := ps ++ fs.take h.field.val
        shape j ci h.field = some h.args.length ∧ BinderScope pfx h.args ∧
        h.indices.length = arity h.target ∧
        ∀ e ∈ h.indices, Scoped (pfx ++ h.args.map Prod.fst) 0 e

end Leap.SessionTheory
