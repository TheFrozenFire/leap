import Proof.Inductive.Recursor

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name)

/-- A nested family instance and the auxiliary name that replaces it. `body` uses the block's global parameter locals. -/
structure NestedFamily where
  auxiliary : Name
  original : Name
  levels : List Level
  parameters : List Expr

/-- The concrete nested family represented by an auxiliary. -/
def NestedFamily.body (f : NestedFamily) : Expr := apps (.const f.original f.levels) f.parameters

/-- An auxiliary constructor and its original constructor, with the auxiliary family it belongs to. -/
structure NestedConstructor where
  auxiliary : Name
  original : Name
  family : Name

/-- The finite restoration substitution of a nested block. Recursor renaming has priority; family and constructor templates abstract the block's global parameters. -/
structure Restoration where
  parameters : List Local
  families : List NestedFamily
  constructors : List NestedConstructor
  recursors : List (Name × Name)

/-- The auxiliary template of a family or constructor. Constructor templates retain the container instance's levels and parameters. -/
def Restoration.template (m : Restoration) (n : Name) : Option Expr := do
  if let some f := m.families.find? (fun f => f.auxiliary == n) then
    return bindLambda m.parameters f.body
  let c ← m.constructors.find? (fun c => c.auxiliary == n)
  let f ← m.families.find? (fun f => f.auxiliary == c.family)
  return bindLambda m.parameters (apps (.const c.original f.levels) f.parameters)

/-- Capture-avoiding instantiation of a syntactic lambda parameters. This is template substitution, not evaluator conversion. -/
inductive InstantiateLambda : Expr → List Expr → Expr → Prop
  | nil {e} : InstantiateLambda e [] e
  | cons {a b x xs result} : InstantiateLambda (b.instantiate1Lift x 0) xs result →
      InstantiateLambda (.lam a b) (x :: xs) result

/-- A head is unaffected by the finite nested restoration substitution. -/
def Restoration.Ordinary (m : Restoration) (e : Expr) : Prop :=
  ∀ n us, e.getAppFn = .const n us →
    m.recursors.find? (fun p => p.1 == n) = none ∧ m.template n = none

/-- Nested restoration on mathematical expressions. Mapped heads replace their whole application spine; ordinary heads restore subexpressions structurally. Auxiliary applications must supply all block parameters. -/
inductive Restores (m : Restoration) : Expr → Expr → Prop
  | recursor {old new us xs ys} : (old, new) ∈ m.recursors →
      List.Forall₂ (Restores m) xs ys →
      Restores m (apps (.const old us) xs) (apps (.const new us) ys)
  | auxiliary {n us template parameters suffix parameters' suffix' body} :
      m.recursors.find? (fun p => p.1 == n) = none → m.template n = some template →
      parameters.length = m.parameters.length →
      List.Forall₂ (Restores m) parameters parameters' → List.Forall₂ (Restores m) suffix suffix' →
      InstantiateLambda template parameters' body →
      Restores m (apps (.const n us) (parameters ++ suffix)) (apps body suffix')
  | bvar {i} : Restores m (.bvar i) (.bvar i)
  | fvar {i ty} : Restores m (.fvar i ty) (.fvar i ty)
  | sort {u} : Restores m (.sort u) (.sort u)
  | const {n us} : m.Ordinary (.const n us) → Restores m (.const n us) (.const n us)
  | app {f a f' a'} : m.Ordinary (.app f a) → Restores m f f' → Restores m a a' →
      Restores m (.app f a) (.app f' a')
  | pi {a b a' b'} : Restores m a a' → Restores m b b' →
      Restores m (.forallE a b) (.forallE a' b')
  | lam {a b a' b'} : Restores m a a' → Restores m b b' →
      Restores m (.lam a b) (.lam a' b')
  | letE {a v b a' v' b'} : Restores m a a' → Restores m v v' → Restores m b b' →
      Restores m (.letE a v b) (.letE a' v' b')
  | proj {n i a a'} : Restores m a a' → Restores m (.proj n i a) (.proj n i a')
  | lit {l} : Restores m (.lit l) (.lit l)

/-- Syntactic Π-prefix substitution used when specializing a container at nested parameters. -/
inductive InstantiateParameters : Expr → List Expr → Expr → Prop
  | nil {e} : InstantiateParameters e [] e
  | cons {a b x xs out} : InstantiateParameters (b.instantiate1Lift x 0) xs out →
      InstantiateParameters (.forallE a b) (x :: xs) out

/-- An auxiliary type is the original container's type, with universe and parameter instantiation, reclosed over the block parameters. The original container is an existing inductive member. -/
def AuxiliaryFormer (params : List Local) (f : NestedFamily)
    (original auxiliary : Former) : Prop :=
  original.signature.name = f.original ∧ auxiliary.signature.name = f.auxiliary ∧
  original.signature.levelParams.length = f.levels.length ∧
  f.parameters.length = original.nparams ∧ auxiliary.nparams = params.length ∧
  auxiliary.nindices = original.nindices ∧
  ∃ instantiated,
    InstantiateParameters
      (original.signature.type.instantiateLevelParams original.signature.levelParams f.levels)
      f.parameters instantiated ∧ auxiliary.signature.type = bindPi params instantiated

/-- Opening a syntactic prefix of Π or λ binders, as required by nested recursor restoration. -/
inductive OpenBinders : Expr → List Expr → Expr → Prop
  | nil {e} : OpenBinders e [] e
  | pi {a b x xs out} : OpenBinders (b.instantiate1Lift x 0) xs out →
      OpenBinders (.forallE a b) (x :: xs) out
  | lam {a b x xs out} : OpenBinders (b.instantiate1Lift x 0) xs out →
      OpenBinders (.lam a b) (x :: xs) out

/-- Restore an expression below the global parameter binders and close it with the original binder kind. Templates therefore receive parameter locals rather than loose variables. -/
def RestoresBinders (m : Restoration) (e out : Expr) : Prop :=
  ∃ body restored, OpenBinders e (arguments m.parameters) body ∧ Restores m body restored ∧
    out = match e with
      | .lam _ _ => bindLambda m.parameters restored
      | _ => bindPi m.parameters restored

/-- Restoring a recursor replaces its type, rule constructors, rule bodies and parent while retaining all argument counts and the K-like flag. The global parameter binders are opened and reclosed by the caller. -/
def RestoredRecursor (m : Restoration) (generated restored : Recursor) : Prop :=
  restored.signature.name =
    ((m.recursors.find? (fun p => p.1 == generated.signature.name)).map Prod.snd).getD generated.signature.name ∧
  restored.signature.levelParams = generated.signature.levelParams ∧
  RestoresBinders m generated.signature.type restored.signature.type ∧
  restored.nparams = generated.nparams ∧ restored.nindices = generated.nindices ∧
  restored.nmotives = generated.nmotives ∧ restored.nminors = generated.nminors ∧ restored.k = generated.k ∧
  restored.parent = ((m.families.find? (fun f => f.auxiliary == generated.parent)).map NestedFamily.original).getD generated.parent ∧
  List.Forall₂ (fun g r => r.ctor =
      ((m.constructors.find? (fun c => c.auxiliary == g.ctor)).map NestedConstructor.original).getD g.ctor ∧
    r.nfields = g.nfields ∧ RestoresBinders m g.rhs r.rhs) generated.rules restored.rules

end Kernel.Proof.Inductive
