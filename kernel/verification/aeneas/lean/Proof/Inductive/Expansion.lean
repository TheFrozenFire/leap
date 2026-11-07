import Proof.Inductive.Nested

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name)

/-- A nested occurrence is an existing inductive applied to its parameters, one of which mentions a member of the expanding block. Indices do not trigger auxiliary creation. -/
def NestedOccurrence (existing : Name → Option Former) (names : List Name) (e : Expr) : Prop :=
  ∃ n us args i, existing n = some i ∧ e = apps (.const n us) args ∧
    i.nparams ≤ args.length ∧ ∃ p ∈ args.take i.nparams, occurs names p = true

/-- Replacement by nested auxiliaries on mathematical syntax. The auxiliary case replaces the container's parameter prefix and retains its indices; ordinary applications recurse only when their whole spine is not a nested occurrence. Free-local annotations are retained unchanged. -/
inductive Replaces (existing : Name → Option Former) (names : List Name)
    (universes : List Level) (m : Restoration) : Expr → Expr → Prop
  | auxiliary {f i suffix} : f ∈ m.families → existing f.original = some i →
      f.parameters.length = i.nparams →
      (∃ p ∈ f.parameters, occurs names p = true) →
      (∀ p ∈ f.parameters, p.bvarBound = 0) →
      Replaces existing names universes m
        (apps (.const f.original f.levels) (f.parameters ++ suffix))
        (apps (.const f.auxiliary universes) (arguments m.parameters ++ suffix))
  | bvar {i} : Replaces existing names universes m (.bvar i) (.bvar i)
  | fvar {i ty} : Replaces existing names universes m (.fvar i ty) (.fvar i ty)
  | sort {u} : Replaces existing names universes m (.sort u) (.sort u)
  | const {n us} : ¬ NestedOccurrence existing names (.const n us) →
      Replaces existing names universes m (.const n us) (.const n us)
  | app {f a f' a'} : ¬ NestedOccurrence existing names (.app f a) →
      Replaces existing names universes m f f' → Replaces existing names universes m a a' →
      Replaces existing names universes m (.app f a) (.app f' a')
  | pi {a b a' b'} : Replaces existing names universes m a a' → Replaces existing names universes m b b' →
      Replaces existing names universes m (.forallE a b) (.forallE a' b')
  | lam {a b a' b'} : Replaces existing names universes m a a' → Replaces existing names universes m b b' →
      Replaces existing names universes m (.lam a b) (.lam a' b')
  | letE {a v b a' v' b'} : Replaces existing names universes m a a' →
      Replaces existing names universes m v v' → Replaces existing names universes m b b' →
      Replaces existing names universes m (.letE a v b) (.letE a' v' b')
  | proj {n i a a'} : Replaces existing names universes m a a' →
      Replaces existing names universes m (.proj n i a) (.proj n i a')
  | lit {l} : Replaces existing names universes m (.lit l) (.lit l)

/-- An original constructor keeps every field of its record except its type. The parameter prefix is opened, nested bodies are replaced, and the global parameter telescope is reclosed. -/
def ExpandedConstructor (existing : Name → Option Former) (names : List Name)
    (universes : List Level) (m : Restoration) (source expanded : Constructor) : Prop :=
  ∃ body replaced,
    InstantiateParameters source.signature.type (arguments m.parameters) body ∧
    Replaces existing names universes m body replaced ∧
    expanded = { source with signature := { source.signature with type := bindPi m.parameters replaced } }

/-- An auxiliary constructor specializes an existing container constructor at its universe and parameter instance, then replaces nested bodies. Its field count is the syntactic arity computed before replacement. -/
def AuxiliaryConstructor (existing : Name → Option Former) (names : List Name)
    (universes : List Level) (m : Restoration) (f : NestedFamily) (mapping : NestedConstructor)
    (source expanded : Constructor) : Prop :=
  mapping.family = f.auxiliary ∧ mapping.original = source.signature.name ∧
  source.parent = f.original ∧ source.signature.levelParams.length = f.levels.length ∧
  f.parameters.length = source.nparams ∧
  ∃ body replaced,
    InstantiateParameters
      (source.signature.type.instantiateLevelParams source.signature.levelParams f.levels) f.parameters body ∧
    Replaces existing names universes m body replaced ∧
    expanded.signature.name = mapping.auxiliary ∧ expanded.signature.type = bindPi m.parameters replaced ∧
    expanded.parent = f.auxiliary ∧ expanded.index = source.index ∧
    expanded.nparams = m.parameters.length ∧ expanded.isUnsafe = false ∧
    m.parameters.length ≤ piArity (bindPi m.parameters body) ∧
    expanded.nfields = piArity (bindPi m.parameters body) - m.parameters.length

/-- A complete finite expansion certificate. It records the original prefix, every auxiliary container and constructor, closed nested parameters, and closure under the existing containers' mutual groups. Ordinary `CheckedBlock` checks apply to `expanded`, so strict positivity is checked after all these replacements. This relation certifies a completed expansion, independently of allocation and traversal order. -/
structure ExpandedBlock (existing : Name → Option Former) (existingCtor : Name → Option Constructor)
    (source expanded : Block) (m : Restoration) where
  originalShape : source.Shape
  originalMembership : source.SourceMetadata
  parameterCount : m.parameters.length = source.nparams
  commonParams : expanded.nparams = source.nparams
  commonUniverses : expanded.universes = source.universes
  originalNestedCount : ∀ i ∈ source.formers, i.nested = m.families.length
  formers : List Former
  constructors : List Constructor
  translated : List Constructor
  expandedFormers : expanded.formers = source.formers ++ formers
  expandedConstructors : expanded.constructors = translated ++ constructors
  expandedNames : (formers.map (·.signature.name)) = m.families.map NestedFamily.auxiliary
  expandedCtorNames : (constructors.map (·.signature.name)) = m.constructors.map NestedConstructor.auxiliary
  originalConstructors : List.Forall₂
    (ExpandedConstructor existing expanded.names expanded.levels m) source.constructors translated
  auxiliaryFormers : List.Forall₂ (fun f i => ∃ original, existing f.original = some original ∧
    AuxiliaryFormer m.parameters f original i ∧
    (∀ p ∈ f.parameters, p.bvarBound = 0) ∧
    ∀ member ∈ original.all, ∃ g ∈ m.families,
      g.original = member ∧ g.levels = f.levels ∧ g.parameters = f.parameters) m.families formers
  auxiliaryConstructors : List.Forall₂ (fun mapping ctor =>
    ∃ f ∈ m.families, ∃ original, existingCtor mapping.original = some original ∧
      AuxiliaryConstructor existing expanded.names expanded.levels m f mapping original ctor)
    m.constructors constructors
  containerConstructors : ∀ f ∈ m.families, ∃ original, existing f.original = some original ∧
    ((m.constructors.filter (fun c => c.family == f.auxiliary)).map NestedConstructor.original) = original.ctors
  freshMembers : (expanded.names ++ expanded.constructors.map (·.signature.name)).Nodup
  freshRecursorKeys : (m.recursors.map Prod.fst).Nodup
  freshRecursorNames : (m.recursors.map Prod.snd).Nodup

end Kernel.Proof.Inductive
