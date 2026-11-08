import Proof.Inductive.RestoreBinding
import Proof.Inductive.Nested

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The saved nested substitution reads as a mathematical restoration: global parameter locals, family bodies, constructor renamings and recursor renamings retain their source order. Auxiliary name handles are nonzero because zero is the generated restoration code's sentinel. -/
structure RestorationReading (terms : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (nested : inductive.Nested)
    (recmap : Slice (U32 × U32)) (m : Restoration) : Prop where
  names : Levels.NamesInjective environment.name_keys
  parameters : List.Forall₂ (BinderReading terms environment locals nested.locals)
    nested.params.val m.parameters
  bounded : nested.params.val.length ≤ U32.max
  count : nested.np.val = m.parameters.length
  closingTypes : ∃ types : Nat → ConLeche.Expr, ∀ binder ∈ m.parameters, types binder.id = binder.type
  families : List.Forall₂ (fun raw family =>
    raw.1 ≠ 0#u32 ∧ CNameReads environment raw.1 family.auxiliary ∧
    ExprReads terms environment locals raw.2 family.body) nested.mapping.val m.families
  constructors : List.Forall₂ (fun raw ctor =>
    raw.2.2 ≠ 0#u32 ∧ CNameReads environment raw.1 ctor.auxiliary ∧
    CNameReads environment raw.2.1 ctor.original ∧ CNameReads environment raw.2.2 ctor.family)
    nested.ctor_mapping.val m.constructors
  recursors : List.Forall₂ (fun raw names =>
    CNameReads environment raw.1 names.1 ∧ CNameReads environment raw.2 names.2) recmap.val m.recursors

/-- All components of a saved restoration substitution survive appended term nodes and levels. Its declaration environment and local assignment are fixed. -/
theorem RestorationReading.mono {terms terms' environment locals nested recmap m}
    (reading : RestorationReading terms environment locals nested recmap m)
    (growth : ReadingExtends terms terms' environment environment) :
    RestorationReading terms' environment locals nested recmap m where
  names := reading.names
  parameters := reading.parameters.imp fun _ _ r => r.mono growth
  bounded := reading.bounded
  count := reading.count
  closingTypes := reading.closingTypes
  families := reading.families.imp fun _ _ r => ⟨r.1, r.2.1, r.2.2.mono growth⟩
  constructors := reading.constructors
  recursors := reading.recursors

end Kernel.Proof.Inductive
