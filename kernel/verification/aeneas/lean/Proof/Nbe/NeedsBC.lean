import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.NeedsBC

/-- A nonsaturated term mask certifies every variable it omits. -/
def MaskSound (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e mask, nbe.Engine.view self = ok view → (W.node e).isSome →
    nbe.View.mask view e = ok mask → mask ≠ scope_backend.ALL_VARIABLES →
    ∀ i, mask.val.testBit i = false → Avoids W e i

/-- Spine metadata agrees with the elimination sequence read from its links. -/
def SpineMetadata (R : Rd) : Prop :=
  ∀ sp (node : nbe.SpineNode) es,
    R.s.spines.val[sp.val]? = some node → Reads R .spine sp es →
      node.len.val = es.length ∧ node.projections.val =
        (es.filter fun | .app _ => false | .proj .. => true).length

/-- The absent-argument scanner certifies every bit it returns. -/
def AbsentArgumentsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n mask self', nbe.Engine.absent_arguments self n = ok (mask, self') →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self (.Ok mask, self') (fun _ _ _ result =>
        ∀ i, i < 64 → result.val.testBit i = true → AbsentArg W n i)

/-- Universe parameter construction preserves the engine invariant and reads
 each result at the corresponding structural parameter. -/
def ParameterLevelsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self (ps : alloc.vec.Vec Std.U32) cps levels u,
    List.Forall₂ (Spec.CNameReads self.env) ps.val cps →
    term.Universes.param_levels self.s.u (alloc.vec.Vec.deref ps) = ok (levels, u) →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self
        (.Ok levels, { self with s := { self.s with u } })
        (fun _ _ R result => List.Forall₂ R.LvlReads result.val (paramLevels cps))

/-- Level-list interning preserves the invariant and the supplied readings. -/
def LevelListSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self levels l self', nbe.Engine.list self levels = ok (l, self') →
    ∀ G Δ us, Inv W G Δ names self →
      List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us →
      EnginePost W names G Δ self (.Ok l, self') (fun _ _ R result => R.LvlsReads result us)

end Kernel.Proof.Nbe.NeedsBC
