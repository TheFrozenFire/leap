import Proof.Nbe.NeedsBE

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe.NeedsBE

/-- Natural interning allocates no term-level local. -/
def NatFootprintSpec : Prop :=
  ∀ self n v self', nbe.Engine.nat self n = ok (v, self') → LocalFootprint 0 self self'

/-- Constant naming allocates no term-level local. -/
def NamedFootprintSpec : Prop :=
  ∀ self n levels v self', nbe.Engine.named self n levels = ok (v, self') → LocalFootprint 0 self self'

/-- Neutral elimination interning allocates no term-level local. -/
def NeutralAppFootprintSpec : Prop :=
  ∀ self f elim v self', nbe.Engine.neutral_app self f elim = ok (v, self') → LocalFootprint 0 self self'

/-- Reduction preserves the reachable term-level local prefix of its input. -/
def WhnfFootprintSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ValFootprintContract W names (Proof.Core.whnf fs)

/-- Full type checking preserves the reachable term-level local prefix of its input. -/
def CheckedTypeFootprintSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ValFootprintContract W names (Proof.Core.checked_type fs)

end Kernel.Proof.Nbe.NeedsBE
