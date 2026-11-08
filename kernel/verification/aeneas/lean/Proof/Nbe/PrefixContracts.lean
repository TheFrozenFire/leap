import Proof.Nbe.Contracts
import Proof.Nbe.MemoPrefixDefs

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- Prefix safety also preserves the certificates needed by later memo replays. -/
def ValuePrefixPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result nbe.V nbe.Failure × nbe.Engine) : Prop :=
  PrefixPost W names n self out ∧ MemoPrefixes W (Rd.ofEngine names out.2)

/-- A unary helper preserves both its input prefix and all memo-prefix evidence. -/
def ValuePrefixContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v → MemoPrefixes W (Rd.ofEngine names self) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      ValuePrefixPost W names n self out

/-- A step's state and optional reduct stay inside the permitted local prefix. -/
def StepPrefixPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    MemoPrefixes W (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok (some v) → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- A reduction step preserves the prefix also when it declines to reduce or returns an error. -/
def StepPrefixContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v → MemoPrefixes W (Rd.ofEngine names self) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      StepPrefixPost W names n self out

/-- The head-dispatched step callback uses the immutable neutral key's local prefix. -/
def StepClosurePrefixContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.step.closure → nbe.Engine →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ head sp v self out, f (head, sp, v) self = ok out → ∀ G Δ a,
    Inv W G Δ names self → (Rd.ofEngine names self).slotVal v = some (.Neutral head sp) →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    MemoPrefixes W (Rd.ofEngine names self) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      StepPrefixPost W names n self out

/-- The weak-head loop's continuation is a successful value result in its current engine. -/
def whnfLoopResult : Sum (nbe.Engine × nbe.V)
    (core.result.Result nbe.V nbe.Failure × nbe.Engine) →
    core.result.Result nbe.V nbe.Failure × nbe.Engine
  | .inl (en, v) => (.Ok v, en)
  | .inr out => out

/-- Weak-head iteration preserves the prefix of its current value. -/
def WhnfLoopPrefixContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → U32 → env.Environment →
      Result (Sum (nbe.Engine × nbe.V) (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ self start cur mark env out, f self start cur mark env = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) cur a →
    a.Below Δ.depth → G.UsableVal Δ cur → MemoPrefixes W (Rd.ofEngine names self) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      ValuePrefixPost W names n self (whnfLoopResult out)

end Kernel.Proof.Nbe
