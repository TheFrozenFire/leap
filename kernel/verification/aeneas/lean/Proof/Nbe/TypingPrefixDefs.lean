import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- A scalar or value result preserves its local footprint and a property of its final reading. -/
def ReadFootprintPost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (n : Nat) (self : nbe.Engine) (out : core.result.Result α nbe.Failure × nbe.Engine)
    (Q : Rd → α → Prop) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ a, out.1 = .Ok a → Q (Rd.ofEngine names out.2) a

/-- Term inference preserves the source prefix at either checking grade. -/
def InferFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Bool → nbe.EnvId → U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ check, EvalFootprintContract W names (fun self env e => f self check env e)

/-- A binder callback's value stays in the common prefix of its environment, source and argument. -/
def InferBinderFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env e v out, f self env e v = ok out → ∀ G Δ σ a,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) v a → σ.Below Δ.depth → a.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ v → TermScoped W Δ.termLocals.length e →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e →
      σ.LocalPrefix W n → a.LocalPrefix W n → PrefixPost W names n self out

/-- A level callback preserves the prefix shared by its environment, source and argument. -/
def InferLevelBinderFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env e v out, f self env e v = ok out → ∀ G Δ σ a,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) v a → σ.Below Δ.depth → a.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ v → TermScoped W Δ.termLocals.length e →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e →
      σ.LocalPrefix W n → a.LocalPrefix W n → ReadFootprintPost W names n self out (fun _ _ => True)

/-- A captured value and binder argument jointly bound a level callback's local creations. -/
def ValueBinderLevelFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self p x out, f self p x = ok out → ∀ G Δ P X,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
    ReadsVal (Rd.ofEngine names self) x X → P.Below Δ.depth → X.Below Δ.depth →
    G.UsableVal Δ p → G.UsableVal Δ x →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n → X.LocalPrefix W n →
      ReadFootprintPost W names n self out (fun _ _ => True)

/-- Typing a neutral preserves every source prefix containing its head and eliminations. -/
def SpineTypeFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey) (check : Bool)
    (f : nbe.Engine → nbe.Head → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self h sp out, f self h sp = ok out → ∀ G Δ v ch es,
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .head h ch → Reads (Rd.ofEngine names self) .spine sp es →
    (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (CVal.neutral ch es).LocalPrefix W n →
    PrefixPost W names n self out

end Kernel.Proof.Nbe
