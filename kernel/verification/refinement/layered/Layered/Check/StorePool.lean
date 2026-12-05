import Layered.Check.CheckSoundness

/-!
# Valid stores of an input's pool

A pooled store is fresh, or it belongs to a dead context of the input's generations whose store invariant holds at the input.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Invariant on every cached worker `nbe.Store` in `inp.stores.val`: either freshly cleared
(`generation = none`, holding `StoreInv W' Ghost.init` for every world and environment) or tagged
with a valid dead context `ctx` (`generation ≤ inp.generations`, agreeing with `inp.context` and
every queued job of the same generation) satisfying `StoreInv` on `(inp.t, inp.env, ctx)`, whose positive native
verdicts name cells of the input's name arena. -/
def StorePoolEntryOK (inp : parse.Input) (rows : U32 → Option env.Decl) (s : nbe.Store) : Prop :=
  (s.generation = none ∧
    ∀ W' ev', StoreInv W' Ghost.init s ev' ∧ ∀ lid, Ghost.init.locals s.context.val lid = none) ∨
  (∃ (ctx : synthetic.Context) (G : Ghost),
    s.generation = some ctx.generation ∧
    ctx.live = false ∧
    ctx.generation.val ≤ inp.generations.val ∧
    (ctx.generation = inp.context.generation → ctx = inp.context) ∧
    (∀ j ∈ inp.jobs.val, j.context.generation = ctx.generation → j.context = ctx) ∧
    KnownOK inp.env ctx ctx.known ∧
    EnvOK inp.t inp.env ctx rows ∧
    StoreInv (staticWorld inp.t inp.env ctx ctx.known) G s inp.env ∧
    (∀ lid, G.locals s.context.val lid = none) ∧
    ∀ n, (n, true) ∈ s.native.contents.entries → n.val < arenaLen inp.env.names)

end Layered.Check
