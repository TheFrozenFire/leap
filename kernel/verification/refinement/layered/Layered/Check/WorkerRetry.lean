import Layered.Check.FlushFrames
import Layered.Check.NativeVerdicts
import Layered.Check.GenerateStages
import Layered.Check.Transaction

/-! # The verdict-map writeback between two worker attempts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Authorization resumes the worker at the same readable cells. The map returned by
the verifier is installed on the actual saved store, preserving the ghost for its locals. -/
theorem worker_retry_writeback (vf : VerifierFrame)
    {t out : term.Terms} {ev ctx rows} {s : nbe.Store} {op verdict vs back updated} {G : Ghost}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (envOK : EnvOK t ev ctx rows) (dead : ctx.live = false)
    (known : nbe.Known.new ev ctx = Result.ok ctx.known)
    (resolutions : KnownResolutions ev ctx ctx.known) (closed : DeclsClosed t ev)
    (receipts : VerdictsOK t ev ctx s.native) (key : s.verdict_known = ctx.known)
    (store : StoreInv (staticWorld t ev ctx ctx.known) G s ev)
    (locals : ∀ lid, G.locals s.context.val lid = none)
    (take : nbe.Store.verdicts s = Result.ok (vs, back))
    (authorize : native.authorized t ev ctx vs op = Result.ok (verdict, out, updated)) :
    let resumed := back updated
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    arenaVals out.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals out.scope.«meta» = arenaVals t.scope.«meta» ∧ arenaVals out.u.levels = arenaVals t.u.levels ∧
    SameFork t.scope.nodes out.scope.nodes ∧ SameFork t.scope.«meta» out.scope.«meta» ∧
    SameFork t.u.levels out.u.levels ∧ EnvOK out ev ctx rows ∧ DeclsClosed out ev ∧
    staticWorld out ev ctx ctx.known = staticWorld t ev ctx ctx.known ∧
    resumed.generation = s.generation ∧ resumed.verdict_known = ctx.known ∧
    HolderOK out ev resumed.verdict_known resumed.native ∧
    StoreInv (staticWorld out ev ctx ctx.known) G resumed ev ∧
    ∀ lid, G.locals resumed.context.val lid = none := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨hs', hl', hi', nvals, mvals, lvals, nf, mf, lf, -⟩ :=
    vf _ _ _ _ _ _ _ _ _ _ hs hl hi envOK known resolutions closed receipts authorize
  have nodes := arenaCell_agree hs.terms.nodesWF hs'.terms.nodesWF nvals
  have levels := arenaCell_agree hl.mem hl'.mem lvals
  have env' : EnvOK out ev ctx rows := envOK_of_cells_eq envOK rfl rfl rfl envOK.namesWF
    rfl (fun _ => rfl) (congrFun nodes) (arenaLen_agree hl.mem hl'.mem lvals)
  have world := staticWorld_congr_env_cells (kn := ctx.known) dead envOK env' (congrFun nodes)
    (congrFun levels) (fun _ => rfl) (fun _ => rfl)
  have fresh := (authorized_verdicts vf hs hl hi envOK known resolutions closed receipts authorize).1
  refine ⟨hs', hl', hi', nvals, mvals, lvals, nf, mf, lf, env', closed.of_cells nodes,
    world, rfl, key, key ▸ fresh.holder resolutions, ?_, locals⟩
  apply store.mono_world_with_native (world ▸ WorldExtends.refl _)
  exact VerdictsOK.nativeOK_static fresh

end Layered.Check
