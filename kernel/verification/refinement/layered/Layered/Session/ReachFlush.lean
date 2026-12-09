import Layered.Session.ReachGrow
import Layered.Session.Flush
import Layered.Check.FlushPhys
import Layered.Check.FlushFields
import Layered.Nbe.WorldMono

/-!
# Facts used across a flush

A worker certificate moves to a larger world (`DeclDerivesCert.mono_world`), an environment's journal and arena values move along equal cells (`envJournaled_of_vals`, `arenaVals_of_cells`), and the flush's error mapping keeps an accepted verdict (`flush_map_err`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

theorem _root_.Layered.Check.DeclDerivesCert.mono_world {W W' : Layered.Nbe.World} (hX : WorldExtends W W') {d : env.Decl}
    {value : Option U32} {thm : Bool} (h : DeclDerivesCert W d value thm) : DeclDerivesCert W' d value thm := by
  obtain ⟨Δ, τ, u, empty, safe, params, inferred, sort, prop, checked⟩ := h
  exact ⟨Δ, τ, u, empty, safe, params, inferred.mono_world hX, sort.mono_world hX, prop,
    fun v hv => (checked v hv).mono_world hX⟩

theorem envJournaled_of_vals {ev ev' : env.Environment} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : arenaVals ev'.names = arenaVals ev.names) (hk : arenaVals ev'.name_keys = arenaVals ev.name_keys) :
    EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw hn hk⟩

theorem arenaVals_of_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (wa : InMemoryArenaWF a) (wb : InMemoryArenaWF b)
    (h : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun i => by rw [← arenaCell_eq_vals wb, ← arenaCell_eq_vals wa, h]

theorem flush_map_err {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {t t' : term.Terms}
    (h : core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t')) : r = .Ok () ∧ t' = t := by
  cases r with
  | Ok u =>
    rw [Leap.Host.mapErrDiag_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | Err e =>
    rw [Leap.Host.mapErrDiag_err] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

end Layered.Session
