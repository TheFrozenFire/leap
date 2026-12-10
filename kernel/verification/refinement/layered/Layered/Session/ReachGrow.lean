import Layered.Session.FlushReady
import Layered.Session.ReadyRows
import Layered.Check.PoolGrowth
import Layered.Check.NdjsonBuilders
import Layered.Check.ValidateAllDeps

/-!
# Growth of an input's terms

A call that only grows an input's terms keeps the frames' term chain (`chain_grow`), a check's captured arenas (`capture_grow`), a pooled store's entry invariant (`StorePoolEntryOK.ofTerms`) and a queued job's record (`JobOf.ofTerms`) along the larger arenas.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

variable {inp : parse.Input} {t' : term.Terms}

/-- A chain of prefixes ending at `a` still is one when its last element grows. -/
theorem chain_grow {l : List term.Terms} {a b : term.Terms} (h : (l ++ [a]).Pairwise TermsPrefix)
    (hab : TermsPrefix a b) : (l ++ [b]).Pairwise TermsPrefix := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  rw [List.mem_singleton] at hy
  subst hy
  exact (h.2.2 x hx a (List.mem_singleton_self a)).trans hab

theorem capture_grow (hxN : TermArenasExtend inp.t.scope t'.scope)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels) :
    CellsLe (av (captureArenas inp)) (av (captureArenas { inp with t := t' })) := by
  refine ⟨fun i x h => ?_, fun i x h => ?_, fun i x h => h⟩
  · simp only [av, captureArenas, Option.map_eq_some_iff] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hxN _ _ hy, rfl⟩
  · simp only [av, captureArenas, Option.map_eq_some_iff] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hxL _ _ hy, rfl⟩

theorem StorePoolEntryOK.ofTerms {rows : U32 → Option env.Decl} {s : nbe.Store}
    (hxN : TermArenasExtend inp.t.scope t'.scope) (hxL : ArenaExtends inp.t.u.levels t'.u.levels)
    (hlw : ArenaWF inp.t.u.levels) (hlw' : ArenaWF t'.u.levels)
    (entry : StorePoolEntryOK inp rows s) : StorePoolEntryOK { inp with t := t' } rows s := by
  have rk : RowsKept inp.env inp.env := fun _ d hd => ⟨d, hd, RowKept.refl d⟩
  have hold : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK t' inp.env k vs :=
    fun h => HolderOK.grow h hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) rk
  rcases entry with ⟨gen, h, vals⟩ | ⟨tag, gen, dead, bound, h, named, readers⟩
  · exact .inl ⟨gen, hold h, vals⟩
  refine .inr ⟨tag, gen, dead, bound, hold h, named, ?_⟩
  intro reader ctx elig same
  have elig0 : PoolEligible inp reader ctx := by
    cases elig with
    | captured h => exact .captured h
    | queued m => exact .queued m
    | batch i m => exact .batch i m
  obtain ⟨tagEq, jr, G, hrows, known, env, inv, empty⟩ := readers reader ctx elig0 same
  have dead' : ctx.live = false := tagEq ▸ dead
  have env' : EnvOK t' reader ctx jr := env.grow hxN hlw hlw' hxL
  have hX := staticWorld_extends_grow (kn := ctx.known) dead' env env' hxN hxL (ArenaExtends.refl _)
    (ArenaExtends.refl _) (fun _ _ h => h)
  refine ⟨tagEq, jr, G, hrows, known, env', inv.mono_world hX fun n op _ hop => ?_, empty⟩
  exact (staticWorld_natOp_of_cell (t0 := inp.t) (t1 := t') (ctx0 := ctx) (ctx1 := ctx) (kn0 := ctx.known)
    (kn1 := ctx.known) env.namesWF env.namesWF rfl).symm.trans hop

theorem JobOf.ofTerms {H : HistoryCut} {Q : List SubmittedRecord} {rows : U32 → Option env.Decl} {s : JobSlot}
    (h : JobOf H Q inp rows s) (hxN : TermArenasExtend inp.t.scope t'.scope)
    (hxL : ArenaExtends inp.t.u.levels t'.u.levels) (hlw : ArenaWF inp.t.u.levels)
    (hlw' : ArenaWF t'.u.levels) : JobOf H Q { inp with t := t' } rows s :=
  { h with
    env := h.env.grow hxN hlw hlw' hxL
    closed := jobClosed_grow h.closed hxN }

theorem _root_.Layered.Check.ArenaGrowth.valsPrefix {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaGrowth a b) :
    arenaVals a <+: arenaVals b := by
  unfold arenaVals
  rw [h.base]
  exact List.prefix_append_right_inj _ |>.mpr h.tail

theorem _root_.Layered.Check.TermArenaGrowth.termsPrefix {a b : term.Terms} (h : TermArenaGrowth a b) : TermsPrefix a b :=
  ⟨h.nodes.valsPrefix, h.metas.valsPrefix, h.levels.valsPrefix⟩

end Layered.Session
