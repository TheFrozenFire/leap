import Layered.Check.TermsPrivExt
import Layered.Check.Transaction

/-! A rewind to the verifier's checkpoint truncates the tails of all three arenas. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private def KeepsBase {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

private theorem truncate_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.truncate a n = Result.ok (true, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.truncate at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem drain_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize} {rem}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.drain_from a n = Result.ok (some rem, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.drain_from at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem storage_rewind_keeps_base {s post : scope_backend.Storage} {n : Usize}
    (nb : s.nodes.base.len.val ≤ n.val) (mb : s.«meta».base.len.val ≤ n.val)
    (call : scope_backend.Storage.rewind s n = Result.ok (true, post)) :
    KeepsBase s.nodes post.nodes ∧ KeepsBase s.«meta» post.«meta» := by
  unfold scope_backend.Storage.rewind at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨action, select, call⟩ := bind_eq_ok call
  cases action with
  | inr p =>
    cases Result.ok_injective call
    split at select
    · split at select
      · obtain ⟨⟨bn, an⟩, hn, select⟩ := bind_eq_ok select
        cases bn with
        | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective select))).1
        | true =>
          obtain ⟨⟨bm, am⟩, hm, select⟩ := bind_eq_ok select
          cases bm with
          | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective select))).1
          | true =>
            obtain ⟨_, _, select⟩ := bind_eq_ok select
            obtain ⟨_, _, select⟩ := bind_eq_ok select
            obtain ⟨_, _, select⟩ := bind_eq_ok select
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective select))
            exact ⟨truncate_keeps_base nb hn, truncate_keeps_base mb hm⟩
      · cases Result.ok_injective select
    · cases Result.ok_injective select
  | inl _ =>
    obtain ⟨⟨o, an⟩, hn, call⟩ := bind_eq_ok call
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective call)).1
    | some rem =>
      obtain ⟨⟨b, am⟩, hm, call⟩ := bind_eq_ok call
      cases b with
      | false => cases (Prod.mk.inj (Result.ok_injective call)).1
      | true =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨finish, loop, call⟩ := bind_eq_ok call
        cases finish with
        | inr _ => cases (Prod.mk.inj (Result.ok_injective call)).1
        | inl out =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          obtain ⟨sn, sm, _⟩ := rewind_loop_frame _ _ _ _ loop
          rw [sn, sm]
          exact ⟨drain_keeps_base nb hn, truncate_keeps_base mb hm⟩

/-- At or above each arena's base length rewind preserves the base and privacy of that arena. -/
theorem terms_rewind_keeps_bases {t out : term.Terms} {mark : Usize × Usize}
    (hn : t.scope.nodes.base.len.val ≤ mark.1.val) (hm : t.scope.«meta».base.len.val ≤ mark.1.val)
    (hl : t.u.levels.base.len.val ≤ mark.2.val) (call : term.Terms.rewind t mark = Result.ok out) :
    out.scope.nodes.base = t.scope.nodes.base ∧ out.scope.nodes.private = t.scope.nodes.private ∧
    out.scope.«meta».base = t.scope.«meta».base ∧ out.scope.«meta».private = t.scope.«meta».private ∧
    out.u.levels.base = t.u.levels.base ∧ out.u.levels.private = t.u.levels.private := by
  unfold term.Terms.rewind at call
  obtain ⟨_, rewindN, call⟩ := bind_eq_ok call
  obtain ⟨_, rewindL, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Terms.rewind_nodes at rewindN
  obtain ⟨_, _, rewindN⟩ := bind_eq_ok rewindN
  obtain ⟨_, _, rewindN⟩ := bind_eq_ok rewindN
  obtain ⟨_, _, rewindN⟩ := bind_eq_ok rewindN
  obtain ⟨⟨b, s⟩, rewind, rewindN⟩ := bind_eq_ok rewindN
  obtain ⟨_, checked, rewindN⟩ := bind_eq_ok rewindN
  rw [Layered.Terms.massert_ok checked] at rewind
  cases Result.ok_injective rewindN
  obtain ⟨⟨nbase, npriv⟩, ⟨mbase, mpriv⟩⟩ := storage_rewind_keeps_base hn hm rewind
  unfold term.Universes.rewind at rewindL
  obtain ⟨⟨b, levels, hints⟩, rewind, rewindL⟩ := bind_eq_ok rewindL
  obtain ⟨_, checked, rewindL⟩ := bind_eq_ok rewindL
  rw [Layered.Terms.massert_ok checked] at rewind
  cases Result.ok_injective rewindL
  unfold verified_level_store.rewind at rewind
  obtain ⟨⟨o, arena⟩, drain, rewind⟩ := bind_eq_ok rewind
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective rewind)).1
  | some rem =>
    obtain ⟨_, _, rewind⟩ := bind_eq_ok rewind
    have eq := Result.ok_injective rewind
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, rfl, _⟩ := eq
    exact ⟨nbase, npriv, mbase, mpriv, drain_keeps_base hl drain⟩

/-- Rewinding an extended verifier store to its entry checkpoint restores values and keeps every fork field. -/
theorem verifier_rewind_frame (arc : ArcBaseGetMutLaw) {entry built out : term.Terms} {mark : Usize × Usize}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (checkpoint : term.Terms.checkpoint entry = Result.ok mark) (ext : TermsPrivExt entry built)
    (metaExt : ArenaExtends entry.scope.«meta» built.scope.«meta»)
    (call : term.Terms.rewind built mark = Result.ok out) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    arenaVals out.scope.nodes = arenaVals entry.scope.nodes ∧
    arenaVals out.scope.«meta» = arenaVals entry.scope.«meta» ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
    out.scope.nodes.base = entry.scope.nodes.base ∧ out.scope.nodes.private = entry.scope.nodes.private ∧
    out.scope.«meta».base = entry.scope.«meta».base ∧ out.scope.«meta».private = entry.scope.«meta».private ∧
    out.u.levels.base = entry.u.levels.base ∧ out.u.levels.private = entry.u.levels.private := by
  obtain ⟨nm, lm⟩ := terms_checkpoint_spec store.terms.nodesWF levels.mem checkpoint
  have pn := arenaVals_prefix_of_extends store.terms.nodesWF ext.1.terms.nodesWF ext.nodesExt
  have pm := arenaVals_prefix_of_extends store.terms.metasWF ext.1.terms.metasWF metaExt
  have pl := arenaVals_prefix_of_extends levels.mem ext.2.1.mem ext.levelsExt
  obtain ⟨so, lo, io, nvals, mvals, lvals⟩ :=
    terms_rewind_restores arc store levels ext.1 ext.2.1 pn pm pl nm lm call
  obtain ⟨_, _, _, nb, mb, lb, np, mp, lp, _⟩ := ext
  have bound {α : Type} (a : verified_arena.Arena α) : a.base.len.val ≤ arenaLen a :=
    Nat.le_add_right _ _
  obtain ⟨nb', np', mb', mp', lb', lp'⟩ := terms_rewind_keeps_bases
    (by rw [nb, nm]; exact bound _) (by rw [mb, nm, ← store.terms.len]; exact bound _)
    (by rw [lb, lm]; exact bound _) call
  exact ⟨so, lo, io, nvals, mvals, lvals, nb'.trans nb, np'.trans np, mb'.trans mb, mp'.trans mp,
    lb'.trans lb, lp'.trans lp⟩

end Layered.Check
