import Layered.Check.BaseTransport
import Layered.Check.HolderTransport
import Layered.Check.NativeVerdicts
import Layered.Check.PooledVerdicts
import Layered.Check.VerifierFrameTheorem
import LeapRefinement.Image.FreezeThaw

/-!
# The base verdict holder of a thawed input

`freeze_within` pools the verdicts under the view context's key, records them over the context's
terms, and seals and shares the term storage and the level, name and name-key tables; `thaw` rebuilds
the term storage from its frozen form, shares the other bases again and builds arenas over them, and
installs the recorded verdicts as its base verdicts
(`freeze_within_parts`, `thaw_parts`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.EndStatement Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The names and name-key bases a returning `freeze_tables` gives are what `seal_shared` gives on
the environment's arenas. -/
theorem freeze_tables_bases {ev ev' : env.Environment}
    {names : storage.Base (alloc.sync.Arc Str)} {keys : storage.Base env.NameKey}
    {nm : storage.Map (alloc.sync.Arc Str) U32} {ni : storage.Map env.NameKey U32}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : env.Environment.freeze_tables ev = Result.ok (some (names, keys, nm, ni, decls), ev')) :
    (∃ a, verified_arena.Arena.seal_shared ev.names = Result.ok (some names, a)) ∧
      ∃ a, verified_arena.Arena.seal_shared ev.name_keys = Result.ok (some keys, a) := by
  sorry

/-- `Frozen::renew_pages` renews each table's base. -/
theorem frozen_renew_bases {x y : snapshot.thaw.Frozen} (h : snapshot.thaw.Frozen.renew_pages x = Result.ok y) :
    scope_backend.FrozenStorage.renew_pages x.storage = Result.ok y.storage ∧
      storage.Base.renew_pages x.levels = Result.ok y.levels ∧
      storage.Base.renew_pages x.names = Result.ok y.names ∧
      storage.Base.renew_pages x.name_keys = Result.ok y.name_keys ∧ y.verdicts = x.verdicts := by
  sorry

/-- A refused branch of a freeze returns no frozen product. -/
macro "refused_freeze" h:ident : tactic =>
  `(tactic| first
    | (simp at $h:ident; done)
    | (obtain ⟨_, -, hh⟩ := Leap.Refinement.Fixpoint.bind_eq_ok $h; simp at hh))

/-- A returning freeze took the view context, pooled under its key, recorded over its terms, and
froze the sealed and shared tables with the recorded verdicts, renewed over its budget. -/
theorem freeze_within_parts {input : parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    (h : snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr)) :
    ∃ (c : alloc.sync.Arc synthetic.Context) (known : nbe.Known)
      (verdicts : NativeVerdicts) (ops : Slice U32) (t : term.Terms) (verdicts1 : NativeVerdicts)
      (fr0 : snapshot.thaw.Frozen),
      (fr = fr0 ∨ snapshot.thaw.Frozen.renew_pages fr0 = Result.ok fr) ∧
      parse.views.Input.context input = Result.ok c ∧
      synthetic.Context.impl.known c = Result.ok known ∧
      parse.Input.pooled_verdicts input known = Result.ok verdicts ∧
      native.record input.t input.env c verdicts ops = Result.ok (t, verdicts1) ∧
      (∃ s, scope_backend.Storage.seal_shared t.scope = Result.ok (some fr0.storage, s)) ∧
      (∃ a, verified_arena.Arena.seal_shared t.u.levels = Result.ok (some fr0.levels, a)) ∧
      (∃ a, verified_arena.Arena.seal_shared input.env.names = Result.ok (some fr0.names, a)) ∧
      (∃ a, verified_arena.Arena.seal_shared input.env.name_keys = Result.ok (some fr0.name_keys, a)) ∧
      fr0.verdicts = (known, verdicts1) := by
  sorry

/-- A thaw rebuilds the input's term storage from the frozen one, shares the frozen bases of the level,
name and name-key tables and builds the input's arenas over them, and installs the frozen verdicts. -/
theorem thaw_parts {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : snapshot.thaw.thaw fr threads = Result.ok inp) :
    scope_backend.Storage.from_frozen fr.storage = Result.ok inp.t.scope ∧
    (∃ b, storage.Base.share fr.levels = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.t.u.levels) ∧
    (∃ b, storage.Base.share fr.names = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.env.names) ∧
    (∃ b, storage.Base.share fr.name_keys = Result.ok b ∧
      verified_arena.Arena.from_base b = Result.ok inp.env.name_keys) ∧
    inp.base_verdicts = fr.verdicts := by
  sorry

theorem known_of_impl {c : synthetic.Context} {k : nbe.Known} (h : synthetic.Context.impl.known c = Result.ok k) :
    k = c.known := by
  unfold synthetic.Context.impl.known at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact (Result.ok_injective h).symm

/-- A frozen table keeps the source arena's reads, renewed or not. -/
theorem BaseKeeps.frozen {T : Type} [ArenaRecord T] {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hr : b' = b ∨ storage.Base.renew_pages b = Result.ok b') : BaseKeeps a b' := by
  rcases hr with rfl | hr
  · exact h
  · exact h.renew hr

/-- The base verdicts of a thawed input hold. `freeze_within` pools the verdicts under the view
context's key, records them over the context's terms, and freezes the recorded pair; `thaw` installs
it over tables that extend the recorded terms' and the context's environment's, so the holder the
record gives grows to the thawed input.

Its premises:
- host assumption: the `Arc::get_mut` contract at `storage.Base` (`arc`);
- session facts at the view context the freeze takes (`hctx`), among them the in-memory term, level,
  name and name-key arenas whose layouts the transport reads, and a declaration map without a flat
  part. -/
theorem freeze_thaw_base_holder (arc : ArcBaseGetMutLaw) {input : parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner} {inp : parse.Input}
    (hctx : ∀ c, parse.views.Input.context input = Result.ok c →
      ∃ rows, StoreOK input.t.u.levels input.t.scope ∧ LevelArenaWF input.t.u.levels ∧ InstOK input.t ∧
        EnvOK input.t input.env c rows ∧ nbe.Known.new input.env c = Result.ok c.known ∧
        KnownResolutions input.env c c.known ∧ DeclsClosed input.t input.env ∧
        HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2 ∧
        (∀ s ∈ input.stores.val, HolderOK input.t input.env s.verdict_known s.native) ∧
        InMemoryArenaWF input.env.name_keys ∧ input.env.decls.flat = none)
    (hf : snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr))
    (ht : snapshot.thaw.thaw fr threads = Result.ok inp) :
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 := by
  sorry

#print axioms freeze_thaw_base_holder

end Layered.Check
