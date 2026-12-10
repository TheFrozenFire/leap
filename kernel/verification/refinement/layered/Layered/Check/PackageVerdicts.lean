import Layered.Check.PackageContext
import Layered.Check.PooledVerdicts
import Layered.Check.NativeVerdicts
import Layered.Nbe.Physical.InitEngine

/-! # The checking store a package takes and the verdict map it returns -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

namespace Layered.Check

/-- The base-seeding loop of `stage_store` (`parse.rs`) changes only the native map, and every positive verdict
it leaves comes from the store or from the base map. -/
private theorem stage_seed_loop (P : U32 → Prop)
    (xs : List (U32 × Bool)) (store out : nbe.Store)
    (h : parse.Input.stage_store_loop ⟨xs⟩ store = Result.ok out)
    (hc : ∀ n, (n, true) ∈ store.native.contents.entries → P n)
    (hb : ∀ n, (n, true) ∈ xs → P n) :
    out = { store with native := out.native } ∧ (∀ n, (n, true) ∈ out.native.contents.entries → P n) := by
  sorry

/-- `stage_store` (`parse.rs`) selects the checking store for the context, leaving the default store behind;
the base supplies missing verdicts only when its key is the context's. The selected store has the context's
key and verdicts valid at the input. -/
theorem stage_store_frame {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store}
    (res : KnownResolutions inp.env ctx ctx.known)
    (holder : HolderOK inp.t inp.env checks.verdict_known checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    ∃ selected, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok rest ∧
      nbe.Store.for_context checks ctx = Result.ok selected ∧
      store = { selected with native := store.native } ∧ store.verdict_known = ctx.known ∧
      VerdictsOK inp.t inp.env ctx store.native ∧ HolderOK inp.t inp.env store.verdict_known store.native := by
  sorry

/-- Every positive verdict of `s'` comes from `s` or from the base verdicts `base`, each under a key equal to
`s'`'s. Negative verdicts are unconstrained: receipts are owed only for positive entries (`VerdictsOK`). -/
def VerdictsFrom (s' s : nbe.Store) (base : nbe.Known × NativeVerdicts) : Prop :=
  ∀ m, (m, true) ∈ s'.native.contents.entries →
    ((m, true) ∈ s.native.contents.entries ∧ s'.verdict_known = s.verdict_known) ∨
    ((m, true) ∈ base.2.contents.entries ∧ s'.verdict_known = base.1)

theorem VerdictsFrom.refl (s : nbe.Store) (base : nbe.Known × NativeVerdicts) : VerdictsFrom s s base :=
  fun _ hm => .inl ⟨hm, rfl⟩

theorem VerdictsFrom.trans {s'' s' s : nbe.Store} {base : nbe.Known × NativeVerdicts}
    (h2 : VerdictsFrom s'' s' base) (h1 : VerdictsFrom s' s base) : VerdictsFrom s'' s base := fun m hm => by
  rcases h2 m hm with ⟨hm', hk⟩ | hb
  · rcases h1 m hm' with ⟨hm0, hk'⟩ | ⟨hb0, hk'⟩
    · exact .inl ⟨hm0, hk.trans hk'⟩
    · exact .inr ⟨hb0, hk.trans hk'⟩
  · exact .inr hb

theorem VerdictsFrom.of_eq {s' s : nbe.Store} (base : nbe.Known × NativeVerdicts) (hn : s'.native = s.native)
    (hk : s'.verdict_known = s.verdict_known) : VerdictsFrom s' s base := fun _ hm => .inl ⟨by rw [← hn]; exact hm, hk⟩

/-- The store `stage_store` (`parse.rs`) selects has the context's key, and its positive verdicts come from the
store it is given under an equal key, or from the base verdicts under the base key. -/
theorem stage_store_from {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    store.verdict_known = ctx.known ∧ VerdictsFrom store checks inp.base_verdicts := by
  sorry

/-- `stage_store` leaves the default store behind; base seeding changes only the native map of the selected
store. -/
theorem stage_store_fields {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    ∃ selected, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok rest ∧
      nbe.Store.for_context checks ctx = Result.ok selected ∧ store = { selected with native := store.native } := by
  sorry

/-- `take_package_store` (`parse.rs`): it reads the context, moves the package verdicts out of the input into a
store, selects that store for the context, and records the receipts of the visible operations into it. The input
keeps everything but its terms and the emptied package verdicts. -/
theorem take_package_store_fields {inp out : parse.Input} {store : nbe.Store}
    (h : parse.Input.take_package_store inp = Result.ok (store, out)) :
    ∃ ctx empty withV staged rest ops,
      parse.views.Input.context inp = Result.ok ctx ∧
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 Bool
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok empty ∧
      nbe.Store.with_verdicts inp.package_verdicts.1 inp.package_verdicts.2 = Result.ok withV ∧
      parse.Input.stage_store { inp with package_verdicts := (nbe.Known.NONE, empty) } withV ctx =
        Result.ok (staged, rest) ∧
      parse.Input.visible_operations { inp with package_verdicts := (nbe.Known.NONE, empty) } = Result.ok ops ∧
      native.record inp.t inp.env ctx staged.native (alloc.vec.Vec.deref ops) = Result.ok (out.t, store.native) ∧
      store = { staged with native := store.native } ∧
      out = { inp with t := out.t, package_verdicts := (nbe.Known.NONE, empty) } := by
  sorry

/-- Taking the package store keeps the term store's invariants and cells, and the store it returns has the
context's key with verdicts valid and held at the recorded terms. -/
theorem take_package_store_frame (vf : VerifierFrame) {inp out : parse.Input} {store : nbe.Store} {rows}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (cached : KnownResolutions inp.env inp.context inp.context.known)
    (hc : DeclsClosed inp.t inp.env)
    (checks : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.take_package_store inp = Result.ok (store, out)) :
    out.env = inp.env ∧ out.context = inp.context ∧ out.generations = inp.generations ∧
      store.verdict_known = inp.context.known ∧
      (EnvOK inp.t inp.env inp.context rows → StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧
        InstOK out.t ∧ EnvOK out.t inp.env inp.context rows ∧ termCell out.t.scope = termCell inp.t.scope ∧
        arenaCell out.t.u.levels = arenaCell inp.t.u.levels ∧ VerdictsOK out.t inp.env inp.context store.native ∧
        HolderOK out.t inp.env store.verdict_known store.native ∧
        TermArenasEq out.t.scope inp.t.scope ∧ PackingKeep inp.t out.t) := by
  sorry

/-- `inductive::check_block` (`inductive.rs:762-773`): a successful block takes the package store, checks the
block with it starting from closedness and literal support, and returns the store's verdicts to the input. -/
theorem check_block_taken {inp out : parse.Input} {inds ctors header recs} {rows}
    (vf : VerifierFrame) (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels)
    (hi : InstOK inp.t) (live : EnvOK inp.t inp.env inp.context rows)
    (cached : CachedContextOK inp) (closed : DeclsClosed inp.t inp.env)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp)
    (checks : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : inductive.check_block inp inds ctors header recs = Result.ok (.Ok (), out)) :
    ∃ store taken checked after afterLiterals,
      parse.Input.take_package_store inp = Result.ok (store, taken) ∧
      inductive.check_block_with_store taken store inds ctors header recs = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧
      store.verdict_known = inp.context.known ∧
      StoreOK taken.t.u.levels taken.t.scope ∧ LevelArenaWF taken.t.u.levels ∧ InstOK taken.t ∧
      EnvOK taken.t inp.env inp.context rows ∧ termCell taken.t.scope = termCell inp.t.scope ∧
      arenaCell taken.t.u.levels = arenaCell inp.t.u.levels ∧ VerdictsOK taken.t inp.env inp.context store.native ∧
      HolderOK taken.t inp.env store.verdict_known store.native ∧
      inductive.check_block_closed taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = Result.ok (.Ok ()) ∧
      inductive.check_block_literals taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs =
        Result.ok (.Ok (), afterLiterals) := by
  sorry

/-- Every engine at the context `ctx` over the terms `t`, the environment `ev` and the known names `kn` has a ghost under
which the store `s` satisfies the store invariant in the engine's world. -/
def StoreInvAt (ctx : synthetic.Context) (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (s : nbe.Store) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = ctx → en.known = kn →
    ∃ G, StoreInv (engineWorld en) G s ev

/-- A reset starts fresh value storage and copies both fields identifying the native receipts. -/
theorem reset_keeping_verdicts_spec {before after : nbe.Store}
    (hs : nbe.Store.reset_keeping_verdicts before = Result.ok after) :
    (∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok fresh ∧
      after = { fresh with native := before.native, verdict_known := before.verdict_known }) ∧
    (∀ W ev, NativeOK W ⟨after, ev⟩ → StoreInv W Ghost.init after ev) := by
  unfold nbe.Store.reset_keeping_verdicts at hs
  obtain ⟨⟨old, replacement⟩, htake, hs⟩ := bind_eq_ok hs
  unfold core.mem.take at htake
  obtain ⟨_, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨fresh, hf, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  refine ⟨⟨fresh, hf, rfl⟩, ?_⟩
  intro W ev hn
  have hs0 := (store_default_inv (W := W) (env := ev) hf).1
  exact hs0.transport (hnat := hn) (by cases hs0.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs0.cache.scopes hs0.scopesValid hs0.scopesBound hs0.lastScopeValid

/-- Finishing a package counts an accepted package and changes nothing else. -/
theorem finish_package_ok {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) :
    r = .Ok () ∧ inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.jobs = inp.jobs ∧
      inp' = { inp with count := inp'.count } := by
  sorry

end Layered.Check
