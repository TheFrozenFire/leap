import Layered.Check.NativeVerdicts
import Layered.Nbe.Physical.InitEngine

/-! # The verdict map recorded before a package is installed -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

namespace Layered.Check

private theorem seed_loop (P : U32 → Prop)
    (xs : List (U32 × Bool)) (inp out : parse.Input)
    (h : parse.Input.record_check_verdicts_loop inp ⟨xs⟩ = ok out)
    (hc : ∀ n, (n, true) ∈ inp.checks.native.contents.entries → P n)
    (hb : ∀ n, (n, true) ∈ xs → P n) :
    out = { inp with checks := { inp.checks with native := out.checks.native } } ∧
      (∀ n, (n, true) ∈ out.checks.native.contents.entries → P n) := by
  induction xs generalizing inp with
  | nil =>
    rw [parse.Input.record_check_verdicts_loop] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, hc⟩
  | cons p xs ih =>
    obtain ⟨k, v⟩ := p
    rw [parse.Input.record_check_verdicts_loop] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨entry, back⟩, hent, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, set⟩, hins, h⟩ := bind_eq_ok h
    have seeded : ∀ n, (n, true) ∈ (back (set b)).contents.entries → P n := by
      unfold std.collections.hash.map.HashMap.entry at hent
      rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u32] at hent
      simp only [bind_ok] at hent
      split at hent
      · rename_i stored old hfind
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
        have hmem := List.mem_of_find?_eq_some hfind
        intro n hn
        obtain ⟨⟨m, w⟩, hm, he⟩ := List.mem_map.mp hn
        have hmn := (Prod.mk.inj he).1
        subst n
        have hw := (Prod.mk.inj he).2
        by_cases same : m = stored
        · simp only [same, ↓reduceIte] at hw
          exact hc m (by simpa only [same, ← hw] using hmem)
        · simp only [same, ↓reduceIte] at hw
          exact hc m (by simpa only [← hw] using hm)
      · split at hent
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
          intro n hn
          rcases List.mem_cons.mp hn with he | hold
          · cases he; exact hb _ (List.mem_cons_self ..)
          · exact hc n (List.mem_filter.mp hold).1
        · simp at hent
    obtain ⟨hout, hv⟩ := ih _ h seeded (fun n hn => hb n (List.mem_cons_of_mem _ hn))
    exact ⟨hout, hv⟩

/-- The matching base map may seed package checks under the live context. -/
def PackageBaseVerdicts (inp : parse.Input) : Prop :=
  ∀ heads, parse.Input.live_heads inp = ok heads →
    core.array.equality.PartialEqArray.eq
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) heads inp.base_verdicts.1 = ok true →
    VerdictsOK inp.t inp.env synthetic.Context.LIVE inp.base_verdicts.2

/-- Header construction interns universe levels and preserves the inputs to package recording. -/
theorem package_verdicts_at_header {input header : parse.Input} {kn : nbe.Known}
    (shape : header = { input with t := header.t }) (scope : header.t.scope = input.t.scope)
    (levels : ArenaExtends input.t.u.levels header.t.u.levels)
    (res : KnownResolutions input.env synthetic.Context.LIVE kn) (closed : DeclsClosed input.t input.env)
    (checks : VerdictsOK input.t input.env synthetic.Context.LIVE input.checks.native)
    (base : PackageBaseVerdicts input) :
    KnownResolutions header.env synthetic.Context.LIVE kn ∧ DeclsClosed header.t header.env ∧
    VerdictsOK header.t header.env synthetic.Context.LIVE header.checks.native ∧ PackageBaseVerdicts header := by
  have envEq : header.env = input.env := by rw [shape]
  have checkEq : header.checks = input.checks := by rw [shape]
  have baseEq : header.base_verdicts = input.base_verdicts := by rw [shape]
  have grow (vs : NativeVerdicts) (hv : VerdictsOK input.t input.env synthetic.Context.LIVE vs) :
      VerdictsOK header.t input.env synthetic.Context.LIVE vs :=
    hv.grow (by rw [scope]; exact .refl _) levels (.refl _) (.refl _) (fun _ _ _ p => p)
      (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)
  refine ⟨envEq ▸ res, envEq ▸ closed.of_cells (by rw [scope]), ?_, ?_⟩
  · rw [checkEq, envEq]
    exact grow _ checks
  · intro heads hheads hmatch
    rw [baseEq] at hmatch ⊢
    rw [envEq]
    exact grow _ (base heads (by simpa only [parse.Input.live_heads, envEq] using hheads) hmatch)

/-- Recording can update the native map and the term store. All other fields, including the package key, are kept. -/
theorem record_check_verdicts_shape {inp out : parse.Input}
    (h : parse.Input.record_check_verdicts inp = ok out) :
    out = { inp with t := out.t, checks := { inp.checks with native := out.checks.native } } := by
  unfold parse.Input.record_check_verdicts at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨xs⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨seed, hs, h⟩ := bind_eq_ok h
    have hseed := (seed_loop (fun _ => True) xs inp seed hs (fun _ _ => trivial) (fun _ _ => trivial)).1
    simp only [nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [hseed]

/-- Only the native map and terms change. The base supplies missing entries on the
matching branch, and recording runs at the entry environment under LIVE. -/
theorem record_check_verdicts_frame (vf : VerifierFrame) {inp out : parse.Input} {rows kn}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (he : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hk : nbe.Known.new inp.env synthetic.Context.LIVE = ok kn)
    (hr : KnownResolutions inp.env synthetic.Context.LIVE kn) (hc : DeclsClosed inp.t inp.env)
    (hchecks : VerdictsOK inp.t inp.env synthetic.Context.LIVE inp.checks.native)
    (hbase : PackageBaseVerdicts inp)
    (h : parse.Input.record_check_verdicts inp = ok out) :
    out = { inp with t := out.t, checks := { inp.checks with native := out.checks.native } } ∧
    StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
    EnvOK out.t inp.env synthetic.Context.LIVE rows ∧ arenaCell out.t.scope.nodes = arenaCell inp.t.scope.nodes ∧
    arenaCell out.t.u.levels = arenaCell inp.t.u.levels ∧ VerdictsOK out.t inp.env synthetic.Context.LIVE out.checks.native := by
  unfold parse.Input.record_check_verdicts at h
  obtain ⟨heads, hheads, h⟩ := bind_eq_ok h
  obtain ⟨matched, hmatch, h⟩ := bind_eq_ok h
  cases matched with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨_, _⟩, hrec, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, record_frame_verdicts vf hs hl hi he hk hr hc hchecks hrec⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨seed, hseed, htail⟩ := bind_eq_ok h
    unfold SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
      std.collections.hash.map.HashMap.iter at hit
    have hitEq := Result.ok_injective hit
    subst it
    obtain ⟨hshape, hv⟩ := seed_loop _ _ _ _ hseed hchecks
      (fun n hm => hbase _ hheads hmatch n ((KernelModel.mapOrder_perm _).mem_iff.mp hm))
    simp only [nbe.Store.verdicts, bind_ok] at htail
    obtain ⟨⟨_, _⟩, hrec, hout⟩ := bind_eq_ok htail
    have ht := congrArg parse.Input.t hshape
    have hev := congrArg parse.Input.env hshape
    rw [show seed.t = inp.t from ht, show seed.env = inp.env from hev] at hrec
    have hh := Result.ok_injective hout
    subst out
    refine ⟨?_, record_frame_verdicts vf hs hl hi he hk hr hc hv hrec⟩
    rw [hshape]

/-- Every live engine over the terms `t`, the environment `ev` and the known names `kn` has a ghost under
which the store `s` satisfies the store invariant in the engine's world. -/
def StoreInvAt (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (s : nbe.Store) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = synthetic.Context.LIVE → en.known = kn →
    ∃ G, StoreInv (engineWorld en) G s ev

/-- The recorded package keeps the value store and installs a map justified in the live checker world. -/
theorem StoreInvAt.recorded {inp recorded : parse.Input} {kn : nbe.Known}
    (h : StoreInvAt inp.t inp.env kn inp.checks)
    (shape : recorded = { inp with t := recorded.t, checks := { inp.checks with native := recorded.checks.native } })
    (hn : arenaCell recorded.t.scope.nodes = arenaCell inp.t.scope.nodes)
    (hl : arenaCell recorded.t.u.levels = arenaCell inp.t.u.levels)
    (hv : VerdictsOK recorded.t inp.env synthetic.Context.LIVE recorded.checks.native) :
    StoreInvAt recorded.t inp.env kn recorded.checks := by
  intro en ht he hc hk
  let src := { en with t := inp.t }
  obtain ⟨G, hs⟩ := h src rfl he hc hk
  have hn' : arenaCell en.t.scope.nodes = arenaCell inp.t.scope.nodes := ht ▸ hn
  have hl' : arenaCell en.t.u.levels = arenaCell inp.t.u.levels := ht ▸ hl
  have hw : engineWorld en = engineWorld src := by
    have hm : ∀ n, NativeMatch en.t en.env en.context n ↔ NativeMatch inp.t en.env en.context n :=
      fun _ => ⟨NativeMatch.of_equal_cells hn'.symm hl'.symm, NativeMatch.of_equal_cells hn' hl'⟩
    classical
    let levelAt (cells : Nat → Option level_ast.Univ) (l : U32) :=
      if h : ∃ u, Layered.Nbe.LvlEval cells l u then some h.choose else none
    have sameLevels := congrArg levelAt hl'
    unfold engineWorld
    congr 1
    · funext e; exact congrFun hn' e.val
    · funext l; exact congrFun hl' l.val
    · funext n; simp only [src, hm, engineView, nbe.View.name]
  rw [← hw] at hs
  have guard : NativeOK (engineWorld en) ⟨recorded.checks, inp.env⟩ :=
    VerdictsOK.nativeOK_for (by rw [ht, he, hc]; exact hv)
  have heq := congrArg parse.Input.checks shape
  change recorded.checks = { inp.checks with native := recorded.checks.native } at heq
  rw [heq] at guard ⊢
  exact ⟨G, hs.transport (hnat := guard) (by cases hs.clearable; constructor <;> assumption)
    (fun _ _ p => p) rfl rfl (fun _ _ p => p) hs.cache.scopes hs.scopesValid hs.scopesBound hs.lastScopeValid⟩

/-- Finishing a package clears value storage while preserving the map, its key,
and the receipts for that key. -/
theorem finish_package_ok {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) :
    r = .Ok () ∧
    inp'.t = inp.t ∧
    inp'.env = inp.env ∧
    inp'.jobs = inp.jobs ∧
    inp'.pending = inp.pending ∧
    inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks.native = inp.checks.native ∧ inp'.checks.verdict_known = inp.checks.verdict_known ∧
    (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
    (HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native →
      HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native) := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold nbe.Store.reset_keeping_verdicts at hs
    obtain ⟨⟨old, replacement⟩, htake, hs⟩ := bind_eq_ok hs
    unfold core.mem.take at htake
    obtain ⟨_, _, htake⟩ := bind_eq_ok htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
    obtain ⟨fresh, hf, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, id⟩
    intro W ev hn
    have hs0 := (store_default_inv (W := W) (env := ev) hf).1
    exact hs0.transport (hnat := hn) (by cases hs0.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs0.cache.scopes hs0.scopesValid hs0.scopesBound hs0.lastScopeValid

#print axioms record_check_verdicts_frame
#print axioms finish_package_ok

end Layered.Check
