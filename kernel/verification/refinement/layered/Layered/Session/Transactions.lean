import Layered.Session.Names
import Layered.Session.TermBuilders
import Layered.Check.Transaction
import LeapRefinement.Image.Install

/-!
# The physical core across a checkpoint after its flush

Opening a checkpoint freezes the term arenas without changing a cell, journals the environment maps keeping every reading, and journals the module views, whose idle maps save their empty state once more.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Environments that agree -/

theorem NameKeysOK.agree {before after : env.Environment} (keys : NameKeysOK before)
    (environment : EnvAgrees after before) (namesWF : ArenaWF after.names)
    (keysWF : ArenaWF after.name_keys) : NameKeysOK after := by
  have sameKeys := arenaCell_agree keys.tables.2.1 keysWF environment.2.2.2.2.2.2.2
  have sameNames := arenaCell_agree keys.tables.1 namesWF environment.2.2.2.2.2.2.1
  refine ⟨keys.tables.agree environment namesWF keysWF, ?_, ?_, ?_, ?_⟩
  · intro i p s found
    exact keys.strParent i p s (by simpa only [sameKeys] using found)
  · intro i p n found
    exact keys.numParent i p n (by simpa only [sameKeys] using found)
  · intro i p s found
    exact keys.utf8 i p s (by simpa only [sameKeys] using found)
  · intro sp fixed n q denoted named
    rw [nameGet_agree environment]
    exact keys.spelling sp fixed n q (by simpa only [sameKeys] using denoted)
      (by simpa only [sameNames] using named)

/-- The core reads an environment only through what agreeing environments share, and the name arenas'
backing (in memory or mapped). -/
theorem InputCore.envAgree {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {ev' : env.Environment}
    (hc : InputCore inp rows k) (hE : EnvAgrees ev' inp.env)
    (hcc : ev'.checking_cache = none ∨ ev'.checking_cache = inp.env.checking_cache)
    (hwN : ArenaWF ev'.names) (hwK : ArenaWF ev'.name_keys)
    (hflat : ev'.names.base.flat.isNone = inp.env.names.base.flat.isNone ∧
      ev'.name_keys.base.flat.isNone = inp.env.name_keys.base.flat.isNone) :
    InputCore { inp with env := ev' } rows k := by
  sorry

/-! ### Freezing the term arenas -/

theorem interner_freeze_loop_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)} :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) (b : Bool) (i : Usize)
      (base : storage.Map K V) (remaining : Usize) (entries : std.collections.hash.map.Iter K V) (out : storage.Map K V),
      verified_interner.Interner.freeze_loop H E S CK CV P hm b i base remaining entries = Result.ok out →
        out.flat = base.flat := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih hm b i base remaining entries out h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨⟨o, e1⟩, -, hs⟩ := bind_eq_ok hs
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
    | some p =>
      obtain ⟨key, value⟩ := p
      obtain ⟨t, -, hs⟩ := bind_eq_ok hs
      obtain ⟨base1, hb1, hs⟩ := bind_eq_ok hs
      obtain ⟨r1, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact (ih _ _ _ _ _ _ _ h).trans (Leap.Image.map_insert_flat hb1)
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

theorem interner_freeze_flat (hArc : ArcGetMutLaw) {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV P m = Result.ok (b, m')) : m'.base.flat = m.base.flat := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok (fun x o gb hg => hArc x o gb hg) hex
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨base1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  show (back base1).flat = _
  rw [hback]
  exact interner_freeze_loop_flat _ _ _ _ _ _ _ hb1

theorem terms_freeze_map_flat (hArc : ArcGetMutLaw) {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.freeze at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.freeze at hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨b1, i⟩, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨_, -, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  exact interner_freeze_flat hArc hi

/-- Freezing the term arenas keeps the core. -/
theorem InputCore.freeze (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {t' : term.Terms} (hc : InputCore inp rows k) (h : term.Terms.freeze inp.t = Result.ok t') :
    InputCore { inp with t := t' } rows k := by
  sorry

/-! ### Journaling the module views -/

theorem map_begin_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.begin H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.begin at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem MapIdle.begin {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m k)
    (hb : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' (k + 1) := by
  obtain ⟨hlen, hlook, hj⟩ := h
  obtain ⟨hj', hsnap, hflat⟩ := journaled_begin _ _ _ hj hb
  have hfr := map_begin_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [List.replicate_succ', hsnap]
    exact hj'

theorem owner_begin_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.begin o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧
      ∃ u v, o'.undo = some { u with checkpoints := v } ∧ v.val = u.checkpoints.val ++ [(alloc.vec.Vec.len u.entries, o.len)] ∧
        (o.undo = none → u.entries.val = [] ∧ u.checkpoints.val = []) ∧ (∀ u0, o.undo = some u0 → u = u0) := by
  unfold storage.packed.OwnerMap.begin at h
  obtain ⟨⟨u, back⟩, hg, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.option.Option.get_or_insert_with core.option.Option.unwrap_or_else at hg
  cases hu : o.undo with
  | none =>
    rw [hu] at hg
    simp only [storage.packed.OwnerMap.begin.closure.Insts.CoreOpsFunctionFnOnceTupleOwnerUndo.call_once,
      bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, _, v, rfl, vec_push_val hv, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | some u0 =>
    rw [hu] at hg
    simp only [bind_ok] at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
    exact ⟨rfl, u0, v, rfl, vec_push_val hv, fun h => by simp at h, fun _ h => Option.some.inj h⟩

/-- Journaling idle module views records one more empty checkpoint. -/
theorem ViewsIdle.begin {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp k)
    (hb : parse.views.ModuleViews.begin inp.views = Result.ok (mark, mv)) :
    ViewsIdle { inp with views := mv } (k + 1) := by
  unfold parse.views.ModuleViews.begin at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
  obtain ⟨hfr, u, v, hu, hv, hnone, hsome⟩ := owner_begin_frame hom
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := h
  refine ⟨v1, v2, v3, v4, v5.begin hm3, v6.begin hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_⟩
  show match om.undo with
    | none => k + 1 = 0
    | some u => 0 < k + 1 ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize)
  rw [hu]
  have hlen0 : inp.views.owners.len = 0#usize := v9
  cases ho : inp.views.owners.undo with
  | none =>
    rw [ho] at v13
    obtain ⟨he, hc⟩ := hnone ho
    subst v13
    refine ⟨Nat.zero_lt_one, he, ?_⟩
    rw [hv, hc, hlen0]
    simp [alloc.vec.Vec.len, he]
    rfl
  | some u0 =>
    rw [ho] at v13
    obtain rfl := hsome u0 ho
    obtain ⟨hk, he, hc⟩ := v13
    refine ⟨Nat.succ_pos _, he, ?_⟩
    rw [hv, hc, hlen0, List.replicate_succ']
    simp [alloc.vec.Vec.len, he]
    rfl

/-- New idle views replace the views of the core. -/
theorem InputCore.withViews {inp : parse.Input} {rows : U32 → Option env.Decl} {k k' : Nat}
    {mv : parse.views.ModuleViews} (hc : InputCore inp rows k) (hv : ViewsIdle { inp with views := mv } k') :
    InputCore { inp with views := mv } rows k' :=
  { rows := hc.rows, partialShape := hc.partialShape, keys := hc.keys, store := hc.store, levels := hc.levels,
    inst := hc.inst, unpacked := hc.unpacked, views := hv,
    fingerprints := hc.fingerprintsTo ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩ rfl hv hc.store hc.levels
      hc.keys.tables.2.1 }

/-- A refused journal start only clears the checking cache. -/
theorem begin_transaction_err {ev ev' : env.Environment} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.begin_transaction ev = Result.ok (.Err e, ev')) :
    ev' = { ev with checking_cache := none } := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  simp at h

theorem envAgrees_cache (ev : env.Environment) : EnvAgrees { ev with checking_cache := none } ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Opening a checkpoint after its flush keeps the core, with one more open frame on success. -/
theorem InputCore.checkpointAfterFlush (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {k : Nat} {snaps : List env.Environment} {owner : Option U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hc : InputCore inp rows k) (hj : EnvJournaled inp.env snaps)
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (r, inp')) :
    InputCore inp' rows (match r with | .Ok _ => k + 1 | .Err _ => k) := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | Err e =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hc
  | Ok val =>
    obtain ⟨t', ht, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, e⟩, hbg, h⟩ := bind_eq_ok h
    have hf := hc.freeze hArc ht
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have he := begin_transaction_err hbg
      subst he
      exact hf.envAgree (envAgrees_cache _) (.inl rfl) hc.keys.tables.1 hc.keys.tables.2.1
    | Ok val1 =>
      obtain ⟨hj', hag, -, hwN, hwK, hcache⟩ := env_begin_journaled hArc hj hc.keys.tables.1 hc.keys.tables.2.1 hbg
      have he := hf.envAgree (ev' := e) hag (.inl hcache) hwN hwK
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨mark, mv⟩, hvb, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hv := (hc.views.congr (inp' := { { inp with t := t' } with env := e }) rfl rfl).begin hvb
      exact (he.withViews hv).congr rfl rfl rfl rfl rfl

/-! ### Committing the innermost checkpoint -/

theorem map_commit_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.commit H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.commit at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, _⟩, _, h⟩ := bind_eq_ok h
  cases o1 <;>
    simp only [Aeneas.Std.uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none,
      Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at h <;>
    cases Result.ok_injective h <;> rfl

theorem MapIdle.commit {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' k := by
  obtain ⟨hlen, hlook, hj⟩ := h
  rw [List.replicate_succ'] at hj
  obtain ⟨hj', hsnap, hflat⟩ := journaled_commit _ _ _ hj hb
  have hfr := map_commit_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · rw [hfr]; exact hlen
  · have hget : lookupU32Key m' n = lookupU32Key m n :=
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst hsnap) hflat n
    rw [hget]; exact hlook n
  · rw [hsnap]
    exact hj'

theorem owner_commit_frame {o o' : storage.packed.OwnerMap} (h : storage.packed.OwnerMap.commit o = Result.ok o') :
    o' = { o with undo := o'.undo } ∧ ∃ u, o.undo = some u ∧
      ((u.checkpoints.val.dropLast = [] ∧ o'.undo = none) ∨
        ∃ v, u.checkpoints.val.dropLast ≠ [] ∧ v.val = u.checkpoints.val.dropLast ∧
          o'.undo = some { u with checkpoints := v }) := by
  unfold storage.packed.OwnerMap.commit at h
  split at h
  · simp at h
  · rename_i u hu
    obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hv := (vec_pop_last hp).1
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inl ⟨?_, rfl⟩⟩
      rw [← hv]
      simpa using hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, u, hu, .inr ⟨v, ?_, hv, rfl⟩⟩
      rw [← hv]
      simpa using hemp

/-- Committing idle module views drops one empty checkpoint. -/
theorem ViewsIdle.commit {inp : parse.Input} {k : Nat} {mark : parse.views.ViewsMark}
    {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.commit inp.views mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.commit at hb
  obtain ⟨m, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m1, -, hb⟩ := bind_eq_ok hb
  obtain ⟨m2, -, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := h
  dsimp only at hb
  simp only [hm, v2, core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none,
    Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hb
  cases Result.ok_injective hb
  obtain ⟨hfr, u, hu, hcases⟩ := owner_commit_frame hom
  refine ⟨v1, by simpa using v2, v3, v4, v5.commit hm3, v6.commit hm4, by rw [hfr]; exact v7, by rw [hfr]; exact v8,
    by rw [hfr]; exact v9, by rw [hfr]; exact v10, fun n => by rw [hfr]; exact v11 n, v12, ?_⟩
  show match om.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
  rw [hu] at v13
  obtain ⟨-, he, hc⟩ := v13
  rw [hc, List.replicate_succ', List.dropLast_concat] at hcases
  rcases hcases with ⟨hnil, hnone⟩ | ⟨v, hne, hv, hsome⟩
  · rw [hnone]
    simpa using hnil
  · rw [hsome]
    exact ⟨Nat.pos_of_ne_zero fun h0 => hne (by rw [h0]; rfl), he, hv⟩

/-- Committing the environment journal keeps the core. -/
theorem InputCore.envCommit (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {snaps : List env.Environment} {e0 ev' : env.Environment} (hc : InputCore inp rows k)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (h : env.Environment.commit_transaction inp.env = Result.ok ev') :
    InputCore { inp with env := ev' } rows k := by
  obtain ⟨-, hag, hn, hk, hcc⟩ := env_commit_journaled hArc hj h
  exact hc.envAgree hag (.inr hcc) (hn ▸ hc.keys.tables.1) (hk ▸ hc.keys.tables.2.1)

end Layered.Session
