import Layered.Session.Names
import Layered.Session.TermBuilders
import Layered.Check.Transaction

/-!
# The physical core across a checkpoint after its flush

Opening a checkpoint freezes the term arenas without changing a cell, journals the environment maps keeping every reading, and journals the module views, whose idle maps save their empty state once more.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Environments that agree -/

/-- The core reads an environment only through what agreeing environments share. -/
theorem InputCore.envAgree {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {ev' : env.Environment}
    (hc : InputCore inp rows k) (hE : EnvAgrees ev' inp.env)
    (hcc : ev'.checking_cache = none ∨ ev'.checking_cache = inp.env.checking_cache)
    (hwN : InMemoryArenaWF ev'.names) (hwK : InMemoryArenaWF ev'.name_keys) :
    InputCore { inp with env := ev' } rows k := by
  have hnt := hc.keys.tables
  have hcK : arenaCell ev'.name_keys = arenaCell inp.env.name_keys := arenaCell_agree hnt.2.1 hwK hE.2.2.2.2.2.2.2
  have hcN : arenaCell ev'.names = arenaCell inp.env.names := arenaCell_agree hnt.1 hwN hE.2.2.2.2.2.2.1
  have hlK : arenaLen ev'.name_keys = arenaLen inp.env.name_keys := arenaLen_agree hnt.2.1 hwK hE.2.2.2.2.2.2.2
  have hcl : InputCellsLe inp { inp with env := ev' } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun i y hy => by change arenaCell ev'.name_keys i = _; rw [hcK]; exact hy,
      fun n d hd => ⟨d, by change lookupDeclInMap ev'.decls n = _; rw [lookupDeclInMap_agree hE]; exact hd⟩⟩
  obtain ⟨u1, u2, u3, u4, -, -, u7, u8, u9⟩ := hc.unpacked
  refine
    { rows := hc.rows.agree hE hcc
      partialShape := fun n d hd hp => hc.partialShape n d (by rw [← lookupDeclInMap_agree hE]; exact hd) hp
      keys :=
        { tables := hnt.agree hE hwN hwK
          strParent := fun i p s h => hc.keys.strParent i p s (by change arenaCell ev'.name_keys i = _ at h; rwa [hcK] at h)
          numParent := fun i p n h => hc.keys.numParent i p n (by change arenaCell ev'.name_keys i = _ at h; rwa [hcK] at h)
          utf8 := fun i p s h => hc.keys.utf8 i p s (by change arenaCell ev'.name_keys i = _ at h; rwa [hcK] at h)
          spelling := fun sp hsp n q hd hq => by
            change nameGet ev' q = _
            rw [nameGet_agree hE]
            change NameKeyDenotes (arenaCell ev'.name_keys) n sp at hd
            change arenaCell ev'.names n.val = some q at hq
            rw [hcK] at hd
            rw [hcN] at hq
            exact hc.keys.spelling sp hsp n q hd hq }
      store := hc.store
      levels := hc.levels
      inst := hc.inst
      unpacked := ⟨u1, u2, u3, u4, hwN.unpacked, hwK.unpacked, by change ev'.name_map.flat = none; rw [hE.2.2.2.1]; exact u7,
        by change ev'.name_intern.flat = none; rw [hE.2.2.2.2.2.1]; exact u8,
        by change ev'.decls.flat = none; rw [hE.2.1]; exact u9⟩
      refs :=
        { nodeNames := fun e nd hn m hm => by change _ < arenaLen ev'.name_keys; rw [hlK]; exact hc.refs.nodeNames e nd hn m hm
          nodeLevels := hc.refs.nodeLevels
          nodeOrder := hc.refs.nodeOrder
          univNames := fun l p hl => by change _ < arenaLen ev'.name_keys; rw [hlK]; exact hc.refs.univNames l p hl
          univOrder := hc.refs.univOrder }
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprints.mono hcl rfl }

/-! ### Freezing the term arenas -/

theorem interner_freeze_loop_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {CK : core.marker.Copy K} {CV : core.clone.Clone V} :
    ∀ (hm : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) (b : Bool) (i : Usize)
      (base : storage.Map K V) (remaining : Usize) (entries : std.collections.hash.map.Iter K V) (out : storage.Map K V),
      verified_interner.Interner.freeze_loop H E S CK CV hm b i base remaining entries = Result.ok out →
        out.flat = base.flat := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih hm b i base remaining entries out h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨⟨o, entries1⟩, _, hs⟩ := bind_eq_ok hs
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
    | some p =>
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨base1, hb1, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      rw [ih _ _ _ _ _ _ _ h, map_insert_flat hb1]
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

theorem interner_freeze_flat (hArc : ArcGetMutLaw) {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {CK : core.marker.Copy K} {CV : core.clone.Clone V}
    {m m' : verified_interner.Interner K V} {b : Bool}
    (h : verified_interner.Interner.freeze H E S CK CV m = Result.ok (b, m')) : m'.base.flat = m.base.flat := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  · split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    · split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
      · obtain ⟨⟨base, back⟩, hx, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨base1, hb1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
        change (back base1).flat = _
        rw [hback, interner_freeze_loop_flat _ _ _ _ _ _ _ hb1]

theorem terms_freeze_map_flat (hArc : ArcGetMutLaw) {t t' : term.Terms} (h : term.Terms.freeze t = Result.ok t') :
    t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.freeze at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.freeze at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨b1, i⟩, hi, hu⟩ := bind_eq_ok hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  exact interner_freeze_flat hArc hi

/-- Freezing the term arenas keeps the core. -/
theorem InputCore.freeze (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {t' : term.Terms} (hc : InputCore inp rows k) (h : term.Terms.freeze inp.t = Result.ok t') :
    InputCore { inp with t := t' } rows k := by
  obtain ⟨hok', hlw', hinst', hcN, hcM, hcL, hlN, hlL, -, -, -⟩ :=
    terms_freeze_ok hc.store hc.levels hc.inst (fun x o back hx => hArc x o back hx) h
  have hcl : InputCellsLe inp { inp with t := t' } :=
    ⟨fun i y hy => by change arenaCell t'.scope.nodes i = _; rw [hcN]; exact hy,
      fun i y hy => by change arenaCell t'.u.levels i = _; rw [hcL]; exact hy, fun _ _ h => h,
      fun _ d hd => ⟨d, hd⟩⟩
  obtain ⟨-, -, -, -, u5, u6, u7, u8, u9⟩ := hc.unpacked
  refine
    { rows := hc.rows
      partialShape := hc.partialShape
      keys := hc.keys
      store := hok'
      levels := hlw'
      inst := hinst'
      unpacked := ⟨hok'.terms.nodesWF.unpacked, hok'.terms.metasWF.unpacked, hlw'.mem.unpacked,
        by change t'.u.map.base.flat = none; rw [terms_freeze_map_flat hArc h]; exact hc.unpacked.2.2.2.1,
        u5, u6, u7, u8, u9⟩
      refs :=
        { nodeNames := fun e nd hn => hc.refs.nodeNames e nd (by rw [← hcN e]; exact hn)
          nodeLevels := fun e nd hn => by
            change NodeLevelsOK (fun l => l.val < arenaLen t'.u.levels) nd
            rw [hlL]
            exact hc.refs.nodeLevels e nd (by rw [← hcN e]; exact hn)
          nodeOrder := fun e nd hn => hc.refs.nodeOrder e nd (by rw [← hcN e]; exact hn)
          univNames := fun l p hl => hc.refs.univNames l p (by rw [← hcL l]; exact hl)
          univOrder := fun l u hl => hc.refs.univOrder l u (by rw [← hcL l]; exact hl) }
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprints.mono hcl rfl }

/-! ### Journaling the module views -/

theorem map_begin_frame {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : storage.Map.begin H E S m = Result.ok m') : m' = { m with undo := m'.undo } := by
  unfold storage.Map.begin at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem MapIdle.begin {V : Type} {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m k)
    (hb : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' (k + 1) := by
  obtain ⟨hj, hs, hfl⟩ := journaled_begin _ _ _ h.2.2 hb
  have ho : overlay m' = overlay m := congrArg Prod.fst hs
  have hf := map_begin_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · have : mapLen m' = mapLen m := by rw [hf]; rfl
    rw [this]; exact h.1
  · rw [← h.2.1 n]
    exact map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32 ho hfl n
  · rw [List.replicate_succ', hs]
    exact hj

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
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
  obtain ⟨hof, u, v, hu, hvv, hnone, hsome⟩ := owner_begin_frame hom
  refine ⟨h.root, h.current, h.localMap, h.minted, h.copies.begin hm3, h.copyOf.begin hm4,
    by rw [hof]; exact h.ownerBase, by rw [hof]; exact h.ownerEntries, by rw [hof]; exact h.ownerStoredLen,
    by rw [hof]; exact h.ownerLen, fun n => by rw [hof]; exact h.ownerGet n, ?_⟩
  change match om.undo with
    | none => k + 1 = 0
    | some u => 0 < k + 1 ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize)
  rw [hu]
  have hlen0 : inp.views.owners.len = 0#usize := h.ownerStoredLen
  have hu0 := h.ownerUndo
  cases hou : inp.views.owners.undo with
  | none =>
    rw [hou] at hu0
    subst hu0
    obtain ⟨he, hc⟩ := hnone hou
    refine ⟨Nat.succ_pos 0, he, ?_⟩
    rw [hvv, hc, hlen0]
    simp only [alloc.vec.Vec.len, he]
    rfl
  | some u0 =>
    rw [hou] at hu0
    obtain ⟨hk, he, hc⟩ := hu0
    have huu := hsome u0 hou
    subst huu
    refine ⟨Nat.succ_pos k, he, ?_⟩
    rw [hvv, hc, hlen0, List.replicate_succ']
    simp only [alloc.vec.Vec.len, he]
    rfl

/-- New idle views replace the views of the core. -/
theorem InputCore.withViews {inp : parse.Input} {rows : U32 → Option env.Decl} {k k' : Nat}
    {mv : parse.views.ModuleViews} (hc : InputCore inp rows k) (hv : ViewsIdle { inp with views := mv } k') :
    InputCore { inp with views := mv } rows k' :=
  { rows := hc.rows, partialShape := hc.partialShape, keys := hc.keys, store := hc.store, levels := hc.levels,
    inst := hc.inst, unpacked := hc.unpacked, refs := hc.refs, views := hv,
    fingerprints := hc.fingerprints.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩ rfl }

/-- A refused journal start only clears the checking cache. -/
theorem begin_transaction_err {ev ev' : env.Environment} {e : error_ast.Error error.Diagnostic}
    (h : env.Environment.begin_transaction ev = Result.ok (.Err e, ev')) :
    ev' = { ev with checking_cache := none } := by
  unfold env.Environment.begin_transaction at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · obtain ⟨b1, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    · obtain ⟨⟨b2, a⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨b3, a1⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      dsimp only at h
      cases (Prod.mk.inj (Result.ok_injective h)).1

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

theorem MapIdle.commit {V : Type} {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m =
      Result.ok m') : MapIdle m' k := by
  have hj0 : Journaled m (List.replicate k (mapSnap m) ++ [mapSnap m]) := by
    rw [← List.replicate_succ']; exact h.2.2
  obtain ⟨hj, hs, hfl⟩ := journaled_commit _ _ _ hj0 hb
  have ho : overlay m' = overlay m := congrArg Prod.fst hs
  have hf := map_commit_frame hb
  refine ⟨?_, fun n => ?_, ?_⟩
  · have : mapLen m' = mapLen m := by rw [hf]; rfl
    rw [this]; exact h.1
  · rw [← h.2.1 n]
    exact map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32 ho hfl n
  · rw [hs]; exact hj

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
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  have hcur : inp.views.current = none := h.current
  simp only [hm, hcur, core.option.Option.is_none, core.option.Option.is_some, Option.isNone_none,
    Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hb
  cases Result.ok_injective hb
  obtain ⟨hof, u, hu, hcases⟩ := owner_commit_frame hom
  refine ⟨h.root, rfl, h.localMap, h.minted, h.copies.commit hm3, h.copyOf.commit hm4,
    by rw [hof]; exact h.ownerBase, by rw [hof]; exact h.ownerEntries, by rw [hof]; exact h.ownerStoredLen,
    by rw [hof]; exact h.ownerLen, fun n => by rw [hof]; exact h.ownerGet n, ?_⟩
  change match om.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
  have hu0 := h.ownerUndo
  rw [hu] at hu0
  obtain ⟨-, he, hc⟩ := hu0
  rw [hc, List.replicate_succ', List.dropLast_concat] at hcases
  rcases hcases with ⟨hk, hn⟩ | ⟨v, hk, hvv, hs⟩
  · rw [hn]
    simpa using hk
  · rw [hs]
    refine ⟨?_, he, hvv⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk
    · exact h0

/-- Committing the environment journal keeps the core. -/
theorem InputCore.envCommit (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {snaps : List env.Environment} {e0 ev' : env.Environment} (hc : InputCore inp rows k)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (h : env.Environment.commit_transaction inp.env = Result.ok ev') :
    InputCore { inp with env := ev' } rows k := by
  obtain ⟨-, hag, hn, hk, hcc⟩ := env_commit_journaled hArc hj h
  exact hc.envAgree hag (.inr hcc) (hn ▸ hc.keys.tables.1) (hk ▸ hc.keys.tables.2.1)

end Layered.Session
