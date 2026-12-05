import Layered.Session.Transactions

/-!
# The physical core across a rollback after its join

After the join, an owned rollback clears the queue and stores, freezes and rewinds the terms to the checkpoint's cells, forgets the fingerprint caches, restores the environment journal's snapshot and rolls back the module views. The restored input has the core of the saved checkpoint input, with one frame fewer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Flat tables through removal and rewind -/

theorem map_remove_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {m m' : storage.Map K V} {k : K} {b : Bool}
    (h : storage.Map.remove H E S C m k = Result.ok (b, m')) : m'.flat = m.flat := by
  unfold storage.Map.remove at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    split at hs
    · split at hs
      · obtain ⟨⟨o, hm⟩, -, hs1⟩ := bind_eq_ok hs
        cases Result.ok_injective hs1
        cases Result.ok_injective h
        rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    simp only at h
    obtain ⟨b1, -, h1⟩ := bind_eq_ok h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      cases Result.ok_injective h1
      rfl
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      obtain ⟨_, -, h4⟩ := bind_eq_ok h3
      obtain ⟨⟨_, _⟩, -, h5⟩ := bind_eq_ok h4
      obtain ⟨_, -, h6⟩ := bind_eq_ok h5
      cases hu : m.undo with
      | none =>
        rw [hu] at h6
        cases Result.ok_injective h6
        rfl
      | some u =>
        rw [hu] at h6
        obtain ⟨_, -, h7⟩ := bind_eq_ok h6
        obtain ⟨_, -, h8⟩ := bind_eq_ok h7
        cases Result.ok_injective h8
        rfl

theorem interner_remove_flat (hArc : ArcGetMutLaw) {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {m m' : verified_interner.Interner K V} {key : K} {b : Bool}
    (h : verified_interner.Interner.remove H E S C m key = Result.ok (b, m')) : m'.base.flat = m.base.flat := by
  unfold verified_interner.Interner.remove at h
  obtain ⟨⟨o, hm⟩, _, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  · split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    · split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
      · obtain ⟨⟨m0, back⟩, hx, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, m1⟩, hm1, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
        change (back m1).flat = _
        rw [hback]
        exact map_remove_flat hm1

theorem level_rewind_loop_flat (hArc : ArcGetMutLaw) :
    ∀ (hints : verified_interner.Interner level_ast.Univ U32) (removed : alloc.vec.Vec level_ast.Univ)
      (out : verified_interner.Interner level_ast.Univ U32),
      verified_level_store.rewind_loop hints removed = Result.ok out → out.base.flat = hints.base.flat := by
  partial_induct verified_level_store.rewind_loop
  intro loop ih hints removed out h
  dsimp only at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨⟨o, removed1⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, hints1⟩, hr, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, interner_remove_flat hArc hr]

theorem terms_rewind_map_flat (hArc : ArcGetMutLaw) {t t' : term.Terms} {mark : Usize × Usize}
    (h : term.Terms.rewind t mark = Result.ok t') : t'.u.map.base.flat = t.u.map.base.flat := by
  obtain ⟨n1, n2⟩ := mark
  unfold term.Terms.rewind at h
  obtain ⟨self1, hrewN, h⟩ := bind_eq_ok h
  obtain ⟨u', hur, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hu1 : self1.u = t.u := by
    unfold term.Terms.rewind_nodes at hrewN
    obtain ⟨_, _, hrewN⟩ := bind_eq_ok hrewN
    obtain ⟨_, _, hrewN⟩ := bind_eq_ok hrewN
    obtain ⟨_, _, hrewN⟩ := bind_eq_ok hrewN
    obtain ⟨_, _, hrewN⟩ := bind_eq_ok hrewN
    obtain ⟨_, _, hrewN⟩ := bind_eq_ok hrewN
    cases Result.ok_injective hrewN
    rfl
  unfold term.Universes.rewind at hur
  obtain ⟨⟨b, a, i⟩, hr, hur⟩ := bind_eq_ok hur
  obtain ⟨_, _, hur⟩ := bind_eq_ok hur
  cases Result.ok_injective hur
  rw [← hu1]
  unfold verified_level_store.rewind at hr
  obtain ⟨⟨o, source1⟩, _, hr⟩ := bind_eq_ok hr
  cases o with
  | none => cases Result.ok_injective hr; rfl
  | some removed =>
    obtain ⟨hints1, hl, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    exact level_rewind_loop_flat hArc _ _ _ hl

/-! ### Rolling back idle views -/

/-- A finite map whose lookups all fail has no entries. -/
theorem fm_entries_nil {K V : Type} [DecidableEq K] {c : KernelModel.FiniteMap K V} (h : ∀ k, fmLook c k = none) :
    c.entries = [] := by
  cases hc : c.entries with
  | nil => rfl
  | cons p ps =>
    have := h p.1
    simp [fmLook, hc] at this

theorem MapIdle.rollback {V : Type} {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 m = Result.ok m') : MapIdle m' k := by
  have hj0 : Journaled m (List.replicate k (mapSnap m) ++ [mapSnap m]) := by
    rw [← List.replicate_succ']; exact h.2.2
  obtain ⟨hj, hs, hfl⟩ := journaled_rollback _ _ _ lawfulKey_u32 hj0 hb
  have ho : overlay m' = overlay m := congrArg Prod.fst hs
  have hl : m'.len = m.len := congrArg Prod.snd hs
  have hget : ∀ n, lookupU32Key m' n = lookupU32Key m n := fun n =>
    map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32 ho hfl n
  refine ⟨?_, fun n => by rw [hget]; exact h.2.1 n, by rw [hs]; exact hj⟩
  have h0 := h.1
  unfold mapLen storage.Map.impl.len at h0 ⊢
  rw [hfl]
  cases hf : m.flat with
  | some _ =>
    simp only [hf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [hl]; exact h0
  | none =>
    simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len] at h0 ⊢
    have hlen0 : m.«local».contents.entries = [] := by
      have := congrArg UScalar.val (Result.ok_injective h0)
      simp at this
      exact List.length_eq_zero_iff.mp this
    have hlk : fmLook m'.«local».contents = fmLook m.«local».contents := congrArg Prod.fst ho
    have hnil : m'.«local».contents.entries = [] := by
      apply fm_entries_nil
      intro q
      rw [hlk]
      simp [fmLook, hlen0]
    simp only [hnil, List.length_nil]
    rfl

theorem owner_rollback_idle {o o' : storage.packed.OwnerMap} {u : storage.packed.OwnerUndo} {k : Nat}
    (hu : o.undo = some u) (he : u.entries.val = []) (hc : u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize))
    (h : storage.packed.OwnerMap.rollback o = Result.ok o') :
    o'.base = o.base ∧ o'.«local» = o.«local» ∧ o'.len = 0#usize ∧
      match o'.undo with
      | none => k = 0
      | some u' => 0 < k ∧ u'.entries.val = [] ∧ u'.checkpoints.val = List.replicate k (0#usize, 0#usize) := by
  unfold storage.packed.OwnerMap.rollback at h
  rw [hu] at h
  simp only at h
  obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho1⟩ := vec_pop_last hp
  rw [hc, List.replicate_succ', List.getLast?_concat] at ho1
  rw [hc, List.replicate_succ', List.dropLast_concat] at hv
  subst ho1
  simp only [core.option.Option.expect, bind_ok] at h
  obtain ⟨⟨hm, ou⟩, hl, h⟩ := bind_eq_ok h
  rw [storage.packed.OwnerMap.rollback_loop.eq_def] at hl
  simp only [alloc.vec.Vec.len, he] at hl
  have hlt : ¬ (Usize.ofNatCore ([] : List (U32 × Option (U32 × U32))).length (by simp) > 0#usize) := by
    simp
  simp only [List.length_nil] at hl
  split at hl
  · rename_i hgt; exact absurd hgt (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      exact hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_, he, hv⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      omega

/-- Rolling back idle views to a mark outside any module drops one empty checkpoint. -/
theorem ViewsIdle.rollback {inp : parse.Input} {k : Nat} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.rollback inp.views t ev mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.rollback at hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨v1, v2⟩, _, hb⟩ := bind_eq_ok hb
  obtain ⟨self1, hcv, hb⟩ := bind_eq_ok hb
  have hlocal : mapLen inp.views.«local» = Result.ok 0#usize := h.localMap.1
  have hminted : mapLen inp.views.minted = Result.ok 0#usize := h.minted.1
  unfold parse.views.ModuleViews.clear_view at hcv
  simp only [hlocal, hminted, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcv
  obtain ⟨md, hmd, hcv⟩ := bind_eq_ok hcv
  cases Result.ok_injective hcv
  simp only [hm, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
  cases Result.ok_injective hb
  obtain ⟨hmdE, -⟩ := mapEmpty_default hmd
  have hou := h.ownerUndo
  cases hu : inp.views.owners.undo with
  | none =>
    rw [hu] at hou
    omega
  | some u =>
    rw [hu] at hou
    obtain ⟨-, he, hc⟩ := hou
    obtain ⟨hob, hol, holen, hundo⟩ := owner_rollback_idle hu he hc hom
    exact ⟨h.root, hm, ⟨hmdE.len, hmdE.get⟩, ⟨hmdE.len, hmdE.get⟩, h.copies.rollback hm3, h.copyOf.rollback hm4,
      by rw [hob]; exact h.ownerBase, by rw [hol]; exact h.ownerEntries, holen,
      owner_idle_len (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries),
      owner_idle_get (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries), hundo⟩

end Layered.Session
