import Layered.Check.EnvTransaction
import LeapRefinement.Image.Install

/-!
# The declaration map's shape across the environment's writers

`begin_transaction`, `commit_transaction`, `rollback_transaction` and `replace_view_declaration`
borrow the declaration map exclusively, change it by a step that keeps its flat part, and write it
back, so the environment's declaration map keeps its flat part, and with it `DeclsShape`.
`trim_pass` visits the map's page cache under the budget: a trimmed cache stays in the family
(`PagesHandle.trim`) and is written back in place of its source, so the map keeps `DeclsShape`
(`visit_decls_shape`, `trim_pass_decls_shape`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Image

namespace Layered.Check

set_option hygiene false in
/-- Walk the remaining binds of `h` and close its return by the written-back map's flat part. -/
macro "decls_leaves" hb:ident lem:ident : tactic => `(tactic| (
  repeat (
    fail_if_success (have _e := Result.ok_injective h)
    first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h; simp only [uncurry_apply_pair] at h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h))
  have e := Result.ok_injective h
  first | subst e | (simp only [Prod.mk.injEq] at e; obtain ⟨-, e⟩ := e; subst e)
  dsimp only
  rw [$hb:ident]
  exact $lem (by assumption)))

theorem rollback_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment} {n : Usize}
    (h : env.Environment.rollback_transaction e n = Result.ok e') : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.rollback_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_rollback_flat

theorem commit_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment}
    (h : env.Environment.commit_transaction e = Result.ok e') : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.commit_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_commit_flat

theorem replace_view_declaration_flat (hArc : ArcGetMutLaw) {e e' : env.Environment}
    {d : alloc.sync.Arc env.Decl} (h : env.Environment.replace_view_declaration e d = Result.ok e') :
    e'.decls.flat = e.decls.flat := by
  unfold env.Environment.replace_view_declaration at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
  decls_leaves hback map_insert_flat

theorem begin_transaction_flat (hArc : ArcGetMutLaw) {e e' : env.Environment} {r}
    (h : env.Environment.begin_transaction e = Result.ok (r, e')) : e'.decls.flat = e.decls.flat := by
  unfold env.Environment.begin_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    rw [← hh.2]
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq] at hh
      rw [← hh.2]
    · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨m, back⟩, hx, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hx
      decls_leaves hback map_begin_flat

/-- The page cache a declaration map lends `pages_mut`: a map without a flat part, or whose cache is
not exclusively held, lends none and is written back unchanged; otherwise it lends its cache, in the
family, and a cache of the family written back keeps its shape. -/
theorem decls_pages_mut (hArc : ArcGetMutLaw) {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    {m : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))} {o back}
    (hs : DeclsShape img n m)
    (h : alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut
      (storage.Map.Insts.Leap_kernelStoragePageCachePair U32 (alloc.sync.Arc env.Decl)) m = Result.ok (o, back)) :
    DeclsShape img n (back o) ∧ (∀ p, o = some p → PagesHandle DeclInst img n p) ∧
      ∀ p q, o = some p → PagesHandle DeclInst img n q → DeclsShape img n (back (some q)) := by
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o0, gb⟩, hg, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  rcases hArc m o0 gb hg with ⟨rfl, hgb⟩ | ⟨rfl, hgb⟩
  · simp only at h
    cases Result.ok_injective h
    simp only [hgb]
    exact ⟨hs, (fun p hp => by cases hp), (fun p q hp => by cases hp)⟩
  · simp only at h
    obtain ⟨⟨o1, pmb⟩, hpm, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases Result.ok_injective h
    unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
    rcases hs with hnone | ⟨fa, p, di, hfa, hlk, hpk, hph⟩
    · simp only [hnone] at hpm
      cases Result.ok_injective hpm
      simp only [hgb]
      exact ⟨Or.inl hnone, (fun p hp => by cases hp), (fun p q hp => by cases hp)⟩
    · simp only [hfa] at hpm
      obtain ⟨⟨o2, gb2⟩, hg2, hpm⟩ := bind_eq_ok hpm
      simp only [uncurry_apply_pair] at hpm
      rcases hArc fa o2 gb2 hg2 with ⟨rfl, hgb2⟩ | ⟨rfl, hgb2⟩
      · simp only at hpm
        cases Result.ok_injective hpm
        simp only [hgb, hgb2]
        exact ⟨Or.inr ⟨fa, p, di, rfl, hlk, hpk, hph⟩, (fun p hp => by cases hp), (fun p q hp => by cases hp)⟩
      · simp only at hpm
        obtain ⟨⟨o3, pmb3⟩, hpm3, hpm⟩ := bind_eq_ok hpm
        simp only [uncurry_apply_pair] at hpm
        cases Result.ok_injective hpm
        obtain ⟨hval, f, hf, hpre, hsea, htail, hpages⟩ := hpk
        unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at hpm3
        simp only [hf, hpages, core.option.Option.as_mut, Std.bind_ok, uncurry_apply_pair] at hpm3
        cases Result.ok_injective hpm3
        refine ⟨?_, fun p' hp' => ?_, fun p' q hp' hq => ?_⟩
        · simp only [hgb, hgb2]
          exact Or.inr ⟨_, p, di, rfl, hlk, ⟨hval, _, rfl, hpre, hsea, htail, by simp⟩, hph⟩
        · obtain rfl := Option.some.inj hp'
          exact hph
        · simp only [hgb, hgb2]
          exact Or.inr ⟨_, q, di, rfl, hlk, ⟨hval, _, rfl, hpre, hsea, htail, by simp⟩, hq⟩

/-- A budget visit of the declaration map, which may trim its cache, keeps its shape: the cache it
holds after a trim is the one `Pages::trim` returned, written back in place of its source. -/
theorem visit_decls_shape (hArc : ArcGetMutLaw) {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    {bud bud' : parse.pages.Budget} {m m' : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))}
    (hs : DeclsShape img n m)
    (h : parse.pages.Budget.visit (alloc.sync.Arc.Insts.Leap_kernelStoragePageCache
      (storage.Map.Insts.Leap_kernelStoragePageCachePair U32 (alloc.sync.Arc env.Decl))) bud m =
      Result.ok (bud', m')) : DeclsShape img n m' := by
  unfold parse.pages.Budget.visit at h
  obtain ⟨⟨o, back⟩, hpm, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hb0, hfam, hq⟩ := decls_pages_mut hArc hs hpm
  obtain ⟨s, hs', h⟩ := bind_eq_ok h
  have hsel : (∃ c, s = Sum.inl c ∧ DeclsShape img n c) ∨
      (∃ b c, s = Sum.inr (b, c) ∧ DeclsShape img n c) := by
    cases o with
    | none =>
      simp only at hs'
      exact Or.inl ⟨_, (Result.ok_injective hs').symm, hb0⟩
    | some p =>
      simp only at hs'
      obtain ⟨b, -, hs'⟩ := bind_eq_ok hs'
      split at hs'
      · exact Or.inl ⟨_, (Result.ok_injective hs').symm, hb0⟩
      · obtain ⟨_, -, hs'⟩ := bind_eq_ok hs'
        split at hs'
        · obtain ⟨_, -, hs'⟩ := bind_eq_ok hs'
          exact Or.inr ⟨_, _, (Result.ok_injective hs').symm, hb0⟩
        · iterate 6 obtain ⟨_, -, hs'⟩ := bind_eq_ok hs'
          obtain ⟨p1, htrim, hs'⟩ := bind_eq_ok hs'
          exact Or.inr ⟨_, _, (Result.ok_injective hs').symm,
            hq p p1 rfl (PagesHandle.trim (hfam p rfl) htrim)⟩
  rcases hsel with ⟨c, rfl, hc⟩ | ⟨b, c, rfl, hc⟩
  · simp only at h
    split at h
    · obtain ⟨o1, -, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        simp only at h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        exact hc
      | some pg =>
        simp only at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        exact hc
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact hc
  · simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact hc

theorem trim_pass_decls_shape (hArc : ArcGetMutLaw) {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    {e e' : env.Environment} {bud bud' : parse.pages.Budget} (hs : DeclsShape img n e.decls)
    (h : env.Environment.trim_pass e bud = Result.ok (e', bud')) : DeclsShape img n e'.decls := by
  unfold env.Environment.trim_pass at h
  iterate 4 (obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h; simp only [uncurry_apply_pair] at h)
  obtain ⟨⟨b5, a3⟩, hv, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases (Prod.mk.inj (Result.ok_injective h)).1
  exact visit_decls_shape hArc hs hv

end Layered.Check
