import Layered.Check.Instantiate

/-! Term and universe arena growth across private builder calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `t₁` privately extends `t₀`: preserves `StoreOK`, `LevelArenaWF`, `InstOK`, the `.base` and
`.private` fields of `nodes`/`meta`/`levels`, and monotonically extends `nodes` and `levels`. -/
def TermsPrivExt (t₀ t₁ : term.Terms) : Prop :=
  StoreOK t₁.u.levels t₁.scope ∧
  LevelArenaWF t₁.u.levels ∧
  InstOK t₁ ∧
  t₁.scope.nodes.base = t₀.scope.nodes.base ∧
  t₁.scope.«meta».base = t₀.scope.«meta».base ∧
  t₁.u.levels.base = t₀.u.levels.base ∧
  t₁.scope.nodes.private = t₀.scope.nodes.private ∧
  t₁.scope.«meta».private = t₀.scope.«meta».private ∧
  t₁.u.levels.private = t₀.u.levels.private ∧
  ArenaExtends t₀.scope.nodes t₁.scope.nodes ∧
  ArenaExtends t₀.u.levels t₁.u.levels

theorem TermsPrivExt.of_base {t : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    TermsPrivExt t t :=
  ⟨hok, hlw, hinst, rfl, rfl, rfl, rfl, rfl, rfl, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem TermsPrivExt.nodesExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.scope.nodes t₁.scope.nodes :=
  h.2.2.2.2.2.2.2.2.2.1

theorem TermsPrivExt.levelsExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.u.levels t₁.u.levels :=
  h.2.2.2.2.2.2.2.2.2.2

theorem TermsPrivExt.trans {t₀ t₁ t₂ : term.Terms}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ t₂) : TermsPrivExt t₀ t₂ :=
  ⟨h2.1, h2.2.1, h2.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
    h1.nodesExt.trans h2.nodesExt,
    h1.levelsExt.trans h2.levelsExt⟩

private theorem arena_push_base_priv {α : Type} {a a' : verified_arena.Arena α} {v : α}
    (h : verified_arena.Arena.push a v = Result.ok a') :
    a'.base = a.base ∧ a'.private = a.private := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

theorem rawTermDenotes_lt {A : verified_arena.Arena expr_ast.Node} (hw : InMemoryArenaWF A)
    {e : U32} {r : RawTerm} (h : RawTermDenotes (arenaCell A) e r) : e.val < arenaLen A := by
  cases h <;> exact arenaCell_some_lt hw ‹_›

private theorem level_intern_base_priv {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    a'.base = a.base ∧ a'.private = a.private := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_base_priv ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl⟩

theorem terms_level_priv_ext {t₀ t₁ t₂ : term.Terms} {n : level_ast.Univ} {r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.level t₁ n = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  obtain ⟨ht2, hok2, hlw2, hinst2, hxL, _⟩ := terms_level_ok hExt.1 hExt.2.1 hExt.2.2.1 h
  have hbp : t₂.u.levels.base = t₁.u.levels.base ∧ t₂.u.levels.private = t₁.u.levels.private := by
    unfold term.Terms.level at h
    obtain ⟨⟨i, u1⟩, hu, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold term.Universes.level at hu
    obtain ⟨⟨o, a, m⟩, hi, hu⟩ := bind_eq_ok hu
    obtain ⟨_, _, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    exact level_intern_base_priv hi
  have hsc : t₂.scope = t₁.scope := by rw [ht2]
  exact hExt.trans ⟨hok2, hlw2, hinst2, by rw [hsc], by rw [hsc], hbp.1,
    by rw [hsc], by rw [hsc], hbp.2, by rw [hsc]; exact ArenaExtends.refl _, hxL⟩

theorem terms_succ_priv_ext {t₀ t₁ t₂ : term.Terms} {a r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.succ t₁ a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  unfold term.Terms.succ term.Universes.succ at h
  exact terms_level_priv_ext hExt h

private theorem storage_free_variable_base_priv {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o0, _, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
    intro p hp
    cases o0 with
    | none => rw [hp] at hs0; cases Result.ok_injective hs0
    | some idx =>
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨o1, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      cases s1 with
      | inl _ => rw [hp] at hs0; cases Result.ok_injective hs0
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs0).trans hp)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some nd =>
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr p2 =>
            have hp2 : p2 = p1 := Sum.inr.inj (Result.ok_injective hs1)
            subst hp2
            cases nd with
            | Free found =>
              by_cases hfv : found = var
              · simp only [hfv, ↓reduceIte] at hs2
                cases Sum.inr.inj (Result.ok_injective hs2); rfl
              · simp only [hfv, ↓reduceIte] at hs2
                cases Result.ok_injective hs2
            | _ => cases Result.ok_injective hs2
  cases s0 with
  | inl _ =>
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some val =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have h1 := arena_push_base_priv ha
        have h2 := arena_push_base_priv ha1
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  | inr p =>
    have hp := hs0Eq p rfl
    cases Result.ok_injective h
    dsimp only at hp
    rw [hp]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem storage_node_base_priv {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.node at h
  cases nd with
  | Free var => exact storage_free_variable_base_priv h
  | _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
      have hs0Eq : ∀ p, s0 = Sum.inr p → p.2 = s := by
        intro p hp
        split at hs0
        · obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
          obtain ⟨o0, _, hs0⟩ := bind_eq_ok hs0
          cases o0 with
          | none => rw [hp] at hs0; cases Result.ok_injective hs0
          | some _ => rw [hp] at hs0; cases Sum.inr.inj (Result.ok_injective hs0); rfl
        · rw [hp] at hs0; cases Result.ok_injective hs0
      cases s0 with
      | inl _ =>
        obtain ⟨o1, _, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
        | some val =>
          obtain ⟨o2, _, h⟩ := bind_eq_ok h
          cases o2 with
          | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
          | some val1 =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            have h1 := arena_push_base_priv ha
            have h2 := arena_push_base_priv ha1
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
            · cases Result.ok_injective h
              exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      | inr p =>
        have hp := hs0Eq p rfl
        cases Result.ok_injective h
        dsimp only at hp
        rw [hp]; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem terms_node_base_priv {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = Result.ok (i, t')) :
    t'.scope.nodes.base = t.scope.nodes.base ∧ t'.scope.«meta».base = t.scope.«meta».base ∧
    t'.scope.nodes.private = t.scope.nodes.private ∧ t'.scope.«meta».private = t.scope.«meta».private := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.construct at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  obtain ⟨b, _, hc⟩ := bind_eq_ok hc
  split at hc
  · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    exact storage_node_base_priv hc
  · cases Result.ok_injective hc; exact ⟨rfl, rfl, rfl, rfl⟩

theorem terms_node_priv_ext {t₀ t₁ t₂ : term.Terms} {nd : expr_ast.Node} {r : RawTerm} {i : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.node t₁ nd = Result.ok (i, t₂))
    (hr : RawOfNode (arenaCell t₁.scope.nodes) nd r) :
    TermsPrivExt t₀ t₂ ∧ i.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := terms_node_store_ok hExt.1 hr h
  have hsc := terms_node_scope h
  have hbp := terms_node_base_priv h
  refine ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF hraw⟩

theorem terms_app_priv_ext {t₀ t₁ t₂ : term.Terms} {f a r : U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes) (ha : a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.app t₁ f a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.app at h
  obtain ⟨rf, hrf⟩ := hExt.1.terms.decodes f hf
  obtain ⟨ra, hra⟩ := hExt.1.terms.decodes a ha
  exact terms_node_priv_ext hExt h (r := .app rf ra) ⟨rf, ra, rfl, hrf, hra⟩

theorem terms_apps_loop_priv_ext (t₀ : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (t₁ : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t₁ f = Result.ok res →
      TermsPrivExt t₀ t₁ → f.val < arenaLen t₁.scope.nodes →
      (∀ a ∈ iter.slice.val.drop iter.i, a.val < arenaLen t₁.scope.nodes) →
      TermsPrivExt t₀ res.2 ∧ res.1.val < arenaLen res.2.scope.nodes := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t₁ f res h hExt hf hargs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨f1, t2⟩, happ, hloop⟩ := bind_eq_ok h
    have ha0 : (iter.slice.val[iter.i]'hlt').val < arenaLen t₁.scope.nodes :=
      hargs _ (by rw [hdrop]; exact .head _)
    obtain ⟨hExt2, hf1⟩ := terms_app_priv_ext (t₀ := t₁) (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hf ha0 happ
    have hle : arenaLen t₁.scope.nodes ≤ arenaLen t2.scope.nodes :=
      arenaLen_le_of_extends hExt.1.terms.nodesWF hExt2.1.terms.nodesWF hExt2.nodesExt
    exact ih { iter with i := iter.i + 1 } t2 f1 res hloop (hExt.trans hExt2) hf1
      (fun a ha => Nat.lt_of_lt_of_le (hargs a (by rw [hdrop]; exact .tail _ ha)) hle)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨hExt, hf⟩

theorem terms_apps_priv_ext {t₀ t₁ t₂ : term.Terms} {f r : U32} {args : Slice U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < arenaLen t₁.scope.nodes)
    (hargs : ∀ a ∈ args.val, a.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.apps t₁ f args = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact terms_apps_loop_priv_ext t₀ _ t₁ f (r, t₂) h hExt hf (by simpa using hargs)

theorem terms_constant_priv_ext {t₀ t₁ t₂ : term.Terms} {n r : U32} {us : Slice U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.constant t₁ n us = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  unfold term.Terms.constant at h
  obtain ⟨ua, _, h⟩ := bind_eq_ok h
  exact terms_node_priv_ext hExt h (r := .const n (UniverseArgs.toList ua)) rfl

private theorem abstract_range_go_base_priv (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      out.2.1.scope.nodes.base = t.scope.nodes.base ∧
      out.2.1.scope.«meta».base = t.scope.«meta».base ∧
      out.2.1.scope.nodes.private = t.scope.nodes.private ∧
      out.2.1.scope.«meta».private = t.scope.«meta».private := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨n, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      cases n with
      | Free i2 =>
        dsimp only at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact terms_node_base_priv hnode
        · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      | App a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Lam a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Pi a b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := terms_node_base_priv hnode
        exact ⟨b3.1.trans (b2.1.trans b1.1), b3.2.1.trans (b2.2.1.trans b1.2.1),
          b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1), b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2)⟩
      | Let a v b =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t3, c3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := ih _ _ _ _ _ h2
        have b3 := ih _ _ _ _ _ h3
        have b4 := terms_node_base_priv hnode
        exact ⟨b4.1.trans (b3.1.trans (b2.1.trans b1.1)),
          b4.2.1.trans (b3.2.1.trans (b2.2.1.trans b1.2.1)),
          b4.2.2.1.trans (b3.2.2.1.trans (b2.2.2.1.trans b1.2.2.1)),
          b4.2.2.2.trans (b3.2.2.2.trans (b2.2.2.2.trans b1.2.2.2))⟩
      | Proj _ _ a =>
        obtain ⟨⟨_, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have b1 := ih _ _ _ _ _ h1
        have b2 := terms_node_base_priv hnode
        exact ⟨b2.1.trans b1.1, b2.2.1.trans b1.2.1, b2.2.2.1.trans b1.2.2.1, b2.2.2.2.trans b1.2.2.2⟩
      | _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem terms_abstract_range_priv_ext {t₀ t₁ t₂ : term.Terms} {e lo hi r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_range_ok hExt.1 h
  have hsc := abstract_range_scope h
  have hbp : t₂.scope.nodes.base = t₁.scope.nodes.base ∧ t₂.scope.«meta».base = t₁.scope.«meta».base ∧
      t₂.scope.nodes.private = t₁.scope.nodes.private ∧ t₂.scope.«meta».private = t₁.scope.«meta».private := by
    unfold term.Terms.abstract_range at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact abstract_range_go_base_priv _ _ _ _ _ _ hgo
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

private theorem storage_intern_base_priv {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    s'.nodes.base = s.nodes.base ∧ s'.«meta».base = s.«meta».base ∧
    s'.nodes.private = s.nodes.private ∧ s'.«meta».private = s.«meta».private := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  cases sh with
  | Rigid key =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      split at h <;> (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩)
  | _ =>
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    cases o0 with
    | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some val => exact storage_node_base_priv h

private theorem close_atom_base_priv (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      res.2.nodes.base = s.nodes.base ∧ res.2.«meta».base = s.«meta».base ∧
      res.2.nodes.private = s.nodes.private ∧ res.2.«meta».private = s.«meta».private := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth res h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hsmBP : ∀ s1 sh1, sm = Sum.inl (s1, sh1) →
          s1.nodes.base = s.nodes.base ∧ s1.«meta».base = s.«meta».base ∧
          s1.nodes.private = s.nodes.private ∧ s1.«meta».private = s.«meta».private := by
        intro s1 sh1 hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
          · simp only [hne] at hsm; rw [hEq] at hsm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm)); exact ⟨rfl, rfl, rfl, rfl⟩
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Result.ok_injective hsm
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none => rw [hEq] at hsm; cases Result.ok_injective hsm
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none => rw [hEq] at hsm; cases Result.ok_injective hsm
                | some _ =>
                  rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨b3p.1.trans (b2p.1.trans b1p.1), b3p.2.1.trans (b2p.2.1.trans b1p.2.1),
                    b3p.2.2.1.trans (b2p.2.2.1.trans b1p.2.2.1), b3p.2.2.2.trans (b2p.2.2.2.trans b1p.2.2.2)⟩
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Result.ok_injective hsm
          | some _ =>
            rw [hEq] at hsm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hsm))
            exact ih _ _ _ _ h1
      have hsmBPR : ∀ p, sm = Sum.inr p →
          p.2.nodes.base = s.nodes.base ∧ p.2.«meta».base = s.«meta».base ∧
          p.2.nodes.private = s.nodes.private ∧ p.2.«meta».private = s.«meta».private := by
        intro p hEq
        cases nd with
        | Bound _ => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
        | Rigid tok =>
          by_cases hne : (tok != target) = true
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          · simp only [hne] at hsm; rw [hEq] at hsm; cases Result.ok_injective hsm
        | App a b1 =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none =>
              rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
              have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
              exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
            | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Bind _ a b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
              | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Let a v b1 =>
          obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            cases o2 with
            | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
            | some _ =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              cases o3 with
              | none =>
                rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2
                exact ⟨b2p.1.trans b1p.1, b2p.2.1.trans b1p.2.1, b2p.2.2.1.trans b1p.2.2.1, b2p.2.2.2.trans b1p.2.2.2⟩
              | some _ =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                cases o4 with
                | none =>
                  rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm)
                  have b1p := ih _ _ _ _ h1; have b2p := ih _ _ _ _ h2; have b3p := ih _ _ _ _ h3
                  exact ⟨b3p.1.trans (b2p.1.trans b1p.1), b3p.2.1.trans (b2p.2.1.trans b1p.2.1),
                    b3p.2.2.1.trans (b2p.2.2.1.trans b1p.2.2.1), b3p.2.2.2.trans (b2p.2.2.2.trans b1p.2.2.2)⟩
                | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
        | Proj _ _ a =>
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => rw [hEq] at hsm; cases Sum.inr.inj (Result.ok_injective hsm); exact ih _ _ _ _ h1
          | some _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      cases sm with
      | inl p =>
        obtain ⟨st1, sh1⟩ := p
        have bp1 := hsmBP st1 sh1 rfl
        obtain ⟨⟨o1, st2⟩, hint, h⟩ := bind_eq_ok h
        have bp2 := storage_intern_base_priv hint
        cases o1 with
        | none =>
          cases Result.ok_injective h
          exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
        | some _ =>
          obtain ⟨st3, hsave, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at hsave
          obtain ⟨_, _, hsave⟩ := bind_eq_ok hsave
          cases Result.ok_injective hsave
          exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
      | inr p =>
        have hp := hsmBPR p rfl
        cases Result.ok_injective h
        exact hp

theorem terms_abstract_free_priv_ext {t₀ t₁ t₂ : term.Terms} {e var depth r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < arenaLen t₁.scope.nodes)
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < arenaLen t₂.scope.nodes := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_free_ok hExt.1 h
  have hsc := abstract_free_scope h
  have hbp : t₂.scope.nodes.base = t₁.scope.nodes.base ∧ t₂.scope.«meta».base = t₁.scope.«meta».base ∧
      t₂.scope.nodes.private = t₁.scope.nodes.private ∧ t₂.scope.«meta».private = t₁.scope.«meta».private := by
    unfold term.Terms.abstract_free at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift, bind_ok] at h
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold term.scope_adapter.close at h
      obtain ⟨⟨target, t1'⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨⟨o, s'⟩, hcl, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have bp1 := terms_node_base_priv hnode
      unfold scope_backend.Storage.close at hcl
      have bp2 := close_atom_base_priv target _ _ _ _ hcl
      exact ⟨bp2.1.trans bp1.1, bp2.2.1.trans bp1.2.1, bp2.2.2.1.trans bp1.2.2.1, bp2.2.2.2.trans bp1.2.2.2⟩
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.trans ⟨hok2, by rw [hu2]; exact hExt.2.1, hExt.2.2.1.scope_grow hsc hxN,
    hbp.1, hbp.2.1, by rw [hu2], hbp.2.2.1, hbp.2.2.2, by rw [hu2],
    hxN, by rw [hu2]; exact ArenaExtends.refl _⟩,
    rawTermDenotes_lt hok2.terms.nodesWF (hraw raw hraw0)⟩

end Layered.Check
