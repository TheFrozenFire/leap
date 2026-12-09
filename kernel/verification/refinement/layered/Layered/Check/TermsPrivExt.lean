import Layered.Check.Instantiate

/-! Term and universe arena growth across private builder calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- An arena keeps the `.base` and `.private` fields of another. -/
def ArenaForkKeep {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

/-- Each of the seven term arenas of `t` keeps the `.base` and `.private` fields of `s`'s. -/
structure StorageForkKeep (s t : scope_backend.Storage) : Prop where
  packed : ArenaForkKeep s.packed t.packed
  extra : ArenaForkKeep s.extra t.extra
  level_args : ArenaForkKeep s.level_args t.level_args
  wide_masks : ArenaForkKeep s.wide_masks t.wide_masks
  nats : ArenaForkKeep s.nats t.nats
  strs : ArenaForkKeep s.strs t.strs
  free_bounds : ArenaForkKeep s.free_bounds t.free_bounds

/-- `t₁` privately extends `t₀`: preserves `StoreOK`, `LevelArenaWF`, `InstOK`, the `.base` and
`.private` fields of the term arenas and `levels`, and monotonically extends them. -/
def TermsPrivExt (t₀ t₁ : term.Terms) : Prop :=
  StoreOK t₁.u.levels t₁.scope ∧
  LevelArenaWF t₁.u.levels ∧
  InstOK t₁ ∧
  StorageForkKeep t₀.scope t₁.scope ∧
  ArenaForkKeep t₀.u.levels t₁.u.levels ∧
  TermArenasExtend t₀.scope t₁.scope ∧
  ArenaExtends t₀.u.levels t₁.u.levels

theorem TermsPrivExt.of_base {t : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    TermsPrivExt t t :=
  ⟨hok, hlw, hinst, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    ⟨rfl, rfl⟩, .refl _, .refl _⟩

theorem TermsPrivExt.nodesExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    TermArenasExtend t₀.scope t₁.scope :=
  h.2.2.2.2.2.1

theorem TermsPrivExt.levelsExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.u.levels t₁.u.levels :=
  h.2.2.2.2.2.2

theorem TermsPrivExt.trans {t₀ t₁ t₂ : term.Terms}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ t₂) : TermsPrivExt t₀ t₂ := by
  obtain ⟨-, -, -, k1, l1, n1, v1⟩ := h1
  obtain ⟨ok, lw, inst, k2, l2, n2, v2⟩ := h2
  have fk : ∀ {α : Type} {a b c : verified_arena.Arena α}, ArenaForkKeep a b → ArenaForkKeep b c →
      ArenaForkKeep a c := fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩
  exact ⟨ok, lw, inst, ⟨fk k1.packed k2.packed, fk k1.extra k2.extra, fk k1.level_args k2.level_args,
    fk k1.wide_masks k2.wide_masks, fk k1.nats k2.nats, fk k1.strs k2.strs,
    fk k1.free_bounds k2.free_bounds⟩, fk l1 l2, n1.trans n2, v1.trans v2⟩

structure ArenaGrowth {α : Type} (a b : verified_arena.Arena α) : Prop where
  base : b.base = a.base
  privacy : b.private = a.private
  tail : a.tail.val <+: b.tail.val

theorem ArenaGrowth.refl {α : Type} (a : verified_arena.Arena α) : ArenaGrowth a a :=
  ⟨rfl, rfl, ⟨[], List.append_nil _⟩⟩

theorem ArenaGrowth.trans {α : Type} {a b c : verified_arena.Arena α}
    (h : ArenaGrowth a b) (k : ArenaGrowth b c) : ArenaGrowth a c :=
  ⟨k.base.trans h.base, k.privacy.trans h.privacy, h.tail.trans k.tail⟩

private theorem arena_push_growth {α : Type} {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok b) : ArenaGrowth a b := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, pushed, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, [x], (Leap.Refinement.Models.vec_push_val pushed).symm⟩

theorem rawTermDenotes_lt {A : scope_backend.Storage} (hw : TermStoreWF A)
    {e : U32} {r : RawTerm} (h : RawTermDenotes (termCell A) e r) : e.val < termLen A := by
  cases h <;> exact termCell_some_lt hw.packed ‹_›

private theorem level_intern_growth {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    ArenaGrowth a a' := by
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
      · cases Result.ok_injective h; exact .refl _
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact .refl _
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_growth ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]; exact .refl _
  · cases Result.ok_injective h; exact .refl _

/-- The worker may append to the tails of the seven term arenas. -/
structure StorageGrowth (s t : scope_backend.Storage) : Prop where
  packed : ArenaGrowth s.packed t.packed
  extra : ArenaGrowth s.extra t.extra
  level_args : ArenaGrowth s.level_args t.level_args
  wide_masks : ArenaGrowth s.wide_masks t.wide_masks
  nats : ArenaGrowth s.nats t.nats
  strs : ArenaGrowth s.strs t.strs
  free_bounds : ArenaGrowth s.free_bounds t.free_bounds

/-- The worker may append to the tails of its term and level arenas. -/
structure TermArenaGrowth (a b : term.Terms) : Prop where
  scope : StorageGrowth a.scope b.scope
  levels : ArenaGrowth a.u.levels b.u.levels

theorem TermArenaGrowth.refl (a : term.Terms) : TermArenaGrowth a a :=
  ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _⟩

theorem TermArenaGrowth.trans {a b c : term.Terms} (h : TermArenaGrowth a b) (k : TermArenaGrowth b c) :
    TermArenaGrowth a c :=
  ⟨⟨h.scope.packed.trans k.scope.packed, h.scope.extra.trans k.scope.extra,
    h.scope.level_args.trans k.scope.level_args, h.scope.wide_masks.trans k.scope.wide_masks,
    h.scope.nats.trans k.scope.nats, h.scope.strs.trans k.scope.strs,
    h.scope.free_bounds.trans k.scope.free_bounds⟩, h.levels.trans k.levels⟩

theorem term_level_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.level a node = Result.ok (i, b)) : TermArenaGrowth a b := by
  sorry

theorem terms_level_priv_ext {t₀ t₁ t₂ : term.Terms} {n : level_ast.Univ} {r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.level t₁ n = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  sorry

theorem terms_succ_priv_ext {t₀ t₁ t₂ : term.Terms} {a r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.succ t₁ a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  unfold term.Terms.succ term.Universes.succ at h
  exact terms_level_priv_ext hExt h

theorem ArenaGrowth.cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (h : ArenaGrowth a b) (wa : InMemoryArenaWF a) (wb : InMemoryArenaWF b) : ArenaExtends a b := by
  intro i x hx
  rw [arenaCell_eq_append wa] at hx
  rw [arenaCell_eq_append wb, h.base]
  obtain ⟨t, ht⟩ := h.tail
  have hlt : i < (a.base.values.val ++ a.tail.val).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  rw [← ht, ← List.append_assoc, List.getElem?_append_left hlt]
  exact hx

private theorem storage_free_variable_growth {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    StorageGrowth s s' := by
  sorry

private theorem storage_node_growth {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    StorageGrowth s s' := by
  sorry

private theorem terms_node_growth {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = Result.ok (i, t')) :
    StorageGrowth t.scope t'.scope := by
  sorry

theorem terms_node_priv_ext {t₀ t₁ t₂ : term.Terms} {nd : expr_ast.Node} {r : RawTerm} {i : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.node t₁ nd = Result.ok (i, t₂))
    (hr : RawOfNode (termCell t₁.scope) nd r) :
    TermsPrivExt t₀ t₂ ∧ i.val < termLen t₂.scope := by
  sorry

theorem terms_app_priv_ext {t₀ t₁ t₂ : term.Terms} {f a r : U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < termLen t₁.scope) (ha : a.val < termLen t₁.scope)
    (h : term.Terms.app t₁ f a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  sorry

theorem terms_apps_loop_priv_ext (t₀ : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (t₁ : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t₁ f = Result.ok res →
      TermsPrivExt t₀ t₁ → f.val < termLen t₁.scope →
      (∀ a ∈ iter.slice.val.drop iter.i, a.val < termLen t₁.scope) →
      TermsPrivExt t₀ res.2 ∧ res.1.val < termLen res.2.scope := by
  sorry

theorem terms_apps_priv_ext {t₀ t₁ t₂ : term.Terms} {f r : U32} {args : Slice U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < termLen t₁.scope)
    (hargs : ∀ a ∈ args.val, a.val < termLen t₁.scope)
    (h : term.Terms.apps t₁ f args = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact terms_apps_loop_priv_ext t₀ _ t₁ f (r, t₂) h hExt hf (by simpa using hargs)

theorem terms_constant_priv_ext {t₀ t₁ t₂ : term.Terms} {n r : U32} {us : Slice U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.constant t₁ n us = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  unfold term.Terms.constant at h
  obtain ⟨ua, _, h⟩ := bind_eq_ok h
  exact terms_node_priv_ext hExt h (r := .const n (UniverseArgs.toList ua)) rfl

private theorem abstract_range_go_growth (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      StorageGrowth t.scope out.2.1.scope := by
  sorry

theorem terms_abstract_range_growth {t₁ t₂ : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_growth _ _ _ _ _ _ hgo

theorem terms_abstract_range_priv_ext {t₀ t₁ t₂ : term.Terms} {e lo hi r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < termLen t₁.scope)
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  sorry

theorem storage_intern_growth {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    StorageGrowth s s' := by
  sorry

private theorem close_atom_growth (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      StorageGrowth s res.2 := by
  sorry

theorem terms_abstract_free_growth {t₁ t₂ : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope := by
  sorry

theorem terms_abstract_free_priv_ext {t₀ t₁ t₂ : term.Terms} {e var depth r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < termLen t₁.scope)
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  sorry

theorem term_node_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.node a node = Result.ok (i, b)) : TermArenaGrowth a b := by
  sorry

theorem LevelSteps.arena_growth {a b : term.Terms} (steps : LevelSteps a b) : TermArenaGrowth a b := by
  sorry

private theorem max_level_growth {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_growth call | cases Result.ok_injective call; exact .refl _

private theorem imax_level_growth {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact .refl _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_growth call
  · exact level_intern_growth call

private theorem level_substitute_growth (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → ArenaGrowth a out.2.1 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact .refl _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact .refl _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_growth intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_growth call) | exact both.trans (imax_level_growth call)

private theorem subst_level_growth {t b e ps us i} (call : term.Terms.subst_level t e ps us = Result.ok (i, b)) :
    TermArenaGrowth t b := by
  sorry

private theorem subst_levels_loop_growth (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermArenaGrowth t out.1 := by
  sorry

private theorem instantiate_go_growth (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermArenaGrowth t out.2.1 := by
  sorry

theorem terms_instantiate_levels_growth {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermArenaGrowth a b := by
  sorry

end Layered.Check
