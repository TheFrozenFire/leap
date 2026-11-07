import Proof.Terms.ScopeLifecycle
import Proof.Terms.UniverseFrame

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Compositional effects of term construction and universe-level substitution. -/
class TermEffectRules (R : term.Terms → term.Terms → Prop) : Prop where
  refl : ∀ t, R t t
  trans : ∀ {t t' t''}, R t t' → R t' t'' → R t t''
  node : ∀ {t node result t'}, term.Terms.node t node = ok (result, t') → R t t'
  level : ∀ {t level ps us result t'}, term.Terms.subst_level t level ps us = ok (result, t') → R t t'

/-- A relation established by a term traversal's sequence of constructors. -/
structure TermEffect (R : term.Terms → term.Terms → Prop) (t t' : term.Terms) : Prop where
  holds : R t t'

theorem TermEffect.refl {R} [TermEffectRules R] (t) : TermEffect R t t := ⟨TermEffectRules.refl t⟩
theorem TermEffect.trans {R} [TermEffectRules R] {t t' t''}
    (h : TermEffect R t t') (h' : TermEffect R t' t'') : TermEffect R t t'' :=
  ⟨TermEffectRules.trans h.holds h'.holds⟩
theorem TermEffect.node {R} [TermEffectRules R] {t node result t'}
    (h : term.Terms.node t node = ok (result, t')) : TermEffect R t t' := ⟨TermEffectRules.node h⟩
theorem TermEffect.level {R} [TermEffectRules R] {t level ps us result t'}
    (h : term.Terms.subst_level t level ps us = ok (result, t')) : TermEffect R t t' := ⟨TermEffectRules.level h⟩

instance termScopeEffects : TermEffectRules (fun t t' => ScopeFrame t.scope t'.scope) where
  refl := fun _ => .refl _
  trans := fun h h' => h.trans h'
  node := fun h => node_scope_frame h
  level := fun h => by
    unfold term.Terms.subst_level at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact .refl _

instance termFreeEffects : TermEffectRules (fun t t' => FreeNamesWF t.scope → FreeNamesWF t'.scope) where
  refl := fun _ hw => hw
  trans := fun h h' hw => h' (h hw)
  node := fun h hw => hw.node h
  level := fun h => by
    unfold term.Terms.subst_level at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fun hw => hw

instance termInstanceEffects : TermEffectRules InstanceFrame where
  refl := fun _ => .refl _
  trans := fun h h' => h.trans h'
  node := fun h => node_frame h
  level := fun h => subst_level_frame h

private theorem subst_levels_loop_effect {R} [TermEffectRules R] (ps us : Slice U32) :
    ∀ iter t out t' out',
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = ok (t', out') →
      TermEffect R t t' := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro rec ih iter t out t' out' h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact .refl _
  | some level =>
    obtain ⟨⟨index, next⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨out1, _, h⟩ := bind_eq_ok h
    exact (TermEffect.level hs).trans (ih rest next out1 t' out' h)

private theorem subst_levels_effect {R} [TermEffectRules R] {t ls ps us args t'}
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = ok (args, t')) : TermEffect R t t' := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨next, out⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨args', _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact subst_levels_loop_effect ps us iter t _ _ _ hs

/-- The recursive instantiator's memo is interpreted in the unchanged context vectors. -/
theorem instantiate_levels_go_effect {R} [TermEffectRules R] (ps us : Slice U32) :
    ∀ t e cache result t' cache',
      term.Terms.instantiate_levels.go t e ps us cache = ok (result, t', cache') → TermEffect R t t' := by
  partial_induct term.Terms.instantiate_levels.go
  intro rec ih t e cache result t' cache' h
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨metadata, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨cached, _, h⟩ := bind_eq_ok h
    cases cached with
    | some found => cases Result.ok_injective h; exact .refl _
    | none =>
      obtain ⟨node, _, h⟩ := bind_eq_ok h
      obtain ⟨cloned, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨next, memo, rebuilt⟩, hr, h⟩ := bind_eq_ok h
      have hf : TermEffect R t next := by
        cases cloned with
        | «Sort» level =>
          obtain ⟨⟨_, _⟩, hs, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact TermEffect.level hs
        | Const n levels =>
          obtain ⟨slice, _, hr⟩ := bind_eq_ok hr
          obtain ⟨⟨_, _⟩, hs, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact subst_levels_effect hs
        | App a b | Lam a b | Pi a b =>
          obtain ⟨⟨ia, ta, ma⟩, ha, hr⟩ := bind_eq_ok hr
          obtain ⟨⟨ib, tb, mb⟩, hb, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact (ih t a cache ia ta ma ha).trans (ih ta b ma ib _ _ hb)
        | Let a v b =>
          obtain ⟨⟨ia, ta, ma⟩, ha, hr⟩ := bind_eq_ok hr
          obtain ⟨⟨iv, tv, mv⟩, hv, hr⟩ := bind_eq_ok hr
          obtain ⟨⟨ib, tb, mb⟩, hb, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact ((ih t a cache ia ta ma ha).trans (ih ta v ma iv tv mv hv)).trans (ih tv b mv ib _ _ hb)
        | Proj n index a =>
          obtain ⟨⟨ia, ta, ma⟩, ha, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact ih t a cache ia _ _ ha
        | Bound _ | Free _ | Nat _ | Str _ => cases Result.ok_injective hr; exact .refl _
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨same, _, h⟩ := bind_eq_ok h
      cases same with
      | true =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hf
      | false =>
        obtain ⟨⟨index, finalTerms⟩, hc, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hf.trans (TermEffect.node hc)
  · cases Result.ok_injective h; exact .refl _

/-- Range abstraction has only construction effects on persistent term storage. -/
theorem abstract_range_go_effect {R} [TermEffectRules R] (range : U32 × U32) :
    ∀ t e depth cache result t' cache',
      term.Terms.abstract_range.go t e range depth cache = ok (result, t', cache') → TermEffect R t t' := by
  partial_induct term.Terms.abstract_range.go
  intro rec ih t e depth cache result t' cache' h
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact .refl _
  · obtain ⟨cached, _, h⟩ := bind_eq_ok h
    cases cached with
    | some found => cases Result.ok_injective h; exact .refl _
    | none =>
      obtain ⟨node, _, h⟩ := bind_eq_ok h
      obtain ⟨cloned, _, h⟩ := bind_eq_ok h
      cases cloned with
      | Free var =>
        simp only at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨index, next⟩, hn, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact .node hn
        · cases Result.ok_injective h; exact .refl _
      | App a b =>
        obtain ⟨⟨ia, ta, ma⟩, ha, h⟩ := bind_eq_ok h
        obtain ⟨⟨ib, tb, mb⟩, hb, h⟩ := bind_eq_ok h
        obtain ⟨⟨index, next⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ((ih t a depth cache ia ta ma ha).trans (ih ta b depth ma ib tb mb hb)).trans (.node hn)
      | Lam a b | Pi a b =>
        obtain ⟨⟨ia, ta, ma⟩, ha, h⟩ := bind_eq_ok h
        obtain ⟨nextDepth, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨ib, tb, mb⟩, hb, h⟩ := bind_eq_ok h
        obtain ⟨⟨index, next⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ((ih t a depth cache ia ta ma ha).trans (ih ta b nextDepth ma ib tb mb hb)).trans (.node hn)
      | Let a v b =>
        obtain ⟨⟨ia, ta, ma⟩, ha, h⟩ := bind_eq_ok h
        obtain ⟨⟨iv, tv, mv⟩, hv, h⟩ := bind_eq_ok h
        obtain ⟨nextDepth, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨ib, tb, mb⟩, hb, h⟩ := bind_eq_ok h
        obtain ⟨⟨index, next⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (((ih t a depth cache ia ta ma ha).trans (ih ta v depth ma iv tv mv hv)).trans
          (ih tv b nextDepth mv ib tb mb hb)).trans (.node hn)
      | Proj n i a =>
        obtain ⟨⟨ia, ta, ma⟩, ha, h⟩ := bind_eq_ok h
        obtain ⟨⟨index, next⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (ih t a depth cache ia ta ma ha).trans (.node hn)
      | _ => cases Result.ok_injective h; exact .refl _

/-- Public range abstraction preserves each relation closed under its constructors. -/
theorem abstract_range_effect {R} [TermEffectRules R] {t e lo hi result t'}
    (h : term.Terms.abstract_range t e lo hi = ok (result, t')) : TermEffect R t t' := by
  unfold term.Terms.abstract_range at h
  obtain ⟨cache, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨index, next, memo⟩, hg, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_effect (lo, hi) t e 0#u32 cache result t' memo hg

/-- The public universe instantiator has the scope effects of its constructors; replacing its private memo and level context has no scope effect. -/
theorem instantiate_levels_scope_effect {R : scope_backend.Storage → scope_backend.Storage → Prop}
    [TermEffectRules (fun t t' => R t.scope t'.scope)] {t t' e ps us result}
    (h : term.Terms.instantiate_levels t e ps us = ok (result, t')) : R t.scope t'.scope := by
  unfold term.Terms.instantiate_levels at h
  obtain ⟨empty, _, h⟩ := bind_eq_ok h
  cases empty with
  | true => cases Result.ok_injective h; exact (TermEffect.refl (R := fun t t' => R t.scope t'.scope) t).holds
  | false =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨metadata, _, h⟩ := bind_eq_ok h
    cases hp : metadata.polymorphic with
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact (TermEffect.refl (R := fun t t' => R t.scope t'.scope) t).holds
    | true =>
      simp only [hp, ↓reduceIte] at h
      obtain ⟨identity, _, h⟩ := bind_eq_ok h
      cases identity with
      | true => cases Result.ok_injective h; exact (TermEffect.refl (R := fun t t' => R t.scope t'.scope) t).holds
      | false =>
        obtain ⟨⟨cache, replacement⟩, htake, h⟩ := bind_eq_ok h
        unfold core.mem.take at htake
        obtain ⟨_, _, htake⟩ := bind_eq_ok htake
        cases Result.ok_injective htake
        obtain ⟨paramsDiffer, _, h⟩ := bind_eq_ok h
        cases paramsDiffer with
        | true =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
          have hf := instantiate_levels_go_effect (R := fun t t' => R t.scope t'.scope) ps us _ _ _ _ _ _ hgo
          cases Result.ok_injective h
          exact hf.holds
        | false =>
          obtain ⟨levelsDiffer, _, h⟩ := bind_eq_ok h
          cases levelsDiffer with
          | true =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
            have hf := instantiate_levels_go_effect (R := fun t t' => R t.scope t'.scope) ps us _ _ _ _ _ _ hgo
            cases Result.ok_injective h
            exact hf.holds
          | false =>
            obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
            have hf := instantiate_levels_go_effect (R := fun t t' => R t.scope t'.scope) ps us _ _ _ _ _ _ hgo
            cases Result.ok_injective h
            exact hf.holds

/-- Application-spine construction has only the effects of its node constructors. -/
theorem apps_loop_effect {R} [TermEffectRules R] : ∀ iter t f result t',
    term.Terms.apps_loop iter t f = ok (result, t') → TermEffect R t t' := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter t f result t' h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact .refl _
  | some arg =>
    obtain ⟨⟨index, next⟩, hc, h⟩ := bind_eq_ok h
    exact (TermEffect.node hc).trans (ih rest next index result t' h)

/-- Public application spines preserve every construction-closed term relation. -/
theorem apps_effect {R} [TermEffectRules R] {t f args result t'}
    (h : term.Terms.apps t f args = ok (result, t')) : TermEffect R t t' := by
  unfold term.Terms.apps at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  exact apps_loop_effect _ _ _ _ _ h

end Kernel.Proof.Terms
