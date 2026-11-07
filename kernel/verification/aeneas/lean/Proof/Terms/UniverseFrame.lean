import Proof.Terms.UniverseTraversal

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The universe-instantiation context vectors are unchanged by syntax construction and recursive traversal. -/
structure InstanceFrame (t t' : term.Terms) : Prop where
  params : t'.instance_params = t.instance_params
  levels : t'.instance_levels = t.instance_levels
  memo : t'.instantiated = t.instantiated

theorem InstanceFrame.refl (t : term.Terms) : InstanceFrame t t := ⟨rfl, rfl, rfl⟩

theorem InstanceFrame.trans {t t' t'' : term.Terms} (h : InstanceFrame t t')
    (h' : InstanceFrame t' t'') : InstanceFrame t t'' :=
  ⟨h'.params.trans h.params, h'.levels.trans h.levels, h'.memo.trans h.memo⟩

theorem node_frame {t node result t'}
    (h : term.Terms.node t node = ok (result, t')) : InstanceFrame t t' := by
  unfold term.Terms.node at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

theorem subst_level_frame {t level ps us result t'}
    (h : term.Terms.subst_level t level ps us = ok (result, t')) : InstanceFrame t t' := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

private theorem subst_levels_loop_frame (ps us : Slice U32) :
    ∀ iter t out t' out',
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = ok (t', out') →
      InstanceFrame t t' := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro rec ih iter t out t' out' h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact .refl _
  | some level =>
    obtain ⟨⟨index, next⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨out1, _, h⟩ := bind_eq_ok h
    exact (subst_level_frame hs).trans (ih rest next out1 t' out' h)

private theorem subst_levels_frame {t ls ps us args t'}
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = ok (args, t')) : InstanceFrame t t' := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨next, out⟩, hs, h⟩ := bind_eq_ok h
  obtain ⟨args', _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact subst_levels_loop_frame ps us iter t _ _ _ hs

/-- The recursive instantiator's memo is interpreted in the unchanged context vectors. -/
theorem instantiate_levels_go_frame (ps us : Slice U32) :
    ∀ t e cache result t' cache',
      term.Terms.instantiate_levels.go t e ps us cache = ok (result, t', cache') → InstanceFrame t t' := by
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
      have hf : InstanceFrame t next := by
        cases cloned with
        | «Sort» level =>
          obtain ⟨⟨_, _⟩, hs, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact subst_level_frame hs
        | Const n levels =>
          obtain ⟨slice, _, hr⟩ := bind_eq_ok hr
          obtain ⟨⟨_, _⟩, hs, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          exact subst_levels_frame hs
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
        exact hf.trans (node_frame hc)
  · cases Result.ok_injective h; exact .refl _

end Kernel.Proof.Terms
