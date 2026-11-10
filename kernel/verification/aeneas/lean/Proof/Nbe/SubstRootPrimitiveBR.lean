import Proof.Nbe.SubstRootInvariant
import Proof.Nbe.IdentityLevelsBR

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Cloning the universe-parameter vector retains its exact handles. -/
private theorem clone_params {v v' : alloc.vec.Vec U32}
    (hc : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') : v' = v := by
  unfold alloc.vec.CloneVec.clone at hc
  obtain ⟨slice, hs, hc⟩ := bind_eq_ok hc
  have hclone := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs] at hclone
  simp only [WP.spec_ok] at hclone
  cases Result.ok_injective hc
  cases v
  cases hclone
  rfl

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- Substitution-root interning preserves the invariant and returns the declaration's exact universe assignment. -/
theorem NeedsBR.substRoot_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBR.SubstRootSpec W names := by
  intro self n levels out hc G Δ us d hi hl hd hlen
  unfold nbe.Engine.subst_root at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨dr, hdecl, hc⟩ := bind_eq_ok hc
  cases dr with
  | Err err =>
    cases Result.ok_injective hc
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hh => by cases hh⟩
  | Ok raw =>
    obtain ⟨di, hdi, hread⟩ := hi.world.declRead hdecl
    cases hd.symm.trans hdi
    have hp : Levels.ParamsRead names raw.params.val d.params := by
      rw [hi.world.nameKeys]
      exact hread.params
    obtain ⟨ident, hid, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hb
      subst ident
      cases Result.ok_injective hc
      have heq := identityLevels_spec hi.store.universes.storage rfl (by simpa [alloc.vec.Vec.deref] using hp) hl hid
      have hroot : CEnv.root d.params us = .mk id [] := by
        rw [heq]
        simp [CEnv.root, substOf_paramLevels]
      refine ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hh => ?_⟩
      cases hh
      rw [hroot]
      exact ⟨hi.store.rootEnv, hi.handles.root⟩
    · obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
      rw [Terms.map_get_lookup name_list_eq_spec self.s.subst_ids (n, levels)] at hh
      have hh := Result.ok_injective hh
      cases hit with
      | some sid =>
        simp only [lift, bind_ok] at hc
        obtain ⟨sb, hsb, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        have hsb := vec_index hsb
        rw [U32.cast_Usize_val_eq] at hsb
        obtain ⟨sb', d', us', hs', hd', hl', hr, ho⟩ := hi.cache.substIds n levels sid hh
        cases hsb.symm.trans hs'
        cases hd.symm.trans hd'
        cases hl.functional hl'
        have hr' : EnvRep (Rd.ofEngine names self) sb.root (CEnv.root d.params us) := by
          simpa [CEnv.root, hlen] using hr
        exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hh => by cases hh; exact ⟨hr', ho⟩⟩
      | none =>
        obtain ⟨sid, hsid, hc⟩ := bind_eq_ok hc
        obtain ⟨root, hroot, hc⟩ := bind_eq_ok hc
        obtain ⟨envs, henvs, hc⟩ := bind_eq_ok hc
        obtain ⟨params, hcopy, hc⟩ := bind_eq_ok hc
        have hpEq := clone_params hcopy
        subst params
        obtain ⟨arc, harc, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective harc
        obtain ⟨substs, hsubsts, hc⟩ := bind_eq_ok hc
        obtain ⟨⟨old, ids⟩, hins, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        have hrval : root.val = self.s.envs.val.length := (id_val hroot).trans (alloc.vec.Vec.len_val _)
        have hsval : sid.val = self.s.substs.val.length := (id_val hsid).trans (alloc.vec.Vec.len_val _)
        have hrbound : root.val < U32.max - 1 := id_lt_stuck hroot
        have hsnone : sid ≠ nbe.NONE := by
          intro eq
          have := id_lt_stuck hsid
          norm_num [eq, nbe.NONE, U32.max, U32.rMax, U32.numBits] at this
        let node : nbe.EnvNode := {
          parent := root, value := 0#u32, len := 0#u32, subst := sid,
          frame := nbe.NONE, presence := 0#u64, pruned_mask := 0#u64, pruned := nbe.ROOT}
        let sb : nbe.Subst := {params := alloc.sync.Arc.from_vec raw.params, levels, root}
        have he : envs.val = self.s.envs.val ++ [node] := vec_push henvs
        have ht : substs.val = self.s.substs.val ++ [sb] := vec_push hsubsts
        let R' : Rd := ⟨names, {self.s with envs, substs, subst_ids := ids}, self.env⟩
        have hold : ∀ (i : Nat) x, self.s.envs.val[i]? = some x → envs.val[i]? = some x := by
          intro i x hi
          rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
          exact hi
        have hsold : ∀ (i : Nat) x, self.s.substs.val[i]? = some x → substs.val[i]? = some x := by
          intro i x hi
          rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
          exact hi
        have hx : StoreExtends (Rd.ofEngine names self) R' := .substStore _ envs substs ids hold hsold
        have hsb : substs.val[sid.val]? = some sb := by simp [ht, hsval]
        have hsubst : R'.SubstReads sid (substOf d.params us) := by
          right
          refine ⟨hsnone, sb, d.params, us, hsb, ?_, hl, ?_⟩
          · simpa [R', sb, alloc.sync.Arc.from_vec, alloc.sync.Arc.deref, alloc.vec.Vec.val, Levels.ParamsRead] using hp
          · simp [hlen]
        have hrootread : EnvRep R' root (CEnv.root d.params us) := by
          exact .root (node := ⟨root, 0#u32, 0#u32, sid, nbe.NONE⟩)
            (by simp [R', Rd.envAt, he, hrval, node]) rfl rfl hsubst
        have hids : ∀ n' l' s, Model.FiniteMap.lookup ids.contents (n', l') = some s →
            ∃ sb' d' us', substs.val[s.val]? = some sb' ∧ W.decl n' = some d' ∧
              (Rd.ofEngine names self).LvlsReads l' us' ∧ EnvRep R' sb'.root
                (.mk (if d'.params.length = us'.length then substOf d'.params us' else id) []) ∧
              (G.withEnv root .independent).handles.env sb'.root = .independent := by
          intro n' l' s hs
          rw [Terms.map_insert_contents name_list_eq_spec hins] at hs
          by_cases heq : (n', l') = (n, levels)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rw [Model.FiniteMap.lookup_put_same] at hs
            cases hs
            exact ⟨sb, d, us, hsb, hd, hl, by simpa [hlen, CEnv.root] using hrootread,
              by simp [sb, Ghost.withEnv]⟩
          · rw [Model.FiniteMap.lookup_put_other _ _ _ _ heq] at hs
            obtain ⟨sb', d', us', hsb', hd', hl', hr', ho'⟩ := hi.cache.substIds n' l' s hs
            exact ⟨sb', d', us', hsold _ _ hsb', hd', hl', hr'.mono hx, by
              by_cases hroot' : sb'.root = root
              · simp [Ghost.withEnv, hroot']
              · simp [Ghost.withEnv, Function.update_of_ne hroot', ho']⟩
        obtain ⟨hi', hg, hx', ho⟩ := hi.appendSubst root sid node sb envs substs ids hrval hsval hrbound
          he ht ⟨rfl, rfl, rfl, rfl⟩ rfl hids
        exact ⟨G.withEnv root .independent, Δ, hg, .refl _, hi', hx'.issued,
          fun _ hh => by cases hh; exact ⟨hrootread, ho⟩⟩

/-- Reading a substitution's root discards captured cells and retains its assignment. -/
theorem rootOf_inv {W G Δ names self view env root σ}
    (hi : Inv W G Δ names self) (hv : nbe.Engine.view self = ok view)
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (hc : nbe.View.root_of view env = ok root) :
    EnvRep (Rd.ofEngine names self) root (.mk σ.subst []) ∧
      G.handles.env root = .independent := by
  cases Result.ok_injective hv
  unfold nbe.View.root_of at hc
  simp only [lift, bind_ok] at hc
  obtain ⟨raw, hn, hc⟩ := bind_eq_ok hc
  have hn := vec_index hn
  rw [U32.cast_Usize_val_eq] at hn
  obtain ⟨node, hnode, hs, _⟩ := he.node
  have eq : node = ⟨raw.parent, raw.value, raw.len, raw.subst, raw.frame⟩ := by
    change Option.map _ self.s.envs.val[env.val]? = some node at hnode
    rw [hn] at hnode
    exact (Option.some.inj hnode).symm
  subst node
  split at hc
  · rename_i hnone
    cases Result.ok_injective hc
    have hid : σ.subst = id := by
      rcases hs with ⟨_, hid⟩ | ⟨h, _⟩
      · exact hid
      · apply False.elim
        apply h
        change raw.subst = nbe.NONE
        rw [hnone]
        unfold nbe.NONE
        decide
    rw [hid]
    exact ⟨hi.store.rootEnv, hi.handles.root⟩
  · obtain ⟨sb, hsb, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    have hsb := vec_index hsb
    rw [U32.cast_Usize_val_eq] at hsb
    obtain ⟨node, hnode, hsubst, hframe, hlen, horigin⟩ := hi.handles.substRoots raw.subst sb hsb
    exact ⟨.root hnode hframe hlen (hsubst ▸ hs), horigin⟩


end Kernel.Proof.Nbe
