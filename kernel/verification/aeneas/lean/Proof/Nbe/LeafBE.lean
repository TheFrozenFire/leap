import Proof.Nbe.LeafBuildBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The raw environment node used by leaf keys carries its represented substitution. -/
theorem leaf_env_subst {names self env σ i en}
    (hσ : EnvRep (Rd.ofEngine names self) env σ)
    (hi : lift (UScalar.cast .Usize env) = ok i)
    (hen : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      self.s.envs i = ok en) : (Rd.ofEngine names self).SubstReads en.subst σ.subst := by
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hen := vec_index hen
  rw [U32.cast_Usize_val_eq] at hen
  obtain ⟨node, hn, hs, hl⟩ := hσ.node
  have hat : (Rd.ofEngine names self).envAt env =
      some ⟨en.parent, en.value, en.len, en.subst, en.frame⟩ := by simp [Rd.envAt, hen]
  rw [hat] at hn
  cases hn
  exact hs

/-- Non-sentinel leaf hits replay independently under the keyed substitution. -/
theorem leaf_hit_value {W names G Δ self σ e subst key v}
    (hinv : Inv W G Δ names self) (hs : (Rd.ofEngine names self).SubstReads subst σ.subst)
    (hk : table.pack subst e = ok key) (hb : e.val < U32.max)
    (hget : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      self.s.consts key = ok (some v)) :
    NeedsBE.StoreOpPost W names G Δ self v self (LeafValue W σ e) := by
  obtain ⟨subst', e', f, a, hkey, hf, ha, hc, hi, hev⟩ :=
    hinv.cache.consts key v (table_get_has (leaf_pack_ne_empty hk hb) hget)
  obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hk).symm.trans hkey)
  have heq := Rd.SubstReads.functional hf hs
  subst f
  exact ⟨⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun w hw => by
    cases hw; exact ⟨a, ha, hc, hi, hev⟩⟩, .refl _ _⟩

/-- Leaf evaluation supplies its semantic result and footprint under the term-store index bound. -/
theorem eval_leaf_result (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hbound : NeedsBE.TermIndexBelowMax W)
    (himport : NeedsBE.ImportLevelSpec W names) (hsubst : NeedsBE.SubstLevelSpec W names)
    (hsort : NeedsBE.SortSpec W names) (hlevels : NeedsBE.ConstLevelsSpec W names)
    (hsubstList : NeedsBE.SubstListSpec W names) (hconstant : NeedsBE.ConstantSpec W names)
    (hliteral : NeedsBE.LiteralSpec W names)
    self env e out (h : Proof.Core.eval_leaf (Proof.Core.body fs) self env e = ok out)
    G Δ σ (hinv : Inv W G Δ names self) (hσ : EnvRep (Rd.ofEngine names self) env σ)
    (hbσ : σ.Below Δ.depth) (huσ : G.UsableEnv Δ env)
    (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
        (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G') ∧
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out := by
  let Goal : Prop := EnginePost W names G Δ self out
    (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
      (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G') ∧
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out
  change Goal
  dsimp only [Proof.Core.eval_leaf, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hn := hinv.world.terms view e node hv hnode
  have heBound := hbound e node hn
  cases node with
  | Free i =>
    obtain ⟨G', Δ', hg, hf, hinv', hx, hq⟩ := ih.local self i out h G Δ hinv
    have ht : termOrigin W Δ e = .dependent Δ.context := by
      unfold termOrigin
      simp [show HasFree W e from .free hn]
    have ho : (LocalOrigin.dependent Δ.context).Refines (G.termOrigin W Δ env e) := by
      rw [← ht]
      exact LocalOrigin.Refines.join_right huσ (termOrigin_allows W Δ e)
    refine ⟨⟨G', Δ', hg, hf, hinv', hx, fun v hv => ?_⟩, fun n hp ht hσp => ?_⟩
    · obtain ⟨a, ha, hsc, hu, hat⟩ := hq v hv
      exact ⟨a, ha, fun k _ => hsc k trivial, hu.trans ho,
        (hat.restrict ho).mono fun Δ'' ⟨l, hl, heq⟩ => heq ▸ Derives.free hn hl⟩
    · exact ih.local_footprint self i out h G Δ hinv n hp (ht i (.here hn))
  | «Sort» j =>
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hs := leaf_env_subst hσ hi hen
    obtain ⟨key, hk, h⟩ := bind_eq_ok h
    obtain ⟨hit, hget, h⟩ := bind_eq_ok h
    have finish : ∀ v self', out = (.Ok v, self') →
        NeedsBE.StoreOpPost W names G Δ self v self' (LeafValue W σ e) → Goal := by
      intro v self' he hpost
      subst out
      obtain ⟨hsem, hp⟩ := leaf_value_result (env := env) hpost (Or.inl ⟨j, hn⟩)
      exact ⟨hsem, fun n _ _ _ => hp n⟩
    cases hit with
    | some v => exact finish v self (Result.ok_injective h).symm (leaf_hit_value hinv hs hk heBound hget)
    | none =>
      obtain ⟨⟨l1, self1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨l2, self2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨⟨v, self3⟩, h3, h⟩ := bind_eq_ok h
      have hpost := build_sort_leaf himport hsubst hsort hinv hσ hn h1 h2 h3
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨storage, hstorage, h⟩ := bind_eq_ok h
      obtain ⟨base, hbase, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨tbl, hw, h⟩ := bind_eq_ok h
        exact finish _ _ (Result.ok_injective h).symm (leaf_value_insert hpost hs (pack_val hk) hw)
      · exact finish _ _ (Result.ok_injective h).symm hpost
  | Const n args =>
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨en, hen, h⟩ := bind_eq_ok h
    have hs := leaf_env_subst hσ hi hen
    obtain ⟨key, hk, h⟩ := bind_eq_ok h
    obtain ⟨hit, hget, h⟩ := bind_eq_ok h
    have finish : ∀ v self', out = (.Ok v, self') →
        NeedsBE.StoreOpPost W names G Δ self v self' (LeafValue W σ e) → Goal := by
      intro v self' he hpost
      subst out
      obtain ⟨hsem, hp⟩ := leaf_value_result (env := env) hpost (Or.inr (Or.inl ⟨n, args, hn⟩))
      exact ⟨hsem, fun n _ _ _ => hp n⟩
    cases hit with
    | some v => exact finish v self (Result.ok_injective h).symm (leaf_hit_value hinv hs hk heBound hget)
    | none =>
      obtain ⟨⟨l1, self1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨l2, self2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨⟨v, self3⟩, h3, h⟩ := bind_eq_ok h
      have hpost := build_const_leaf hlevels hsubstList hconstant hinv hσ hn h1 h2 h3
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨storage, hstorage, h⟩ := bind_eq_ok h
      obtain ⟨base, hbase, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨decls, hdecls, h⟩ := bind_eq_ok h
        simp only [alloc.sync.Arc.deref, lift] at hdecls
        cases Result.ok_injective hdecls
        obtain ⟨declared, hdeclared, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨tbl, hw, h⟩ := bind_eq_ok h
          exact finish _ _ (Result.ok_injective h).symm (leaf_value_insert hpost hs (pack_val hk) hw)
        · exact finish _ _ (Result.ok_injective h).symm hpost
      · exact finish _ _ (Result.ok_injective h).symm hpost
  | Nat b | Str b =>
    obtain ⟨⟨v, self1⟩, hlit, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hl : (∃ b, W.node e = some (.Nat b)) ∨ (∃ s, W.node e = some (.Str s)) := by
      first | exact Or.inl ⟨b, hn⟩ | exact Or.inr ⟨b, hn⟩
    obtain ⟨⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩, hp⟩ := hliteral _ _ _ _ hlit G Δ hinv hl
    have hpost : NeedsBE.StoreOpPost W names G Δ self v self1 (LeafValue W σ e) := by
      refine ⟨⟨G1, Δ1, hg, hf, hinv1, hx, fun w hw => ?_⟩, hp⟩
      obtain ⟨a, ha, hc, hi, hev⟩ := hq w hw
      exact ⟨a, ha, hc, hi, fun τ _ => hev τ⟩
    obtain ⟨hsem, hfp⟩ := leaf_value_result (env := env) hpost (Or.inr (Or.inr hl))
    exact ⟨hsem, fun n _ _ _ => hfp n⟩
  | _ => simp at h

/-- Leaf evaluation meets its complete contract under the named store obligations. -/
theorem eval_leaf_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hbound : NeedsBE.TermIndexBelowMax W)
    (himport : NeedsBE.ImportLevelSpec W names) (hsubst : NeedsBE.SubstLevelSpec W names)
    (hsort : NeedsBE.SortSpec W names) (hlevels : NeedsBE.ConstLevelsSpec W names)
    (hsubstList : NeedsBE.SubstListSpec W names) (hconstant : NeedsBE.ConstantSpec W names)
    (hliteral : NeedsBE.LiteralSpec W names) :
    Contract.eval_leaf W names (Proof.Core.body fs) := by
  have h := eval_leaf_result W names fs ih hbound himport hsubst hsort hlevels hsubstList hconstant hliteral
  exact ⟨fun self env e out hc G Δ σ hi he hb hu ht => (h self env e out hc G Δ σ hi he hb hu ht).1,
    fun self env e out hc G Δ σ hi he hb hu ht => (h self env e out hc G Δ σ hi he hb hu ht).2⟩

end Kernel.Proof.Nbe
