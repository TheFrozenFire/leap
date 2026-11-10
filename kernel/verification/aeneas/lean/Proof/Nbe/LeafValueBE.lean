import Proof.Nbe.LeafCacheBE
import Proof.Nbe.NeedsBE
import Proof.Nbe.LocalFootprintBE
import Proof.Nbe.MemoBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A cacheable leaf evaluates independently under every environment with the same substitution. -/
def LeafValue (W : World) (σ : CEnv) (e : U32) (_Δ : Ctx) (G : Ghost) (R : Rd) (v : nbe.V) : Prop :=
  ∃ a, ReadsVal R v a ∧ Closed a ∧ G.handles.val v = .independent ∧
    ∀ τ : CEnv, τ.subst = σ.subst → Evidence W G.locals .independent (.eval τ e a)

/-- A nonlocal leaf has no captured term or local-head dependencies. -/
theorem eval_leaf_prefix {W Δ σ e a n} (h : EvalD W Δ σ e a)
    (hl : (∃ j, W.node e = some (.Sort j)) ∨
      (∃ k us, W.node e = some (.Const k us)) ∨
      (∃ b, W.node e = some (.Nat b)) ∨ (∃ s, W.node e = some (.Str s))) :
    a.LocalPrefix W n := by
  rcases hl with ⟨j, hj⟩ | ⟨k, us, hk⟩ | ⟨b, hb⟩ | ⟨s, hs⟩ <;>
    cases h <;> simp_all [CVal.LocalPrefix, CHead.LocalPrefix, CElim.LocalPrefixAll]

/-- An independent leaf result supplies both its judgment and an empty local footprint. -/
theorem leaf_value_result {W names G Δ self env σ e v self'}
    (h : NeedsBE.StoreOpPost W names G Δ self v self' (LeafValue W σ e))
    (hl : (∃ j, W.node e = some (.Sort j)) ∨
      (∃ k us, W.node e = some (.Const k us)) ∨
      (∃ b, W.node e = some (.Nat b)) ∨ (∃ s, W.node e = some (.Str s))) :
    EnginePost W names G Δ self (.Ok v, self')
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
        (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G') ∧
      ∀ n, PrefixPost W names n self (.Ok v, self') := by
  obtain ⟨⟨G', Δ', hg, hf, hinv, hx, hq⟩, hfoot⟩ := h
  obtain ⟨a, ha, hc, hi, hev⟩ := hq v rfl
  refine ⟨⟨G', Δ', hg, hf, hinv, hx, fun w hw => ?_⟩, fun n => ?_⟩
  · cases hw
    exact ⟨a, ha, fun k _ => hc k, by rw [hi]; exact .independent _,
      fun Δ'' hcur _ _ _ => hev σ rfl Δ'' hcur trivial⟩
  · exact ⟨hfoot.mono (Nat.zero_le n), hinv.prefixes, fun w hw => by
      cases hw; exact ⟨a, ha, eval_leaf_prefix (hev σ rfl Δ' hinv.current trivial) hl⟩⟩

/-- Inserting a cacheable leaf preserves its evidence and empty local footprint. -/
theorem leaf_value_insert {W names G Δ self σ e v self' subst} {key : U64} {tbl : table.Table nbe.V}
    (h : NeedsBE.StoreOpPost W names G Δ self v self' (LeafValue W σ e))
    (hs : (Rd.ofEngine names self).SubstReads subst σ.subst)
    (hk : key.val = subst.val * 2 ^ 32 + e.val)
    (hw : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      self'.s.consts key v = ok tbl) :
    NeedsBE.StoreOpPost W names G Δ self v
      { self' with s := { self'.s with consts := tbl } } (LeafValue W σ e) := by
  obtain ⟨⟨G', Δ', hg, hf, hinv, hx, hq⟩, hfoot⟩ := h
  obtain ⟨a, ha, hc, hi, hev⟩ := hq v rfl
  have hx' := StoreExtends.constTable (Rd.ofEngine names self') tbl
  exact ⟨⟨G', Δ', hg, hf, hinv.setConst hw hk (hx.subst hs) ha hc hi hev, hx.trans hx'.issued,
    fun w hw => by cases hw; exact ⟨a, ha.mono hx', hc, hi, hev⟩⟩,
    hfoot.trans (.of_eq rfl)⟩

/-- A bound on the second packed component excludes the empty table sentinel. -/
theorem leaf_pack_ne_empty {a b : U32} {key : U64} (h : table.pack a b = ok key)
    (hb : b.val < U32.max) : key ≠ table.EMPTY := by
  intro he
  have hk := pack_val h
  have hs : table.EMPTY.val = 2 ^ 64 - 1 := by unfold table.EMPTY; rfl
  rw [he, hs] at hk
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha
  have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  rw [hm] at hb
  omega

end Kernel.Proof.Nbe
