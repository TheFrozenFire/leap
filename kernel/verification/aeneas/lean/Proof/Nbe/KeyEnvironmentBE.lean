import Proof.Nbe.EnvironmentRestrictionBE
import Proof.Nbe.UniverseSyntaxBT
import Proof.Nbe.SubstRootPrimitiveBR
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The stored loose-variable bound detects avoidance at every index of a closed term. -/
theorem Inv.avoids_of_loose_zero {W G Δ names self view e}
    (hi : Inv W G Δ names self) (hv : nbe.Engine.view self = ok view)
    (hl : nbe.View.loose view e = ok 0#u64) (i : Nat) : Avoids W e i := by
  cases Result.ok_injective hv
  unfold nbe.View.loose at hl
  obtain ⟨m, hm, hl⟩ := bind_eq_ok hl
  have hz := Result.ok_injective hl
  obtain ⟨locals, wf, nodes, metas, source, _⟩ := hi.termStore
  have hmeta := view_meta_stored wf.metas metas hm
  have he : e.val < (Spec.arenaData self.t.scope.nodes).length := by
    rw [wf.lengths]
    exact (List.getElem?_eq_some_iff.mp hmeta).1
  obtain ⟨x, hx⟩ := wf.reads e _ (List.getElem?_eq_getElem he)
  have hb : x.bvarBound = 0 :=
    (wf.metadata e x _ hx hmeta).loose.symm.trans (congrArg UScalar.val hz)
  exact hi.avoids_of_bvarBound hx i (by omega)

/-- The substitution root is a valid key for closed syntax. -/
theorem keyEnv_closed {W names self env e out G Δ σ view}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hv : nbe.Engine.view self = ok view) (hl : nbe.View.loose view e = ok 0#u64)
    (call : nbe.Engine.key_env self env e = ok out) :
    EnginePost W names G Δ self out (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ (∀ k, σ.Below k → τ.Below k) ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ) := by
  unfold nbe.Engine.key_env at call
  rw [hv, bind_ok, hl, bind_ok] at call
  simp only [ite_true] at call
  obtain ⟨root, hroot, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨hr, ho⟩ := rootOf_inv hi hv he hroot
  refine ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun key hk => ?_⟩
  cases hk
  refine ⟨.mk σ.subst [], hr, fun _ _ => trivial, ?_, rfl, ?_⟩
  · rw [ho]; exact LocalOrigin.Refines.independent _
  · intro i hm
    exact ((hi.avoids_of_loose_zero hv hl i).not_mentions hm).elim

/-- Root normalization preserves every local-prefix certificate without allocating locals. -/
theorem keyEnv_closed_prefix {W names self env e out G Δ σ view}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hv : nbe.Engine.view self = ok view) (hl : nbe.View.loose view e = ok 0#u64)
    (call : nbe.Engine.key_env self env e = ok out) (n)
    (hp : StorePrefixInv W (Rd.ofEngine names self)) :
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
      ∀ key, out.1 = .Ok key → PrefixEnvReads W n (Rd.ofEngine names out.2) key := by
  unfold nbe.Engine.key_env at call
  rw [hv, bind_ok, hl, bind_ok] at call
  simp only [ite_true] at call
  obtain ⟨root, hroot, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨.refl _ _, hp, fun key hk => by
    cases hk
    exact ⟨.mk σ.subst [], (rootOf_inv hi hv he hroot).1, trivial⟩⟩

/-- A nonsaturated mask preserving its selected source cells preserves term agreement. -/
theorem Inv.agree_of_mask {W G Δ names self view e m σ τ}
    (hi : Inv W G Δ names self) (hv : nbe.Engine.view self = ok view)
    (hm : nbe.View.mask view e = ok m) (hn : m ≠ scope_backend.ALL_VARIABLES)
    (hs : τ.subst = σ.subst)
    (hc : ∀ i, m.val.testBit i = true → τ.cell i = σ.cell i) : Agree W e τ σ :=
  ⟨hs, fun i h => hc i (hi.mentioned_mask_bit hv hm hn h)⟩

/-- An exact memoized restriction cannot introduce a captured value. -/
theorem restricts_of_mask {m : U64} {σ τ : CEnv} (hs : τ.subst = σ.subst)
    (hc : ∀ i, τ.cell i = if m.val.testBit i then σ.cell i else none) :
    τ.Restricts σ := by
  refine ⟨hs, fun i a ha => ?_⟩
  rw [hc] at ha
  split at ha
  · exact ha
  · cases ha

end Kernel.Proof.Nbe
