import Proof.Nbe.ApplyBE

open Aeneas Aeneas.Std Result Kernel

namespace Kernel.Proof.Nbe

/-- With no term-level locals, the evaluator's cache gate is false for every term. -/
theorem has_free_empty_locals {self : nbe.Engine} {view : nbe.View} (e : U32)
    (hv : nbe.Engine.view self = ok view) (hl : self.locals.val = []) :
    nbe.View.has_free view e = ok false := by
  cases Result.ok_injective hv
  simp [nbe.View.has_free, core.slice.Slice.is_empty, alloc.vec.Vec.deref, hl]

/-- An independent evaluation-cache key cannot hold a lambda whose body mentions a local. -/
theorem CacheOK.eval_lam_free_impossible {W G R} {k : U64} {v env e d lenv body : U32}
    (hc : CacheOK W G R) (hh : HandlesOK W G.handles R)
    (hk : k.val = env.val * 2 ^ 32 + e.val) (hcache : TableHas R.s.eval k v)
    (henv : G.handles.env env = .independent)
    (hslot : R.slotVal v = some (.Lam d lenv body)) (hfree : HasFree W body) : False := by
  obtain ⟨env', e', σ, a, hk', he, ha, hsc, hu, hev⟩ := hc.eval k v hcache
  obtain ⟨rfl, rfl⟩ := pack_inj (hk.symm.trans hk')
  obtain ⟨slot, hs, hval⟩ := Option.map_eq_some_iff.mp hslot
  have hparts := hh.slots v slot hs
  rw [hval] at hparts
  exact hu.ne_independent (hparts.2.2 (Or.inr hfree)) henv

/-- The root environment cannot key a cached lambda with a term-level local in its body. -/
theorem Inv.eval_root_lam_free_impossible {W G Δ names self}
    (hi : Inv W G Δ names self) {k : U64} {v e d lenv body : U32}
    (hk : k.val = nbe.ROOT.val * 2 ^ 32 + e.val)
    (hcache : TableHas self.s.eval k v)
    (hslot : (Rd.ofEngine names self).slotVal v = some (.Lam d lenv body))
    (hfree : HasFree W body) : False :=
  hi.cache.eval_lam_free_impossible hi.handles hk hcache hi.handles.root hslot hfree

end Kernel.Proof.Nbe
