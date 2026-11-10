import Proof.Nbe.InferCachedMainBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A constant's inferred type follows its evaluated declaration type and
exactly the safety and universe-support checks of its requested grade. -/
theorem inferConstFromTypeBT {W Δ g σ e n tus ls T}
    (hn : W.node e = some (.Const n tus)) (ha : W.args tus = some ls)
    (ht : Derives W Δ (.constType n (ls.map (·.under σ)) T))
    (hc : g = .full → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ ls.map (·.under σ), Δ.Allows u) :
    InferD W Δ g σ e T := by
  cases ht with
  | constType hd har he =>
    apply Derives.inferConst hn ha (c := .Opaque)
    apply Derives.headConst hd har
    · intro hg
      obtain ⟨d, hd', hs, hu⟩ := hc hg
      rw [hd] at hd'
      cases hd'
      exact ⟨hs, hu⟩
    · exact .constType hd har he

/-- A successful constant check is retained in every frame of the call's scope. -/
theorem inferConstAtBT {W G Δ σ e n tus ls T check}
    (hn : W.node e = some (.Const n tus)) (ha : W.args tus = some ls)
    (ht : Evidence W G.locals .independent (.constType n (ls.map (·.under σ)) T))
    (hc : check = true → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ ls.map (·.under σ), Δ.Allows u) :
    AtOrigin G .independent Δ fun Δ'' => InferD W Δ'' (if check then .full else .io) σ e T := by
  intro Δ'' hcur ho hp hs
  apply inferConstFromTypeBT hn ha (ht Δ'' hcur trivial)
  intro hg
  have hcheck : check = true := by cases check <;> simp_all
  obtain ⟨d, hd, hsafe, hu⟩ := hc hcheck
  exact ⟨d, hd, hsafe, fun u hm => by simpa only [Ctx.Allows, hp] using hu u hm⟩

/-- The complete evidence for one entry in the constant-inference cache. -/
def ConstInferFactBT (W : World) (G : Ghost) (R : Rd)
    (subst e : Std.U32) (t : nbe.V) (l : nbe.List) (stamp : Std.U32) : Prop :=
  ∃ n tus ls f T, R.SubstReads subst f ∧ W.node e = some (.Const n tus) ∧ W.args tus = some ls ∧
    R.LvlsReads l (ls.map fun u φ => u (f φ)) ∧ ReadsVal R t T ∧ Closed T ∧
    G.handles.val t = .independent ∧ Evidence W G.locals .independent (.constType n (ls.map fun u φ => u (f φ)) T) ∧
    ∀ σ : CEnv, σ.subst = f → InferEvidence W G .independent stamp.val σ e T

/-- Inserting constant-inference evidence preserves all engine invariants. -/
theorem Inv.insertConstInferBT {W names G Δ self subst e key t l stamp tab}
    (hi : Inv W G Δ names self) (hp : table.pack subst e = ok key)
    (hf : ConstInferFactBT W G (Rd.ofEngine names self) subst e t l stamp)
    (h : table.Table.insert (BuiltinCopy (nbe.V × nbe.List × Std.U32))
      (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      self.s.const_infer key (t, l, stamp) = ok tab) :
    Inv W G Δ names { self with s := { self.s with const_infer := tab } } := by
  apply hi.setConstInferBT tab (hi.clearable.constInfer.insert h)
  intro k' t' l' stamp' hk
  rcases table_insertBT h hk with ⟨rfl, heq⟩ | hold
  · cases heq
    obtain ⟨n, tus, ls, f, T, hsubst, hn, ha, hl, ht, hsc, ho, hct, hev⟩ := hf
    exact ⟨subst, e, n, tus, ls, f, T, pack_val hp, hsubst, hn, ha, hl, ht, hsc, ho, hct, hev⟩
  · exact hi.cache.constInfer _ _ _ _ hold

/-- A newly checked constant type supplies all substitutions sharing the cache key. -/
theorem constInferFactBT {W names G Δ self subst e n tus ls f T t l check}
    (hi : Inv W G Δ names self) (hsubst : (Rd.ofEngine names self).SubstReads subst f)
    (hn : W.node e = some (.Const n tus)) (ha : W.args tus = some ls)
    (hl : (Rd.ofEngine names self).LvlsReads l (ls.map fun u φ => u (f φ)))
    (ht : ReadsVal (Rd.ofEngine names self) t T) (hsc : Closed T) (ho : G.handles.val t = .independent)
    (hct : Evidence W G.locals .independent (.constType n (ls.map fun u φ => u (f φ)) T))
    (hc : check = true → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ ls.map (fun u φ => u (f φ)), Δ.Allows u) :
    ConstInferFactBT W G (Rd.ofEngine names self) subst e t l (if check then self.scope else 0#u32) := by
  refine ⟨n, tus, ls, f, T, hsubst, hn, ha, hl, ht, hsc, ho, hct, fun σ hσ => ?_⟩
  have hm : ls.map (·.under σ) = ls.map (fun u φ => u (f φ)) := by
    unfold Lvl.under
    rw [hσ]
  have hct' : Evidence W G.locals .independent (.constType n (ls.map (·.under σ)) T) := by
    rw [hm]; exact hct
  have hc' : check = true → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ ls.map (·.under σ), Δ.Allows u := by
    rw [hm]; exact hc
  apply inferEvidence_atOriginBT hi (show (check = false → (if check then self.scope else 0#u32) = 0#u32) ∧
    (check = true → (if check then self.scope else 0#u32) = self.scope ∨
      (if check then self.scope else 0#u32) = nbe.ANY_SCOPE ∧ InferScopeFreeBT W e) from
      ⟨fun h => by simp [h], fun h => Or.inl (by simp [h])⟩)
  exact inferConstAtBT hn ha hct' hc'

end Kernel.Proof.Nbe
