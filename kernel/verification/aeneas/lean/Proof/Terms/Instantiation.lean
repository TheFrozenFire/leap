import Proof.Terms.Reading

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- A nonpolymorphic stored term is returned without consulting the level-instantiation cache. -/
theorem instantiate_levels_nonpolymorphic {t index ps args m}
    (hm : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      t.scope.meta (UScalar.cast .Usize index) = ok m)
    (hp : m.polymorphic = false) :
    term.Terms.instantiate_levels t index ps args = ok (index, t) := by
  simp [term.Terms.instantiate_levels, term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
    lift, hm, hp]

/-- A fixed external local assignment cannot represent universe substitution into a local's annotated type when that type changes. The generated term instantiator correctly leaves the stored `Free` node alone. -/
theorem instantiate_levels_fixed_locals_obstruction {t env locals index var ty ps args m ks us}
    (hi : (arenaData t.scope.nodes)[index.val]? = some (.Free var))
    (hl : locals var = some ty)
    (hm : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      t.scope.meta (UScalar.cast .Usize index) = ok m)
    (hp : m.polymorphic = false)
    (hne : ty.instantiateLevelParams ks us ≠ ty) :
    term.Terms.instantiate_levels t index ps args = ok (index, t) ∧
      ¬ ExprReads t env locals index
        ((ConLeche.Expr.fvar var.val ty).instantiateLevelParams ks us) := by
  refine ⟨instantiate_levels_nonpolymorphic hm hp, ?_⟩
  intro h
  have he := (ExprReads.free hi hl).functional h
  have ht : ty = ty.instantiateLevelParams ks us := by
    simpa [ConLeche.Expr.instantiateLevelParams] using he
  exact hne ht.symm

/-- Substituting the local assignment gives the exact con-leche annotation on a free local. -/
theorem free_instantiated_reading {t env locals index var ty ks us}
    (hi : (arenaData t.scope.nodes)[index.val]? = some (.Free var))
    (hl : locals var = some ty) :
    ExprReads t env (instantiateLocalTypes locals ks us) index
      ((ConLeche.Expr.fvar var.val ty).instantiateLevelParams ks us) := by
  exact .free hi (by simp [instantiateLocalTypes, hl])

/-- The generated universe constructor returns the canonical zero for `max 0 0`. Its structural reading is not the unsimplified con-leche syntax. -/
theorem max_zero_structural_obstruction {names source hints}
    (hz : LevelReads names source 0#u32 .zero) :
    verified_level_store.make_max source hints 0#u32 0#u32 =
        ok (some 0#u32, source, hints) ∧
      ¬ LevelReads names source 0#u32 (.max .zero .zero) := by
  refine ⟨by simp [verified_level_store.make_max], ?_⟩
  intro h
  have := hz.functional h
  contradiction

/-- Structural con-leche substitution retains `max`; the generated level constructor may simplify it. -/
theorem subst_max_zero (nm : ConLeche.Name) :
    ConLeche.Level.subst [nm] [.zero] (.max (.param nm) .zero) = .max .zero .zero := by
  simp [ConLeche.Level.subst, ConLeche.Level.subst.go]

end Kernel.Proof.Terms
