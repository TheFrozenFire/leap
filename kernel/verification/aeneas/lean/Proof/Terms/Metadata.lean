import Proof.Terms.Interning
import Proof.Terms.Indices

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The saturated union used for loose-variable masks. -/
def joinMask (a b : BitVec 64) : BitVec 64 :=
  if a = -1 ∨ b = -1 then -1 else a ||| b

/-- Moving a mask out of one binder retains the saturated sentinel. -/
def underMask (a : BitVec 64) : BitVec 64 := if a = -1 then a else a >>> 1

/-- The exact conservative mask of the stored syntax; free-local annotations are opaque. -/
def storedMask : ConLeche.Expr → BitVec 64
  | .bvar i => if i < 64 then 1#64 <<< i else -1
  | .app a b => joinMask (storedMask a) (storedMask b)
  | .lam a b | .forallE a b => joinMask (storedMask a) (underMask (storedMask b))
  | .letE a v b => joinMask (joinMask (storedMask a) (storedMask v)) (underMask (storedMask b))
  | .proj _ _ a => storedMask a
  | _ => 0

/-- Every metadata field agrees with the expression reading, including the saturated mask convention. -/
structure MetaReads (m : scope_backend.Meta) (x : ConLeche.Expr) : Prop where
  loose : m.loose.val = x.bvarBound
  mask : m.mask.bv = storedMask x
  free : m.free.val = x.fvarRange
  polymorphic : m.polymorphic = storedHasLevelParam x

/-- Stored metadata is correct for every reading of its corresponding node. -/
def MetadataWF (t : term.Terms) (env : env.Environment) (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∀ i x m, ExprReads t env locals i x →
    (arenaData t.scope.meta)[i.val]? = some m → MetaReads m x

/-- Metadata indexing retrieves the record justified by the store invariant. -/
theorem MetadataWF.index {t env locals i x m} (hw : MetadataWF t env locals)
    (hr : ExprReads t env locals i x)
    (hm : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      t.scope.meta (UScalar.cast .Usize i) = ok m) : MetaReads m x :=
  hw i x m hr (by simpa using node_index hm)

/-- The closure used by metadata construction reads the child's metadata. -/
theorem MetadataWF.child {t env locals i x m} (hw : MetadataWF t env locals)
    (hr : ExprReads t env locals i x)
    (hm : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call
      t.scope i = ok m) : MetaReads m x := by
  apply hw.index hr
  simpa only [scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call,
    lift, bind_ok] using hm

@[simp] theorem all_variables_bv : scope_backend.ALL_VARIABLES.bv = (-1 : BitVec 64) := by
  simp [scope_backend.ALL_VARIABLES, core.num.U64.MAX, U64.rMax, U64.numBits]

/-- The executable mask union implements the saturated bit-vector union. -/
theorem union_spec {a b result}
    (h : scope_backend.union a b = ok result) : result.bv = joinMask a.bv b.bv := by
  unfold scope_backend.union at h
  split at h
  · next he => subst a; cases Result.ok_injective h; simp [joinMask]
  · next ha =>
    split at h
    · next he => subst b; cases Result.ok_injective h; simp [joinMask]
    · next hb =>
      cases Result.ok_injective h
      have ha' : a.bv ≠ -1 := fun he => ha (U64.bv_eq_imp_eq _ _ (he.trans all_variables_bv.symm))
      have hb' : b.bv ≠ -1 := fun he => hb (U64.bv_eq_imp_eq _ _ (he.trans all_variables_bv.symm))
      exact (ite_eq_right (not_or_intro ha' hb')).symm

/-- The executable binder shift implements the saturated mask convention. -/
theorem under_spec {a result}
    (h : scope_backend.under a = ok result) : result.bv = underMask a.bv := by
  unfold scope_backend.under at h
  split at h
  · next he => subst a; cases Result.ok_injective h; simp [underMask]
  · next ha =>
    have ha' : a.bv ≠ -1 := fun he => ha (U64.bv_eq_imp_eq _ _ (he.trans all_variables_bv.symm))
    have hs := U64.ShiftRight_IScalar_spec a 1#i32 (by decide) (by decide)
    rw [h, WP.spec_ok] at hs
    simpa only [underMask, ite_eq_right ha', show (1#i32 : I32).toNat = 1 from rfl] using hs.2

/-- Metadata construction implements the expression's ranges, mask, and parameter flag. The leaf flag is supplied by the universe-parameter scan. -/
theorem meta_of_spec {t env locals node x leaf m}
    (hw : MetadataWF t env locals) (hr : NodeReads t env locals node x)
    (hleaf : match node with
      | .Sort _ | .Const _ _ => leaf = storedHasLevelParam x
      | _ => True)
    (h : scope_backend.Storage.meta_of t.scope node leaf = ok (some m)) : MetaReads m x := by
  cases hr with
  | @bound index =>
    simp only [scope_backend.Storage.meta_of, lift, bind_ok, Aeneas.Std.bind_assoc_eq] at h
    obtain ⟨choice, hc, h⟩ := bind_eq_ok h
    obtain ⟨loose, hl, hc⟩ := bind_eq_ok hc
    have hv := variable_bound_spec hl
    split at hc
    · next hlt =>
      obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      simp only [bind_ok] at h
      cases Option.some.inj (Result.ok_injective h)
      have hs := U64.ShiftLeft_spec 1#u64 index (by scalar_tac)
      change ((1#u64 : U64) <<< index) = ok mask at hm
      rw [hm, WP.spec_ok] at hs
      exact ⟨hv, by simpa [storedMask, show index.val < 64 by scalar_tac] using hs.2, rfl, rfl⟩
    · next hge =>
      cases Result.ok_injective hc
      simp only [bind_ok] at h
      cases Option.some.inj (Result.ok_injective h)
      exact ⟨hv, by simp [storedMask, show ¬ index.val < 64 by scalar_tac], rfl, rfl⟩
  | @free index ty hl =>
    simp only [scope_backend.Storage.meta_of, lift, bind_ok, Aeneas.Std.bind_assoc_eq] at h
    split at h
    · next value he =>
      simp only [bind_ok] at h
      cases Option.some.inj (Result.ok_injective h)
      have hs := U32.checked_add_bv_spec index 1#u32
      rw [he] at hs
      exact ⟨rfl, rfl, hs.2.1, rfl⟩
    · simp at h
  | app ha hb =>
    simp only [scope_backend.Storage.meta_of, lift, bind_ok, Aeneas.Std.bind_assoc_eq] at h
    obtain ⟨choice, hc, h⟩ := bind_eq_ok h
    obtain ⟨a, ha', hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb', hc⟩ := bind_eq_ok hc
    obtain ⟨loose, hl, hc⟩ := bind_eq_ok hc
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    obtain ⟨free, hf, hc⟩ := bind_eq_ok hc
    have hA := hw.child ha ha'
    have hB := hw.child hb hb'
    cases hp : a.polymorphic <;> simp only [hp, ↓reduceIte, bind_ok] at hc
    all_goals
      cases Result.ok_injective hc
      simp only at h
      cases Option.some.inj (Result.ok_injective h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [ConLeche.Expr.bvarBound, hA.loose, hB.loose] using scope_join_spec hl
      · simpa [storedMask, hA.mask, hB.mask] using union_spec hm
      · simpa [ConLeche.Expr.fvarRange, hA.free, hB.free] using max_free_spec hf
      · simp [storedHasLevelParam, ← hA.polymorphic, ← hB.polymorphic, hp]
  | lam ha hb | pi ha hb =>
    simp only [scope_backend.Storage.meta_of, lift, bind_ok, Aeneas.Std.bind_assoc_eq] at h
    obtain ⟨a, ha', h⟩ := bind_eq_ok h
    obtain ⟨b, hb', h⟩ := bind_eq_ok h
    obtain ⟨loose, hl, h⟩ := bind_eq_ok h
    obtain ⟨under, hu, h⟩ := bind_eq_ok h
    obtain ⟨mask, hm, h⟩ := bind_eq_ok h
    obtain ⟨free, hf, h⟩ := bind_eq_ok h
    have hA := hw.child ha ha'
    have hB := hw.child hb hb'
    cases hp : a.polymorphic <;> simp only [hp, ↓reduceIte, bind_ok] at h
    all_goals
      cases Option.some.inj (Result.ok_injective h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [ConLeche.Expr.bvarBound, hA.loose, hB.loose] using binder_bound_spec hl
      · simpa [storedMask, hA.mask, under_spec hu, hB.mask] using union_spec hm
      · simpa [ConLeche.Expr.fvarRange, hA.free, hB.free] using max_free_spec hf
      · simp [storedHasLevelParam, ← hA.polymorphic, ← hB.polymorphic, hp]
  | letE ha hv hb =>
    simp only [scope_backend.Storage.meta_of, lift, bind_ok, Aeneas.Std.bind_assoc_eq] at h
    obtain ⟨choice, hc, h⟩ := bind_eq_ok h
    obtain ⟨a, ha', hc⟩ := bind_eq_ok hc
    obtain ⟨v, hv', hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb', hc⟩ := bind_eq_ok hc
    obtain ⟨loose, hl, hc⟩ := bind_eq_ok hc
    obtain ⟨avmask, hav, hc⟩ := bind_eq_ok hc
    obtain ⟨under, hu, hc⟩ := bind_eq_ok hc
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    obtain ⟨vbfree, hvb, hc⟩ := bind_eq_ok hc
    obtain ⟨free, hf, hc⟩ := bind_eq_ok hc
    have hA := hw.child ha ha'
    have hV := hw.child hv hv'
    have hB := hw.child hb hb'
    cases hp : a.polymorphic <;> cases hq : v.polymorphic <;>
      simp only [hp, hq, ↓reduceIte, bind_ok] at hc
    all_goals
      cases Result.ok_injective hc
      simp only at h
      cases Option.some.inj (Result.ok_injective h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [ConLeche.Expr.bvarBound, hA.loose, hV.loose, hB.loose] using let_bound_spec hl
      · simpa [storedMask, union_spec hav, under_spec hu, hA.mask, hV.mask, hB.mask] using union_spec hm
      · simpa [ConLeche.Expr.fvarRange, max_free_spec hvb, hA.free, hV.free, hB.free, Nat.max_assoc] using max_free_spec hf
      · simp [storedHasLevelParam, ← hA.polymorphic, ← hV.polymorphic, ← hB.polymorphic, hp, hq]
  | proj hn ha =>
    simp only [scope_backend.Storage.meta_of, bind_ok] at h
    obtain ⟨choice, hc, h⟩ := bind_eq_ok h
    obtain ⟨m', hm, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    simp only at h
    cases Option.some.inj (Result.ok_injective h)
    have hc := hw.child ha hm
    exact ⟨hc.loose, hc.mask, hc.free, hc.polymorphic⟩
  | sort hu | const hn hus | nat hn | str =>
    simp only [scope_backend.Storage.meta_of, scope_backend.Meta.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default, core.default.DefaultU64.default,
      core.default.DefaultU32.default, lift, bind_ok] at h
    cases Option.some.inj (Result.ok_injective h)
    refine ⟨rfl, rfl, rfl, ?_⟩
    first | exact hleaf | rfl

/-- Closedness and free-local absence queries are consequences of the stored record. -/
theorem MetaReads.closed {m x} (h : MetaReads m x) :
    (m.loose.val = 0 ↔ x.looseBVarsBounded 0 = true) ∧
      (m.free.val = 0 ↔ x.hasFvar = false) := by
  rw [h.loose, h.free, ConLeche.Expr.looseBVarsBounded_iff,
    ConLeche.Expr.hasFvar_eq_false_iff]
  omega

end Kernel.Proof.Terms
