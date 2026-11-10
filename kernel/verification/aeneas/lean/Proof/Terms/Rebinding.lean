import Proof.Terms.StoreInvariant

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- Replace the type of each free-local leaf, leaving its identity and the surrounding stored syntax unchanged. -/
def reannotateExpr (types : Nat → ConLeche.Expr) : ConLeche.Expr → ConLeche.Expr
  | .fvar i _ => .fvar i (types i)
  | .app f a => .app (reannotateExpr types f) (reannotateExpr types a)
  | .lam a b => .lam (reannotateExpr types a) (reannotateExpr types b)
  | .forallE a b => .forallE (reannotateExpr types a) (reannotateExpr types b)
  | .letE a v b => .letE (reannotateExpr types a) (reannotateExpr types v) (reannotateExpr types b)
  | .proj n i a => .proj n i (reannotateExpr types a)
  | e => e

private theorem reannotate_lift (types : Nat → ConLeche.Expr) (expr : ConLeche.Expr) (amount cutoff) :
    reannotateExpr types (expr.liftLooseBVars amount cutoff) =
      (reannotateExpr types expr).liftLooseBVars amount cutoff := by
  induction expr generalizing cutoff <;> simp_all [reannotateExpr, ConLeche.Expr.liftLooseBVars]
  split <;> rfl

private theorem reannotate_subst (types : Nat → ConLeche.Expr) (expr value : ConLeche.Expr) (depth) :
    reannotateExpr types (expr.instantiate1Lift value depth) =
      (reannotateExpr types expr).instantiate1Lift (reannotateExpr types value) depth := by
  induction expr generalizing depth <;> simp_all [reannotateExpr, ConLeche.Expr.instantiate1Lift]
  repeat' split
  all_goals simp [reannotateExpr, reannotate_lift]

private theorem reannotate_abstract (types : Nat → ConLeche.Expr) (expr : ConLeche.Expr) (index depth) :
    reannotateExpr types (expr.abstract1 index depth) =
      (reannotateExpr types expr).abstract1 index depth := by
  induction expr generalizing depth <;> simp_all [reannotateExpr, ConLeche.Expr.abstract1]
  split <;> rfl

private theorem reannotate_many (types : Nat → ConLeche.Expr) (expr : ConLeche.Expr) (values depth) :
    reannotateExpr types (instantiateMany values depth expr) =
      instantiateMany (values.map (reannotateExpr types)) depth (reannotateExpr types expr) := by
  induction expr generalizing depth <;> simp_all [reannotateExpr, instantiateMany]
  repeat' split
  all_goals simp_all [reannotateExpr, reannotate_lift]

/-- Arena readings change only their free-local annotations under a reassignment. -/
theorem exprReads_reannotate {t env before after types e expr}
    (read : ExprReads t env before e expr)
    (assigned : ∀ i ty, before i = some ty → after i = some (types i.val)) :
    ExprReads t env after e (reannotateExpr types expr) := by
  induction read with
  | bound node => exact .bound node
  | free node type => exact .free node (assigned _ _ type)
  | sort node level => exact .sort node level
  | const node named levels => exact .const node named levels
  | app node _ _ ihf iha => exact .app node ihf iha
  | lam node _ _ ihd ihb => exact .lam node ihd ihb
  | pi node _ _ ihd ihb => exact .pi node ihd ihb
  | letE node _ _ _ ihd ihv ihb => exact .letE node ihd ihv ihb
  | proj node named _ ih => exact .proj node named ih
  | nat node value => exact .nat node value
  | str node => exact .str node

private theorem reannotate_metadata (types : Nat → ConLeche.Expr) (expr : ConLeche.Expr) :
    (reannotateExpr types expr).bvarBound = expr.bvarBound ∧
    storedMask (reannotateExpr types expr) = storedMask expr ∧
    (reannotateExpr types expr).fvarRange = expr.fvarRange ∧
    storedHasLevelParam (reannotateExpr types expr) = storedHasLevelParam expr := by
  induction expr <;> simp_all [reannotateExpr, ConLeche.Expr.bvarBound, storedMask,
    ConLeche.Expr.fvarRange, storedHasLevelParam]

/-- All syntax metadata is independent of free-local type annotations. -/
theorem MetaReads.reannotate {metadata expr} (read : MetaReads metadata expr) (types) :
    MetaReads metadata (reannotateExpr types expr) := by
  obtain ⟨loose, mask, free, polymorphic⟩ := reannotate_metadata types expr
  exact ⟨loose.symm ▸ read.loose, mask.symm ▸ read.mask, free.symm ▸ read.free,
    polymorphic.symm ▸ read.polymorphic⟩

/-- A reassignment of free-local annotations preserves the complete syntax invariant. -/
theorem TermsWF.reannotate {t env before after} {types : Nat → ConLeche.Expr} (valid : TermsWF t env before)
    (assigned : ∀ i ty, before i = some ty → after i = some (types i.val)) :
    TermsWF t env after := by
  refine ⟨valid.levels, valid.lengths, valid.earlier, ?_, ?_, valid.nodes, valid.metas⟩
  · intro i node stored
    obtain ⟨expr, read⟩ := valid.reads i node stored
    exact ⟨_, exprReads_reannotate read assigned⟩
  · intro i expr metadata read stored
    obtain ⟨node, slot, _⟩ := exprReads_node read
    obtain ⟨original, reading⟩ := valid.reads i node slot
    have equal := (exprReads_reannotate reading assigned).functional read
    rw [← equal]
    exact (valid.metadata i original metadata reading stored).reannotate types


/-- Scope-cache readings depend on local identities and syntax, while their annotations follow the ambient assignment. -/
theorem ScopeCachesWF.reannotate {t env before after} {types : Nat → ConLeche.Expr}
    (valid : ScopeCachesWF t env before)
    (assigned : ∀ i ty, before i = some ty → after i = some (types i.val)) :
    ScopeCachesWF t env after := by
  refine ⟨valid.subst.imp ?_, valid.abstract.imp ?_, ?_⟩
  · intro key result entry
    obtain ⟨expr, value, read, valueRead, output⟩ := entry
    refine ⟨reannotateExpr types expr, reannotateExpr types value,
      exprReads_reannotate read assigned, exprReads_reannotate valueRead assigned, ?_⟩
    rw [← reannotate_subst]
    exact exprReads_reannotate output assigned
  · intro key result entry
    obtain ⟨expr, index, type, read, target, output⟩ := entry
    refine ⟨reannotateExpr types expr, index, types index.val,
      exprReads_reannotate read assigned, exprReads_reannotate target assigned, ?_⟩
    rw [← reannotate_abstract]
    exact exprReads_reannotate output assigned
  · obtain ⟨values, readings, memo⟩ := valid.block
    refine ⟨values.map (reannotateExpr types), ?_, memo.imp ?_⟩
    · have mapRead : ∀ {ids values}, List.Forall₂ (ExprReads t env before) ids values →
          List.Forall₂ (ExprReads t env after) ids (values.map (reannotateExpr types)) := by
        intro ids values readings
        induction readings with
        | nil => exact .nil
        | cons head tail ih => exact .cons (exprReads_reannotate head assigned) ih
      exact mapRead readings
    · intro key result entry
      obtain ⟨zero, expr, read, output⟩ := entry
      refine ⟨zero, reannotateExpr types expr, exprReads_reannotate read assigned, ?_⟩
      rw [← reannotate_many]
      exact exprReads_reannotate output assigned

private theorem reannotate_closed (types : Nat → ConLeche.Expr) {expr : ConLeche.Expr}
    (closed : expr.hasFvar = false) : reannotateExpr types expr = expr := by
  induction expr <;> simp_all [reannotateExpr, ConLeche.Expr.hasFvar]

private theorem evalLevels_hasFvar (valuation) (expr : ConLeche.Expr) :
    (evalLevels valuation expr).hasFvar = expr.hasFvar := by
  induction expr <;> simp_all [evalLevels, ConLeche.Expr.hasFvar]

private theorem instantiateLevelParams_hasFvar (params levels) (expr : ConLeche.Expr) :
    (expr.instantiateLevelParams params levels).hasFvar = expr.hasFvar := by
  induction expr <;> simp_all [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.hasFvar]

/-- Universe-instance cache entries are local-free, so reassignment preserves their exact readings. -/
theorem InstanceCacheWF.reannotate {t env before after} {types : Nat → ConLeche.Expr}
    (valid : InstanceCacheWF t env before)
    (assigned : ∀ i ty, before i = some ty → after i = some (types i.val)) :
    InstanceCacheWF t env after := by
  obtain ⟨params, levels, paramsRead, levelsRead, memo⟩ := valid
  refine ⟨params, levels, paramsRead, levelsRead, ?_⟩
  intro key result found
  obtain ⟨expr, read, closed, output, outputRead, equivalent⟩ := memo key result found
  have outputClosed : output.hasFvar = false := by
    have equal := congrArg ConLeche.Expr.hasFvar (equivalent (fun _ => 0))
    simpa only [evalLevels_hasFvar, instantiateLevelParams_hasFvar, closed] using equal
  refine ⟨expr, ?_, closed, output, ?_, equivalent⟩
  · simpa only [reannotate_closed types closed] using exprReads_reannotate read assigned
  · simpa only [reannotate_closed types outputClosed] using exprReads_reannotate outputRead assigned

/-- Reassigning all free-local annotations preserves syntax, canonical free names and every persistent scope and universe cache. -/
theorem StoreInvariant.reannotate {t env before after} {types : Nat → ConLeche.Expr}
    (valid : StoreInvariant t env before)
    (assigned : ∀ i ty, before i = some ty → after i = some (types i.val)) :
    StoreInvariant t env after :=
  ⟨valid.terms.reannotate assigned, valid.scopes.reannotate assigned, valid.frees,
    valid.instances.reannotate assigned⟩

/-- Every total target assignment preserves the full term-store invariant, independently of the assigned types. Active-input meanings require their own agreement with the checking telescope. -/
theorem StoreInvariant.rebind {t env before after} (valid : StoreInvariant t env before)
    (total : ∀ i, ∃ type, after i = some type) : StoreInvariant t env after := by
  classical
  let types : Nat → ConLeche.Expr := fun index =>
    if bound : index ≤ UScalar.cMax .U32 then (total (U32.ofNat index bound)).choose else .sort .zero
  apply valid.reannotate (types := types)
  intro index type _
  have bound : index.val ≤ UScalar.cMax .U32 := by scalar_tac
  have same : U32.ofNat index.val bound = index := UScalar.eq_of_val_eq rfl
  simpa only [types, dite_eq_left bound, same] using (total index).choose_spec

end Kernel.Proof.Terms
