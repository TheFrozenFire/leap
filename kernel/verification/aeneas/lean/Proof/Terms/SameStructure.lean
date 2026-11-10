import Proof.Terms.Interning

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A positive structural comparison preserves the exact mathematical syntax,
including constants, universe arguments and literal contents. -/
theorem structural_same_reads {t : term.Terms} {environment locals}
    (storage : ArenaWF t.scope.nodes) :
    ∀ a b x, ExprReads t environment locals b x →
      verified_structural.same t.scope.nodes a b = ok true →
      ExprReads t environment locals a x := by
  partial_induct verified_structural.same
  intro rec ih a b x reading h
  dsimp only at h
  split at h
  · next eq => subst b; exact reading
  · simp only [lift, bind_ok] at h
    obtain ⟨left, hl, h⟩ := bind_eq_ok h
    obtain ⟨right, hr, h⟩ := bind_eq_ok h
    have hl : (arenaData t.scope.nodes)[a.val]? = some left := by
      simpa using node_index hl storage
    have hr : (arenaData t.scope.nodes)[b.val]? = some right := by
      simpa using node_index hr storage
    obtain ⟨stored, hs, source⟩ := exprReads_node reading
    have eq := Option.some.inj (hr.symm.trans hs)
    subst right
    cases source <;> cases left <;> dsimp! only at h
    all_goals try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
    all_goals try
      obtain ⟨flag, compared, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact (same_node_reads_left (by constructor <;> assumption) compared).at hl
    case app.App =>
      obtain ⟨flag, first, h⟩ := bind_eq_ok h
      cases flag <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte] at h
      exact .app hl (ih _ _ _ (by assumption) first) (ih _ _ _ (by assumption) h)
    case lam.Lam =>
      obtain ⟨flag, first, h⟩ := bind_eq_ok h
      cases flag <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte] at h
      exact .lam hl (ih _ _ _ (by assumption) first) (ih _ _ _ (by assumption) h)
    case pi.Pi =>
      obtain ⟨flag, first, h⟩ := bind_eq_ok h
      cases flag <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte] at h
      exact .pi hl (ih _ _ _ (by assumption) first) (ih _ _ _ (by assumption) h)
    case letE.Let =>
      obtain ⟨flag, first, h⟩ := bind_eq_ok h
      cases flag <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc, bind_ok] at h
      obtain ⟨flag, second, h⟩ := bind_eq_ok h
      cases flag <;> simp only [Result.ok.injEq, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc, bind_ok] at h
      obtain ⟨flag, third, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact .letE hl (ih _ _ _ (by assumption) first)
        (ih _ _ _ (by assumption) second) (ih _ _ _ (by assumption) third)
    case proj.Proj =>
      simp only [core.cmp.impls.PartialEqU32.eq, lift, bind_ok] at h
      repeat' (split at h <;> simp_all only [Result.ok.injEq, decide_eq_true_eq, reduceCtorEq,
        Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc, bind_ok])
      all_goals
        obtain ⟨flag, compared, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        subst_vars
        exact .proj hl (by assumption) (ih _ _ _ (by assumption) compared)

/-- The public syntactic signature check transports exact expression readings. -/
theorem same_structure_reads {t : term.Terms} {environment locals a b x}
    (storage : ArenaWF t.scope.nodes)
    (reading : ExprReads t environment locals b x)
    (compared : term.Terms.same_structure t a b = ok true) :
    ExprReads t environment locals a x := by
  simp only [term.Terms.same_structure, term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
    bind_ok] at compared
  exact structural_same_reads storage a b x reading compared

end Kernel.Proof.Terms
