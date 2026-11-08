import Proof.Nbe.QuoteGuard
import Proof.Nbe.CongruentBinder

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Read-back binder entry allocates a rigid variable at the caller's depth, invokes its callback one level deeper, and restores the outer depth. -/
theorem under_quote_contract {W names}
    (fresh : NeedsBC.FreshSpec W names)
    (fn : core.ops.function.FnOnce nbe.V (nbe.Engine × nbe.V)
      (core.result.Result U32 nbe.Failure × nbe.Engine))
    (callback : QuoteBinderContract W names fn.call_once)
    {self dom c out G Δ P D context}
    (call : nbe.Engine.under fn self dom c = ok out)
    (inv : Inv W G Δ names self)
    (hc : ReadsVal (Rd.ofEngine names self) c P)
    (hd : ReadsVal (Rd.ofEngine names self) dom D)
    (bp : P.Below Δ.depth) (bd : D.Below Δ.depth)
    (shape : (∃ d σ b, P = .lam d σ b) ∨ (∃ d σ b, P = .pi d σ b) ∨
      (∃ d σ b, P = .lamType d σ b))
    (uc : G.UsableVal Δ c) (ud : G.UsableVal Δ dom)
    (locals : Spec.LocalContextReads self.t self.env self.locals.val context) :
    QuotePost W names G Δ self out (fun W' Δ' _ _ e => ∃ B expr,
      BinderBody W' {Δ' with depth := Δ'.depth + 1} P (.rigidVar Δ.depth D) B ∧
      Spec.ExprReads out.2.t out.2.env (Spec.localTypes context) e expr ∧
      CodeReadback W' out.2.t out.2.env (Spec.localTypes context)
        {Δ' with depth := Δ'.depth + 1} B expr) := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨x, en1⟩, allocated, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hx⟩ := fresh self self.d dom x en1 allocated G Δ D inv hd
  obtain ⟨rx, ux⟩ := hx x rfl
  have ht : en1.t = self.t := hi1.world.storage.trans inv.world.storage.symm
  have he : en1.env = self.env := hi1.world.environment.trans inv.world.environment.symm
  have hl : en1.locals = self.locals := by
    have vals := hi1.frame.termLocals.symm.trans (hf1.termLocals.trans inv.frame.termLocals)
    generalize en1.locals = left at vals ⊢
    generalize self.locals = right at vals ⊢
    cases left
    cases right
    congr
    simpa only [Slice.eq_iff, alloc.vec.Vec.val] using vals
  obtain ⟨up, incremented, call⟩ := bind_eq_ok call
  have hu : up.val = Δ.depth + 1 := by
    have h := UScalar.add_equiv en1.d 1#u32
    rw [incremented] at h
    simpa only [← hi1.frame.depth, hf1.depth, UScalar.ofNatCore_val_eq] using h.2.1
  let Δup := {Δ1 with depth := up.val}
  have hiup : Inv W G1 Δup names {en1 with d := up} := hi1.withDepth up
  have rx' : ReadsVal (Rd.ofEngine names en1) x (.rigidVar Δ.depth D) := by
    simpa only [← inv.frame.depth] using rx
  obtain ⟨⟨r, en2⟩, invoked, call⟩ := bind_eq_ok call
  obtain ⟨W', wx, storage, wf, si, G2, Δ2, hg2, hf2, hi2, hs2, result⟩ :=
    callback c {en1 with d := up} x _ invoked G1 Δup P Δ.depth D context hiup hu
      (hc.mono hs1) rx' bp bd shape
      (by simpa only [Ghost.UsableVal, Δup, LocalOrigin.allows_depth] using hg1.usableVal hf1 hc uc)
      (ux _ (by simpa only [Δup, LocalOrigin.allows_depth] using hf1.allows ud))
      (by simpa only [ht, he, hl] using locals)
  obtain ⟨down, decremented, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have hd2 : Δ2.depth = up.val := hf2.depth
  have hdown : down.val = Δ.depth := by
    have h := UScalar.sub_equiv en2.d 1#u32
    rw [decremented] at h
    have hdepth : Δ2.depth = en2.d.val := hi2.frame.depth
    have hone : (1#u32 : U32).val = 1 := rfl
    rw [hone] at h
    have hsub : en2.d.val = down.val + 1 := h.2.1
    omega
  let Δout := {Δ2 with depth := down.val}
  have outer : FrameGrows Δ Δout :=
    ⟨hdown, hf2.scope.trans hf1.scope, hf2.context.trans hf1.context,
      ⟨hf2.extends_.params.trans hf1.extends_.params,
        fun i l h => hf2.extends_.locals i l (hf1.extends_.locals i l h)⟩,
      hf2.termLocals.trans hf1.termLocals⟩
  have inner : {Δout with depth := Δout.depth + 1} = Δ2 := by
    dsimp only [Δout]
    have eq : down.val + 1 = Δ2.depth := by omega
    rw [eq]
  refine ⟨W', ?_, ?_, ?_, ?_, G2, Δout, hg1.trans hg2 hs1, outer,
    hi2.withDepth down, hs1.trans hs2, ?_⟩
  · simpa only [ht, he] using wx
  · exact ⟨storage.environment.trans he, by simpa only [ht] using storage.nodes,
      by simpa only [ht] using storage.levels, storage.locals.trans hl⟩
  · intro assignment covers wellFormed
    exact wf assignment (by simpa only [CoversLocals, hl] using covers)
      (by simpa only [ht, he] using wellFormed)
  · intro assignment covers invariant
    exact si assignment (by simpa only [CoversLocals, hl] using covers)
      (by simpa only [ht, he] using invariant)
  · intro e positive
    obtain ⟨B, expr, body, read, quote⟩ := result e positive
    exact ⟨B, expr, inner ▸ body, read, inner ▸ quote⟩

end Kernel.Proof.Nbe
