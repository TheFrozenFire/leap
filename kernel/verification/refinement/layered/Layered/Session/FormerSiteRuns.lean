import Layered.Session.FormerSite
import Layered.Check.GenerateInnerCalls

/-!
# Runs of the cut at the former check

A returned run of the generated calls reaches the former check in their cut: the cut throws the
arguments of the actual call of `check_formers_and_domains`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem FormerCut.run_liftR_bind {α β : Type} {y : Result α} {a : α} (hy : y = .ok a) (f : α → FormerCut β) :
    (liftR y >>= f).run = (f a).run := by
  subst hy
  change ExceptT.run (ExceptT.bind (ExceptT.lift (.ok a)) f) = ExceptT.run (f a)
  simp only [ExceptT.run, ExceptT.bind, ExceptT.lift, ExceptT.mk]
  rw [show (Result.ok a : Result α) = pure a from rfl, map_pure, pure_bind]
  rfl

theorem FormerCut.run_throw {β : Type} (a : FormerArgs) : (throw a : FormerCut β).run = .ok (.error a) := rfl

/-- A returned `generate_inner` reached its former check: the cut throws the arguments of that call. -/
theorem generateInnerCut_reached {input out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {r}
    (run : inductive.generate_inner input inds ctors recnames = .ok (r, out)) :
    ∃ a : FormerArgs, (generateInnerCut input inds ctors).run = .ok (.error a) ∧ a.inds = inds ∧ a.ctors = ctors ∧
      ∃ res, inductive.check_formers_and_domains a.ck inds ctors a.np (alloc.vec.Vec.new U32) = .ok res ∧
        (∀ val, r = .Ok val → ∃ v, res.1 = .Ok v) := by
  unfold inductive.generate_inner at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  obtain ⟨m, hm, run⟩ := bind_eq_ok run
  obtain ⟨names, hn, run⟩ := bind_eq_ok run
  obtain ⟨i1, hi1, run⟩ := bind_eq_ok run
  obtain ⟨ps, hps, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, hpl, run⟩ := bind_eq_ok run
  obtain ⟨⟨ctx, input1⟩, hctx, run⟩ := bind_eq_ok run
  obtain ⟨c, hc, run⟩ := bind_eq_ok run
  obtain ⟨⟨store, input2⟩, hst, run⟩ := bind_eq_ok run
  obtain ⟨⟨t1, d⟩, ht1, run⟩ := bind_eq_ok run
  obtain ⟨c1, hc1, run⟩ := bind_eq_ok run
  obtain ⟨v, hv, run⟩ := bind_eq_ok run
  obtain ⟨ck, hck, run⟩ := bind_eq_ok run
  obtain ⟨⟨res, ck1, params⟩, hfd, run⟩ := bind_eq_ok run
  refine ⟨⟨ck, inds, ctors, i1.params⟩, ?_, rfl, rfl, (res, ck1, params), hfd, ?_⟩
  · unfold generateInnerCut
    rw [FormerCut.run_liftR_bind hi, FormerCut.run_liftR_bind hm, FormerCut.run_liftR_bind hn,
      FormerCut.run_liftR_bind hi1, FormerCut.run_liftR_bind hps, FormerCut.run_liftR_bind hpl,
      FormerCut.run_liftR_bind hctx, FormerCut.run_liftR_bind hc, FormerCut.run_liftR_bind hst,
      FormerCut.run_liftR_bind ht1, FormerCut.run_liftR_bind hc1, FormerCut.run_liftR_bind hv,
      FormerCut.run_liftR_bind hck, FormerCut.run_throw]
  · intro val hr
    subst hr
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases res with
    | Ok v => exact ⟨v, rfl⟩
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1

end Layered.Session
