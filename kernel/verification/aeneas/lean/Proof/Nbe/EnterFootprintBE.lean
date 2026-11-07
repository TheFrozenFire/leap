import Proof.Nbe.EnterBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Environment extension leaves the lazy-local map unchanged. -/
theorem extend_local_ids {self self' : nbe.Engine} {parent value env}
    (h : nbe.Engine.extend self parent value = ok (env, self')) :
    self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.extend at h
  obtain ⟨key, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, t⟩, hp, h⟩ := bind_eq_ok h
  cases p with
  | Found old => cases Result.ok_injective h; rfl
  | Vacant slot =>
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- Lambda-entry loops change only captured environments. -/
theorem enter_lams_loop_local_ids (args : Slice nbe.V) (env1 : nbe.EnvId) (v : nbe.V) :
    ∀ self body i env2 out,
    nbe.Engine.enter_lams_loop args self env1 body i env2 v = ok out →
    out.1.s.local_ids = self.s.local_ids := by
  partial_induct nbe.Engine.enter_lams_loop
  intro loop ih self body i env2 out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨view, hv, hs⟩ := bind_eq_ok hs
    obtain ⟨node, hn, hs⟩ := bind_eq_ok hs
    cases node with
    | Lam d b =>
      obtain ⟨arg, ha, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨env3, self1⟩, hext, hs⟩ := bind_eq_ok hs
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact (ih self1 b i1 env3 out h).trans (extend_local_ids hext)
    | _ => cases Result.ok_injective hs; cases Result.ok_injective h; rfl
  · cases Result.ok_injective hs; cases Result.ok_injective h; rfl

/-- Lambda entry creates no lazy locals. -/
theorem enter_lams_local_ids {args : Slice nbe.V} {self : nbe.Engine} {env body i out}
    (h : nbe.Engine.enter_lams self env body args i = ok out) :
    out.2.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.enter_lams at h
  obtain ⟨arg, ha, h⟩ := bind_eq_ok h
  obtain ⟨⟨env1, self1⟩, hext, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨⟨self2, body2, i2, env2⟩, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (enter_lams_loop_local_ids args env arg self1 body i1 env1 _ hloop).trans (extend_local_ids hext)

/-- Consuming represented arguments preserves the captured environment's common local prefix. -/
theorem EnterArgs.local_prefix {W xs τ body i τ' body' next n}
    (h : EnterArgs W xs τ body i τ' body' next) (hτ : τ.LocalPrefix W n)
    (hxs : ∀ a ∈ xs, a.LocalPrefix W n) : τ'.LocalPrefix W n := by
  induction h with
  | done => exact hτ
  | next hn hi _ ih => exact ih (hτ.push (hxs _ (List.mem_of_getElem? hi)))

end Kernel.Proof.Nbe
