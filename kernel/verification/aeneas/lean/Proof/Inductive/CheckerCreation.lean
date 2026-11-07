import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Engine creation retains the supplied syntax, environment and parameters and starts with an empty local telescope and binder depth. -/
theorem engine_new_shape {terms nodes metadata environment store params unsafe_ partial_ engine}
    (h : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    engine.t = terms ∧ engine.nodes = nodes ∧ engine.meta = metadata ∧
    engine.env = environment ∧ engine.params = params ∧ engine.locals.val = [] ∧
    engine.d = 0#u32 ∧ engine.depth = 0#u32 := by
  unfold nbe.Engine.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Checker creation retains its terms, environment and universe parameters, independently of the new checking scope's identity. -/
theorem checker_new_shape {terms environment store params checker}
    (h : check.Checker.new terms environment store params = ok checker) :
    checker.en.t = terms ∧ checker.en.env = environment ∧ checker.en.params = params ∧
    checker.en.locals.val = [] ∧ checker.en.d = 0#u32 ∧ checker.en.depth = 0#u32 := by
  unfold check.Checker.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨engine, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, _, _, he, hp, hl, hd, hdepth⟩ := engine_new_shape he
  exact ⟨ht, he, hp, hl, hd, hdepth⟩

/-- Taking a value for ownership transfer returns that same value, independently of its initialized replacement. -/
theorem mem_take_original {T : Type} {default : core.default.Default T} {value out}
    (h : core.mem.take default value = ok out) : out.1 = value := by
  unfold core.mem.take at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

end Kernel.Proof.Inductive
