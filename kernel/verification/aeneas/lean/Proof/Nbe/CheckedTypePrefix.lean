import Proof.Nbe.PrefixContracts
import Proof.Nbe.MemoPrefixTables
import Proof.Nbe.TypingBodies
import Proof.Nbe.GuardBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Recursion guards preserve prefix bounds and memo certificates on success and Rust errors. -/
theorem guarded_value_prefix {W names T}
    (fn : core.ops.function.FnOnce T nbe.Engine
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) (capture : nbe.V → T)
    (safe : ValuePrefixContract W names (fun self v => fn.call_once (capture v) self)) :
    ValuePrefixContract W names (fun self v => nbe.Engine.guarded fn self (capture v)) := by
  intro self v out call G Δ a inv read below usable memos n prefixes bounded
  unfold nbe.Engine.guarded at call
  obtain ⟨depth, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨depth', _, call⟩ := bind_eq_ok call
    obtain ⟨message, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨⟨.refl _ _, prefixes, fun _ he => by cases he⟩, memos⟩
  · obtain ⟨⟨r, en⟩, callback, call⟩ := bind_eq_ok call
    have result := safe { self with depth } v _ callback G Δ a
      (inv.recursionDepth depth) read below usable memos n prefixes bounded
    obtain ⟨depth', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact result

/-- Checked typing replays bounded memo results and records the callback's universal prefix bound. -/
theorem checked_type_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (closure : ValuePrefixContract W names (fun self v =>
      Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once
        fs v self)) :
    ValuePrefixContract W names (Proof.Core.checked_type (Proof.Core.body fs)) := by
  intro self v out h G Δ a hinv ha hb hu memos n hp hap
  dsimp only [Proof.Core.checked_type, Proof.Core.body] at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  obtain ⟨found, hget, h⟩ := bind_eq_ok h
  cases found with
  | some t =>
    cases Result.ok_injective h
    obtain ⟨v', scope, packed, bound⟩ :=
      memos.checked key t (table_getBT hget (hinv.pack_nonemptyBT hkey))
    obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hkey).symm.trans packed)
    exact ⟨⟨.refl _ _, hp, fun _ he => by cases he; exact bound.replay ha hap⟩, memos⟩
  | none =>
    obtain ⟨⟨r, en⟩, hguard, h⟩ := bind_eq_ok h
    have safe := guarded_value_prefix
      { call_once := Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs }
      id closure self v _ hguard G Δ a hinv ha hb hu memos
    obtain ⟨⟨foot, prefixes, bounded⟩, memos1⟩ := safe n hp hap
    have semantic : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
        ValOut a.Below (G.handles.val v) (fun Δ'' T => VTypeD W Δ'' .full a T) Δ' G') := by
      apply guarded_postBT hinv hguard
      intro depth out callback
      exact (ih.checked_type_closure_call_once.exact) _ v out callback G Δ a (hinv.setDepthBT depth) ha hb hu
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := semantic
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨⟨foot, prefixes, fun _ he => by cases he⟩, memos1⟩
    | Ok t =>
      obtain ⟨b, read, within⟩ := bounded t rfl
      obtain ⟨key1, hkey1, h⟩ := bind_eq_ok h
      obtain ⟨checked, hc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have write := checked_store_extendsBT (Rd.ofEngine names en) checked
      have bound : MemoValuePrefix W (Rd.ofEngine names en) v t := by
        refine ⟨a, b, ha.mono hx1, read, fun m within => ?_⟩
        obtain ⟨b', read', bounded'⟩ := (safe m hp within).1.2.2 t rfl
        exact Reads.functional read' read ▸ bounded'
      exact ⟨⟨foot.trans (.of_eq rfl), prefixes.transfer write rfl rfl,
        fun r hr => by cases hr; exact ⟨b, read.mono write, within⟩⟩,
        memos1.insertChecked (pack_val hkey1) bound hc⟩

end Kernel.Proof.Nbe
