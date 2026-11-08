import Proof.Nbe.FootprintBE
import Proof.Nbe.MemoBE
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Memo hits preserve the key prefix; guarded misses record prefix-preserving results. -/
theorem eval_memo_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hmeta : NeedsBE.FreeMetadataSpec W names) (hkey : NeedsBE.KeyEnvSpec W names)
    (hkeyp : NeedsBE.KeyEnvPrefixSpec W names) :
    EvalFootprintContract W names (Proof.Core.eval_memo (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv hσ hb hu hterms n hp ht hσp
  dsimp only [Proof.Core.eval_memo, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨free, hfree, h⟩ := bind_eq_ok h
  split at h
  · exact guarded_eval_footprint
      { call_once := Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
      (fun env e => (env, e)) ih.eval_memo_closure_call_once_footprint self env e out h
        G Δ σ hinv hσ hb hu hterms n hp ht hσp
  · obtain ⟨⟨r, self1⟩, hkcall, h⟩ := bind_eq_ok h
    obtain ⟨hfp1, hp1, hpr1⟩ := hkeyp self env e _ hkcall G Δ σ hinv hσ hb hu n hp hσp
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ := hkey self env e _ hkcall G Δ σ hinv hσ hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨hfp1, hp1, fun _ h => by cases h⟩
    | Ok keyenv =>
      obtain ⟨τ, hτ, hscτ, huτ, hagree⟩ := hq1 keyenv rfl
      have hbound : keyenv.val < U32.max := by
        have := hinv1.store.bounds.env_lt hτ
        omega
      obtain ⟨τp, hτp, hτpre⟩ := hpr1 keyenv rfl
      have hτeq := Reads.functional hτp hτ
      subst τp
      have huτ1 : G1.UsableEnv Δ1 keyenv := huτ _ (hf1.allows hu)
      obtain ⟨key, hpack, h⟩ := bind_eq_ok h
      obtain ⟨hit, hget, h⟩ := bind_eq_ok h
      cases hit with
      | some val =>
        cases Result.ok_injective h
        obtain ⟨env', e', τ', a, hk', hτ', ha, hpv⟩ :=
          hp1.eval key val (table_get_has (pack_ne_empty hpack hbound) hget)
        obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hpack).symm.trans hk')
        have hτeq := Reads.functional hτ' hτ
        subst τ'
        exact ⟨hfp1, hp1, fun v hv => by cases hv; exact ⟨a, ha, hpv n ht hτpre⟩⟩
      | none =>
        obtain ⟨⟨r2, self2⟩, hguard, h⟩ := bind_eq_ok h
        have hb1 : τ.Below Δ1.depth := by rw [hf1.depth]; exact hscτ _ hb
        have ht1 : TermScoped W Δ1.termLocals.length e := by rw [hf1.termLocals]; exact hterms
        have hguardp := guarded_eval_footprint
          { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
          (fun env e => (env, e)) ih.eval_memo_closure_1_call_once_footprint
          self1 keyenv e _ hguard G1 Δ1 τ hinv1 hτ hb1 huτ1 ht1
        obtain ⟨hfp2, hp2, hpr2⟩ := hguardp n hp1 ht hτpre
        cases r2 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨hfp1.trans hfp2, hp2, fun _ h => by cases h⟩
        | Ok val =>
          obtain ⟨a, ha, hap⟩ := hpr2 val rfl
          obtain ⟨table, hwrite, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
            guarded_eval_contract
              { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
              (fun env e => (env, e)) ih.eval_memo_closure_1_call_once self1 keyenv e _ hguard
              G1 Δ1 τ hinv1 hτ hb1 huτ1 ht1
          have hpres : ∀ m, TermScoped W m e → τ.LocalPrefix W m → a.LocalPrefix W m := by
            intro m hm hτm
            obtain ⟨b, hb, hbp⟩ := (hguardp m hp1 hm hτm).2.2 val rfl
            exact Reads.functional hb ha ▸ hbp
          have hpinv := hp2.setEval hwrite (pack_val hpack) (hτ.mono hx2) ha hpres
          have hx3 := StoreExtends.evalTable (Rd.ofEngine names self2) table
          exact ⟨hfp1.trans (hfp2.trans (.of_eq rfl)), hpinv,
            fun v hv => by cases hv; exact ⟨a, ha.mono hx3, hap⟩⟩

/-- Memo evaluation supplies semantic evidence and a compositional local footprint. -/
theorem eval_memo_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hmeta : NeedsBE.FreeMetadataSpec W names) (hkey : NeedsBE.KeyEnvSpec W names)
    (hkeyp : NeedsBE.KeyEnvPrefixSpec W names) :
    Contract.eval_memo W names (Proof.Core.body fs) :=
  ⟨eval_memo_semantics W names fs ih hmeta hkey,
    eval_memo_footprint_body W names fs ih hmeta hkey hkeyp⟩

end Kernel.Proof.Nbe
