import Proof.Nbe.EvalCacheBE
import Proof.Nbe.GuardBE
import Proof.Nbe.TermGateBE
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A bounded first component cannot produce the table's empty-key sentinel. -/
theorem pack_ne_empty {a b : U32} {key : U64} (h : table.pack a b = ok key)
    (ha : a.val < U32.max) : key ≠ table.EMPTY := by
  intro he
  have hk := pack_val h
  have hb := b.hBounds
  have hs : table.EMPTY.val = 2 ^ 64 - 1 := by unfold table.EMPTY; rfl
  rw [he, hs] at hk
  simp only [UScalarTy.numBits] at hb
  have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  rw [hm] at ha
  omega

/-- Memo evaluation bypasses context-dependent terms, replays hits, and records misses at the key origin. -/
theorem eval_memo_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hmeta : NeedsBE.FreeMetadataSpec W names) (hkey : NeedsBE.KeyEnvSpec W names) :
    EvalSemantics W names (Proof.Core.eval_memo (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv hσ hb hu hterms
  dsimp only [Proof.Core.eval_memo, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨free, hfree, h⟩ := bind_eq_ok h
  have hgate := has_free_scoped hmeta hinv hv hterms hfree
  split at h
  · exact guarded_eval_contract
      { call_once := Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
      (fun env e => (env, e)) ih.eval_memo_closure_call_once self env e out h G Δ σ hinv hσ hb hu hterms
  · rename_i hfalse
    have hnfree : ¬ HasFree W e := fun hf => hfalse (hgate.mpr hf)
    have horig : G.termOrigin W Δ env e = G.handles.env env := by
      simp only [Ghost.termOrigin, termOrigin_closed hnfree]
      cases G.handles.env env <;> rfl
    obtain ⟨⟨r, self1⟩, hkcall, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
      hkey self env e _ hkcall G Δ σ hinv hσ hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
    | Ok keyenv =>
      obtain ⟨τ, hτ, hscτ, huτ, hagree⟩ := hq1 keyenv rfl
      have hbound : keyenv.val < U32.max := by
        have := hinv1.store.bounds.env_lt hτ
        omega
      have huτ1 : G1.UsableEnv Δ1 keyenv := huτ _ (hf1.allows hu)
      have ho1 : G1.termOrigin W Δ1 keyenv e = G1.handles.env keyenv := by
        simp only [Ghost.termOrigin, termOrigin_closed hnfree]
        cases G1.handles.env keyenv <;> rfl
      obtain ⟨key, hpack, h⟩ := bind_eq_ok h
      obtain ⟨hit, hget, h⟩ := bind_eq_ok h
      cases hit with
      | some val =>
        cases Result.ok_injective h
        obtain ⟨keyenv', e', τ', a, hkey', hτ', ha, hsc, hua, hev⟩ :=
          hinv1.cache.eval key val (table_get_has (pack_ne_empty hpack hbound) hget)
        obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hpack).symm.trans hkey')
        have ht : τ' = τ := Reads.functional hτ' hτ
        subst τ'
        refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun v hv => ?_⟩
        cases hv
        refine ⟨a, ha, fun k hk => hsc k (hscτ k hk), ?_, ?_⟩
        · rw [horig]
          exact hua.trans huτ
        · intro Δ'' hc ho hp hs
          rw [horig] at ho
          exact EvalD.agree (hev Δ'' hc (huτ _ ho)) hagree
      | none =>
        obtain ⟨⟨r2, self2⟩, hguard, h⟩ := bind_eq_ok h
        obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
          guarded_eval_contract
            { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
            (fun env e => (env, e)) ih.eval_memo_closure_1_call_once self1 keyenv e _ hguard
            G1 Δ1 τ hinv1 hτ (by rw [hf1.depth]; exact hscτ _ hb) huτ1
            (by rw [hf1.termLocals]; exact hterms)
        cases r2 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2,
            fun _ h => by cases h⟩
        | Ok val =>
          obtain ⟨a, ha, hsc, hua, hat⟩ := hq2 val rfl
          rw [ho1] at hua hat
          obtain ⟨table, hwrite, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have henvOrigin : G2.handles.env keyenv = G1.handles.env keyenv := hg2.envOrigin hτ
          have hinv3 := hinv2.setEval hwrite (pack_val hpack) (hτ.mono hx2) ha hsc
            (by rw [henvOrigin]; exact hua)
            (by rw [henvOrigin]; exact hat.evidence trivial)
            (by
              intro n hn hτn
              have hfp := guarded_eval_footprint
                { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
                (fun env e => (env, e)) ih.eval_memo_closure_1_call_once_footprint
                self1 keyenv e _ hguard G1 Δ1 τ hinv1 hτ
                (by rw [hf1.depth]; exact hscτ _ hb) huτ1
                (by rw [hf1.termLocals]; exact hterms) n hinv1.prefixes hn hτn
              obtain ⟨a', ha', hp'⟩ := hfp.2.2 val rfl
              exact Reads.functional ha' ha ▸ hp')
          have hx3 := StoreExtends.evalTable (Rd.ofEngine names self2) table
          refine ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv3,
            hx1.trans (hx2.trans hx3), fun v hv => ?_⟩
          cases hv
          refine ⟨a, ha.mono hx3, fun k hk => hsc k (hscτ k hk), ?_, ?_⟩
          · rw [horig]
            exact hua.trans huτ
          · intro Δ'' hc ho hp hs
            rw [horig] at ho
            exact EvalD.agree (hat Δ'' hc (huτ _ ho) hp hs) hagree

end Kernel.Proof.Nbe
