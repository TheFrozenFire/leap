import Proof.Nbe.InferLeavesBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Full inference of a closed monomorphic term is invariant under rescoping. -/
def InferScopeFreeBT (W : World) (e : Std.U32) : Prop :=
  ∀ Δ ps sc σ T, InferD W Δ .full σ e T → InferD W (Δ.rescope ps sc) .full σ e T

/-- The exact cache-stamp selection performed by inference. -/
noncomputable def inferStampBT (self : nbe.Engine) (check : Bool) (e : Std.U32) : Result Std.U32 :=
  if check then do
    let view ← nbe.Engine.view self
    let loose ← nbe.View.loose view e
    if loose = 0#u64 then do
      let poly ← nbe.View.polymorphic view e
      if poly then ok self.scope else ok nbe.ANY_SCOPE
    else ok self.scope
  else ok 0#u32

/-- A selected stamp is unchecked, the current scope, or universally checked. -/
theorem inferStamp_specBT {W names} (hfree : ScopeIndependentInferBT W names)
    {self check e stamp G Δ} (hi : Inv W G Δ names self)
    (h : inferStampBT self check e = ok stamp) :
    (check = false → stamp = 0#u32) ∧
      (check = true → stamp = self.scope ∨ stamp = nbe.ANY_SCOPE ∧ InferScopeFreeBT W e) := by
  unfold inferStampBT at h
  cases check with
  | false => cases Result.ok_injective h; exact ⟨fun _ => rfl, fun he => by cases he⟩
  | true =>
    refine And.intro (fun he => Bool.noConfusion he) (fun _ => ?_)
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨loose, hl, h⟩ := bind_eq_ok h
    split at h
    · rename_i hz
      subst loose
      obtain ⟨poly, hp, h⟩ := bind_eq_ok h
      cases poly with
      | true => cases Result.ok_injective h; exact Or.inl rfl
      | false => cases Result.ok_injective h; exact Or.inr ⟨rfl, hfree self view e G Δ hv hl hp hi⟩
    · cases Result.ok_injective h; exact Or.inl rfl

/-- Checked and unchecked cache evidence replays at its selected stamp. -/
theorem InferEvidence.atStampBT {W names G Δ self o σ e T stamp check}
    (hi : Inv W G Δ names self) (hev : InferEvidence W G o stamp.val σ e T)
    (hc : check = true → stamp = self.scope ∨ stamp = nbe.ANY_SCOPE) :
    AtOrigin G o Δ fun Δ'' => InferD W Δ'' (if check then .full else .io) σ e T := by
  intro Δ'' hcur ho hp hs
  cases check with
  | false => exact hev.io Δ'' hcur ho
  | true =>
    rcases hc rfl with hscope | hany
    · subst stamp
      have hn0 : self.scope.val ≠ 0 := by rw [← hi.frame.scope]; have := hi.scope.2; omega
      have hnany : self.scope.val ≠ anyScope := by rw [← hi.frame.scope]; have := hi.scope.2; omega
      obtain ⟨ps, hps, hf⟩ := hev.2.2 hn0 hnany
      have heq : ps = Δ.params := by rw [← hi.frame.scope, hi.scope.1] at hps; exact Option.some.inj hps.symm
      exact hf Δ'' hcur (hp.trans heq.symm) (hs.trans hi.frame.scope) ho
    · subst stamp
      exact hev.2.1 rfl Δ'' hcur ho

/-- Inference at a selected stamp supplies the evidence required by cache insertion. -/
theorem inferEvidence_atOriginBT {W names G Δ self o σ e T stamp check}
    (hi : Inv W G Δ names self)
    (hst : (check = false → stamp = 0#u32) ∧
      (check = true → stamp = self.scope ∨ stamp = nbe.ANY_SCOPE ∧ InferScopeFreeBT W e))
    (h : AtOrigin G o Δ fun Δ'' => InferD W Δ'' (if check then .full else .io) σ e T) :
    InferEvidence W G o stamp.val σ e T := by
  cases check with
  | false => rw [hst.1 rfl]; exact inferEvidence_zero_iffBT.mpr (h.evidence rfl)
  | true =>
    rcases hst.2 rfl with hscope | ⟨hany, hfree⟩
    · subst stamp
      rw [← hi.frame.scope]
      exact hi.inferEvidence_checkedBT h
    · subst stamp
      have hn : anyScope ≠ 0 := by simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
      refine ⟨fun h => False.elim (hn h), fun _ => ?_, fun _ h => False.elim (h rfl)⟩
      intro Δ'' hc ho
      have hd := h (Δ''.rescope Δ.params Δ.scope) hc (by cases o <;> exact ho) rfl rfl
      exact hfree (Δ''.rescope Δ.params Δ.scope) Δ''.params Δ''.scope σ T hd

/-- Inserting an inferred term type preserves every cache and handle invariant. -/
theorem Inv.insertInferBT {W names G Δ self env e t stamp tab σ T key}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) env σ)
    (ht : ReadsVal (Rd.ofEngine names self) t T) (hsc : ScopedBy σ.Below T)
    (hu : (G.handles.val t).Refines (G.handles.env env))
    (hev : InferEvidence W G (G.handles.env env) stamp.val σ e T)
    (bound : ∀ n, TermScoped W n e → σ.LocalPrefix W n → T.LocalPrefix W n)
    (hp : table.pack env e = ok key)
    (h : table.Table.insert (BuiltinCopy (nbe.V × Std.U32))
      (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32)
      self.s.infer key (t, stamp) = ok tab) :
    Inv W G Δ names { self with s := { self.s with infer := tab } } := by
  apply hi.setInferBT tab (hi.clearable.infer.insert h)
    (hi.memoPrefixes.insertInfer ⟨env, e, σ, T, pack_val hp, he, ht, bound⟩ h)
  intro k' t' stamp' hk
  rcases table_insertBT h hk with ⟨rfl, heq⟩ | hold
  · cases heq
    exact ⟨env, e, σ, T, pack_val hp, he, ht, hsc, hu, hev⟩
  · exact hi.cache.infer _ _ _ hold

/-- A source term below the reserved maximum excludes the empty table key. -/
theorem packed_nonemptyBT {a b : Std.U32} {key : Std.U64}
    (hb : b.val < U32.max) (h : table.pack a b = ok key) : key ≠ table.EMPTY := by
  have hk := pack_val h
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha
  intro he
  have he := congrArg UScalar.val he
  rw [table.EMPTY, core.num.U64.MAX] at he
  change key.val = 18446744073709551615 at he
  have hm : U32.max = 4294967295 := U32.max_eq
  rw [hm] at hb
  omega

end Kernel.Proof.Nbe
