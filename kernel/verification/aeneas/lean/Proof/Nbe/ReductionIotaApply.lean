import Proof.Nbe.ReductionIotaRule
import Proof.Inductive.IteratorFind

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Successful index arithmetic has its natural-number interpretation. -/
theorem usize_add_value {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have he := UScalar.add_equiv a b
  rw [h] at he
  exact he.2.1

/-- Extending a small vector appends the supplied slice. -/
theorem smallvec_extend_values {A α} {inst : smallvec.Array A α} {copy : core.marker.Copy α}
    {a b : smallvec.SmallVec A α} {xs : Slice α}
    (h : smallvec.SmallVec.extend_from_slice inst copy a xs = ok b) :
    b.data.val = a.data.val ++ xs.val := by
  unfold smallvec.SmallVec.extend_from_slice at h
  split at h
  · cases Result.ok_injective h; simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
  · simp at h

/-- Rule application concatenates the recursor preCount, constructor fields, and post-major arguments. -/
noncomputable def iotaApplyStage (fs : Proof.Core.Functions) (self : nbe.Engine)
    (rhs : nbe.V) (csp : U32)
    (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V)
    (rest : smallvec.SmallVec (Array nbe.Elim 8#usize) nbe.Elim)
    (paramsMotives minors major_index nfields : Usize) :
    Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let ctor_args ← nbe.View.args view csp
  let preCount ← paramsMotives + minors
  let pre ← smallvec.SmallVec.Insts.CoreOpsIndexIndex.index (ArrayT8.Insts.SmallvecArray nbe.V)
    (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) args ⟨preCount⟩
  let applied ← smallvec.SmallVec.from_slice (ArrayT16.Insts.SmallvecArray nbe.V) nbe.V.Insts.CoreMarkerCopy pre
  let len ← smallvec.SmallVec.len (ArrayT8.Insts.SmallvecArray nbe.V) ctor_args
  let start ← len - nfields
  let fields ← smallvec.SmallVec.Insts.CoreOpsIndexIndex.index (ArrayT8.Insts.SmallvecArray nbe.V)
    (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) ctor_args ⟨start⟩
  let applied1 ← smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V)
    nbe.V.Insts.CoreMarkerCopy applied fields
  let next ← major_index + 1#usize
  let tail ← smallvec.SmallVec.Insts.CoreOpsIndexIndex.index (ArrayT8.Insts.SmallvecArray nbe.V)
    (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args ⟨next⟩
  let applied2 ← smallvec.SmallVec.extend_from_slice (ArrayT16.Insts.SmallvecArray nbe.V)
    nbe.V.Insts.CoreMarkerCopy applied1 tail
  let all ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT16.Insts.SmallvecArray nbe.V) applied2
  let (r1, en1) ← Proof.Core.apply_many fs self rhs all
  match r1 with
  | .Ok r =>
    let els ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT8.Insts.SmallvecArray nbe.Elim) rest
    let (r2, en2) ← Proof.Core.apply_elims fs en1 r els
    let r3 ← core.result.Result.map (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption nbe.V) r2 ()
    ok (r3, en2)
  | .Err e => ok (.Err e, en1)

/-- Rule application preserves the common origin and derives both application sequences. -/
theorem iotaApplyStage_spec {W names fs}
    (hmany : NeedsBR.ApplyManySpec W names fs) (helims : NeedsBR.ApplyElimsSpec W names fs)
    {self rhs csp args rest pm minors major_index nfields out}
    (h : iotaApplyStage fs self rhs csp args rest pm minors major_index nfields = ok out)
    {G Δ A codes cargs ces res key o} (hi : Inv W G Δ names self)
    (hA : ReadsVal (Rd.ofEngine names self) rhs A) (hbA : ScopedBy key A)
    (huA : (G.handles.val rhs).Refines o)
    (ha : ArgsIn (Rd.ofEngine names self) G key o args.data.val codes)
    (hcsp : Reads (Rd.ofEngine names self) .spine csp ces) (hces : ces = appElims cargs)
    (hsp : (G.handles.spine csp).Refines o) (hbc : ∀ k, key k → CElim.BelowAll k ces)
    (hr : List.Forall₂ (Reads (Rd.ofEngine names self) .elim) rest.data.val res)
    (hro : ElimsOrigins G.handles o rest.data.val) (hbr : ∀ k, key k → CElim.BelowAll k res)
    (hb : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun d g R opt => ∀ r, opt = some r →
      ValOut key o (fun d' C => ∃ B,
        Derives W d' (.applyElims A (appElims (codes.take (pm.val + minors.val) ++
          cargs.drop (cargs.length - nfields.val) ++ codes.drop (major_index.val + 1))) B) ∧
        Derives W d' (.applyElims B res C)) d g R r) := by
  unfold iotaApplyStage at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  cases Result.ok_injective hview
  obtain ⟨ctor_args, hctor, h⟩ := bind_eq_ok h
  obtain ⟨ccodes, hcc, hca⟩ := args_in_spec hi.handles hcsp hsp hbc hctor
  have heq : ccodes = cargs := by
    rw [hces] at hcc
    have he := congrArg appArgs hcc
    simpa only [appArgs_appElims, Option.some.injEq] using he.symm
  subst ccodes
  obtain ⟨preCount, hpreCount, h⟩ := bind_eq_ok h
  have hpref := usize_add_value hpreCount
  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
  obtain ⟨_, hpreeq⟩ := smallvec_prefix hpre
  obtain ⟨applied, happ, h⟩ := bind_eq_ok h
  cases Result.ok_injective happ
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen : len.val = ctor_args.data.val.length := by cases Result.ok_injective hlen; rfl
  obtain ⟨start, hstart, h⟩ := bind_eq_ok h
  have hstart : start.val = cargs.length - nfields.val := by
    have he := UScalar.sub_equiv len nfields
    rw [hstart] at he
    have hh := he.2.1
    rw [hlen, hca.length_eq] at hh
    omega
  obtain ⟨fields, hfields, h⟩ := bind_eq_ok h
  obtain ⟨_, hfieldseq⟩ := smallvec_suffix hfields
  obtain ⟨applied1, happ1, h⟩ := bind_eq_ok h
  have happ1 := smallvec_extend_values happ1
  obtain ⟨next, hnext, h⟩ := bind_eq_ok h
  have hnext : next.val = major_index.val + 1 := by simpa using usize_add_value hnext
  obtain ⟨tail, htail, h⟩ := bind_eq_ok h
  obtain ⟨_, htaileq⟩ := smallvec_suffix htail
  obtain ⟨applied2, happ2, h⟩ := bind_eq_ok h
  have happ2 := smallvec_extend_values happ2
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at h
  obtain ⟨⟨r1, en1⟩, hmanycall, h⟩ := bind_eq_ok h
  have hargs : ArgsIn (Rd.ofEngine names self) G key o applied2.data.val
      (codes.take (pm.val + minors.val) ++ cargs.drop (cargs.length - nfields.val) ++
        codes.drop (major_index.val + 1)) := by
    rw [happ2, happ1]
    change ArgsIn _ _ _ _ ((pre.val ++ fields.val) ++ tail.val) _
    rw [hpreeq, hfieldseq, htaileq, hpref, hstart, hnext]
    exact List.rel_append (List.rel_append (List.forall₂_take _ ha) (List.forall₂_drop _ hca))
      (List.forall₂_drop _ ha)
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ :=
    hmany self rhs _ _ hmanycall G Δ A _ key o hi hA hbA huA hargs hb hu
  cases r1 with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hx1, fun _ hv => by cases hv⟩
  | Ok r =>
    obtain ⟨B, hB, hbB, huB, hatB⟩ := hq1 r rfl
    dsimp! at h
    try simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at h
    obtain ⟨⟨r2, en2⟩, helimcall, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ :=
      helims en1 r _ _ helimcall G1 Δ1 B res key o hi1 hB (hr.imp fun _ _ hr => hr.mono hx1)
        hbB hbr huB (hro.grow hr hx1.toStoreExtends hg1) (hf1.depth ▸ hb) (hf1.usable hu)
    cases r2 with
    | Err err =>
      dsimp! at h
      simp only [core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hi2, hx1.trans hx2, fun _ hv => by cases hv⟩
    | Ok result =>
      dsimp! at h
      simp only [core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, bind_ok] at h
      cases Result.ok_injective h
      obtain ⟨C, hC, hbC, huC, hatC⟩ := hq2 result rfl
      have hatB := hatB.afterBR hg2.locals hf2
      exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hi2, hx1.trans hx2,
        fun _ hv _ hv' => by cases hv; cases hv'; exact
          ⟨C, hC, hbC, huC, fun d hc ho hp hs => ⟨B, hatB d hc ho hp hs, hatC d hc ho hp hs⟩⟩⟩

end Kernel.Proof.Nbe
