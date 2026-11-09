import Proof.Nbe.IotaChoiceFootprint
import Proof.Nbe.ReductionIotaApply

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem argsIn_mem_right_iota {R G key o vs codes a}
    (reads : ArgsIn R G key o vs codes) (member : a ∈ codes) :
    ∃ v, v ∈ vs ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons v b vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨v, by simp, head⟩
    · obtain ⟨w, hw, rest⟩ := ih member
      exact ⟨w, List.mem_cons_of_mem _ hw, rest⟩

private theorem argsIn_mem_left_iota {R G key o vs codes v}
    (reads : ArgsIn R G key o vs codes) (member : v ∈ vs) :
    ∃ a, a ∈ codes ∧ ReadsVal R v a ∧ ScopedBy key a ∧ (G.handles.val v).Refines o := by
  induction reads with
  | nil => simp at member
  | @cons w a vs codes head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a, by simp, head⟩
    · obtain ⟨b, hb, rest⟩ := ih member
      exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩

/-- Rule application preserves the common origin and derives both application sequences. -/
theorem iotaApplyStage_footprint {W names fs} (ih : CoreSpec W names fs)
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
    (hb : key Δ.depth) (hu : o.Allows Δ) {n}
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (withinA : A.LocalPrefix W n)
    (argsWithin : ∀ a ∈ codes, a.LocalPrefix W n) (ctorWithin : ∀ a ∈ cargs, a.LocalPrefix W n)
    (restWithin : CElim.LocalPrefixAll W n res) : StepFootprintPost W names n self out := by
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
  have argsBounded : ∀ a ∈ codes.take (pm.val + minors.val) ++ cargs.drop (cargs.length - nfields.val) ++
      codes.drop (major_index.val + 1), a.LocalPrefix W n := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact argsWithin a (List.mem_of_mem_take ha)
      · exact ctorWithin a (List.mem_of_mem_drop ha)
    · exact argsWithin a (List.mem_of_mem_drop ha)
  obtain ⟨foot1, prefixes1, bounded1⟩ := ih.apply_many_footprint self rhs _ _ hmanycall G Δ A _ o hi hA
    (hargs.imp fun _ _ h => h.1) (hbA _ hb)
    (fun a ha => by obtain ⟨v, _, _, scopeA, _⟩ := argsIn_mem_right_iota hargs ha; exact scopeA _ hb)
    hu huA
    (fun v hv => by obtain ⟨a, _, _, _, usable⟩ := argsIn_mem_left_iota hargs hv; exact usable)
    n prefixes withinA argsBounded
  cases r1 with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
  | Ok r =>
    obtain ⟨B, hB, hbB, huB, hatB⟩ := hq1 r rfl
    obtain ⟨B', hB', withinB⟩ := bounded1 r rfl
    cases Reads.functional hB' hB
    dsimp! at h
    try simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at h
    obtain ⟨⟨r2, en2⟩, helimcall, h⟩ := bind_eq_ok h
    obtain ⟨foot2, prefixes2, bounded2⟩ := ih.apply_elims_footprint en1 r _ _ helimcall G1 Δ1 B res o
      hi1 hB (hr.imp fun _ _ hr => hr.mono hx1) (hbB _ (hf1.depth ▸ hb))
      (hbr _ (hf1.depth ▸ hb)) (hf1.usable hu) huB (hro.grow hr hx1.toStoreExtends hg1)
      n prefixes1 withinB restWithin
    cases r2 with
    | Err err =>
      dsimp! at h
      simp only [core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
    | Ok result =>
      dsimp! at h
      simp only [core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨foot1.trans foot2, prefixes2, fun v hv => by cases hv; exact bounded2 result rfl⟩

end Kernel.Proof.Nbe
