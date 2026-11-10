import Proof.Spec.BlockRuleIh
import Proof.Spec.RecursorIota

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor Recursion renameLocals
  mentionsLocal apps arguments recursiveCall ClassificationAgreement ReachesFamily FamilyApp Checking)

universe v
variable {V : Type v} [SetTheory V] {acval : Name → (Name → Nat) → Term} {E : Env} {b : GeneratedPackage}
  {r : BlockReading}

/-- Readings at the context with a prefix of an opening's locals agree with the full opening's on expressions over that prefix. -/
theorem readAt_place_take {L ys : List Local} (hnd : ((L ++ ys).map Local.id).Nodup) {a : Nat} {e : ConLeche.Expr}
    (hm : ∀ y, mentionsLocal y e = true → y ∈ (L ++ ys.take a).map Local.id) (d : Nat) (ψ : Name → Nat) :
    readAt acval E (place (L ++ ys.take a) 0) d e ψ = readAt acval E (place (L ++ ys) 0) d e ψ := by
  have hpre : L ++ ys.take a = (L ++ ys).take (L.length + a) := by
    rw [List.take_append, List.take_of_length_le (show L.length ≤ L.length + a by omega), Nat.add_sub_cancel_left]
  have hnd' : ((L ++ ys.take a).map Local.id).Nodup := by
    rw [hpre]; exact hnd.sublist ((List.take_sublist _ _).map _)
  refine readAt_congr (fun y hy => ?_) d ψ
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (hm y hy)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hz
  have hn' : (L ++ ys)[n]? = some z := by
    rw [hpre] at hn
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    simp only [List.length_take] at hlt
    rwa [List.getElem?_take_of_lt (by omega)] at hn
  rw [levelOf_place hnd' hn, levelOf_place hnd hn']

theorem forall₂_some_map {α : Type} {g : α → Option Term} :
    ∀ {ys : List α} {ts : List Term}, List.Forall₂ (fun a t => g a = some t) ys ts → ts = ys.map fun a => (g a).getD default
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [h, forall₂_some_map rest]

/-- **A recursive call computes its field's induction hypothesis.** For a field the generated minor classifies as recursive, its hole field has the positive hole shape `rf`, and at a prefix fitting the recursors' prefix and fields fitting the stored fields, the rule's recursive call reads as `rf`'s induction hypothesis value. -/
theorem Pkg.call_ihValue (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) (opening : OpeningsAgree (V := V) b acval E)
    (agreement : ClassificationAgreement b) (reading : BlockReadsPackage b acval E r)
    {recLeaf : Nat → (Name → Nat) → Term} {ψ : Name → Nat}
    (recLeaves : ∀ c', c' < b.block.names.length → ∀ d, denote acval E ψ d
      (.const (b.recnames (b.block.names.getD c' .anonymous)) (b.generation.universes.map Level.param)) =
        some (recLeaf c' ψ))
    {c j : Nat} {ctor : Constructor} {view : ConstructorView} (hcv : (Pkg.ctorsOf b c)[j]? = some (ctor, view))
    {k : Nat} {m : Minor} (hc : b.block.constructors[k]? = some ctor)
    (hv : b.generation.checked.views[k]? = some view) (hm : b.generation.minors[k]? = some m)
    {f : Local} {rr : Recursion} (hfr : (f, rr) ∈ m.recursive) {i : Nat} (hi : view.fields[i]? = some f)
    {ρ : Nat → V} {xs fs : List V} (hxs : SpineFit ρ (Pkg.pre b acval E ψ) xs)
    (hfs : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    ∃ rf : RecursiveField, rf.pos = i ∧ rf.target < r.names.length ∧
      (r.holeFields c j ψ)[i]? = some (rf.holeField r.names.length) ∧
      ∀ C, denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
          (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0))
            (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
              (Pkg.minorLocals b) f rr)) = some C →
        interp V (consList (xs ++ fs) ρ) C = r.ihValue ψ ρ recLeaf xs fs rf := by
  have hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ := fun n ψ k =>
    ConLeche.Semantics.liftN_eq_self_of_closed (hcl n ψ) k 1
  obtain ⟨kinds, -, hk⟩ := reading.holeReadings c j ctor view hcv
  obtain ⟨-, hHole⟩ := hk ψ
  obtain ⟨hfields, -, hclass, -, -⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨hnd, -, -⟩ := Pkg.view_good reads hc hv
  -- the classification's position is the field's
  obtain ⟨i', hi', hci⟩ := mem_recursive hfr
  rw [hfields] at hi'
  have hFnd : (view.fields.map Local.id).Nodup := by rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).2.1
  obtain rfl : i' = i := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hi').1) hFnd).mp
    (by rw [List.getElem?_map, List.getElem?_map, hi', hi])
  -- the hole reading is recursive and reaches the classification's target
  have hIP := fun (i'' : Nat) (field : Local) (h : view.fields[i'']? = some field) =>
    (hHole i'' field h).choose_spec.2.independent
  obtain ⟨hkind, htarget⟩ := agreement k ctor view m hc hv hm kinds hIP i' f hi
  obtain ⟨T, hTget, hTread⟩ := hHole i' f hi
  rw [hkind.mpr ⟨rr, hci⟩] at hTread
  obtain ⟨xs₂, w, n, is, As, ts, hop₂, hfam₂, hreach, hAslen, hAs, hts, hT⟩ := hTread.recursive rfl
  obtain rfl : n = rr.target := htarget rr n hci hreach
  -- the generated recursion opens the same field type
  have hcl' := hclass i' f (some rr) (by rw [hfields]; exact hi) hci
  rw [hfields] at hcl'
  obtain ⟨result, hfull, hfam₁⟩ := hcl'
  have hop₁ := FullTelescope.opening hfull
  obtain ⟨-, -, -, hnotpi⟩ := hfull
  set P := Pkg.params b
  set Γ := P ++ view.fields.take i'
  have hΓnd : (Γ.map Local.id).Nodup := hnd.sublist (by
    simp only [Γ, List.map_append]; exact (List.Sublist.refl _).append ((List.take_sublist _ _).map _))
  obtain ⟨hnd₁, -, hres₁⟩ := Opening.good (reads _ Pkg.phase_withConstructors) hop₁ hΓnd
  obtain ⟨hnd₂, -, hres₂⟩ := Opening.good (reads _ Pkg.phase_withFormers) hop₂ hΓnd
  obtain ⟨hlen, hagree⟩ := opening _ _ Pkg.phase_withConstructors Pkg.phase_withFormers Γ f.type rr.arguments xs₂
    result w hop₁ hop₂ (Or.inr ⟨hnotpi, fun a b' => by rw [hfam₂.2.2.1]; exact apps_const_ne_forallE _ _ _⟩)
  -- the hole field's shape
  have htgtK : (Pkg.names b).idxOf rr.target < (Pkg.names b).length := List.idxOf_lt_length_of_mem hfam₂.1
  refine ⟨⟨i', (Pkg.names b).idxOf rr.target, As, ts⟩, rfl, by rw [reading.memberNames]; exact htgtK, ?_,
    fun C hC => ?_⟩
  · rw [hTget, hT, reading.memberNames]
    simp only [RecursiveField.holeField, Pkg.holeLevel]
    have hlen₂ : xs₂.length = rr.arguments.length := hlen.symm
    rw [hAslen, show P.length + (Pkg.names b).length + i' + xs₂.length - 1 -
        ((Pkg.params b).length + (Pkg.names b).idxOf rr.target) =
        xs₂.length + i' + ((Pkg.names b).length - 1 - (Pkg.names b).idxOf rr.target) by simp only [P]; omega]
  have hxsl : xs.length = (Pkg.prefixLocals b).length := by rw [hxs.length_eq, Pkg.pre, readTele_length]
  have hfsl : fs.length = view.fields.length := by
    rw [hfs.length_eq, (reading.fieldReadings c j ctor view hcv ψ).1, readTele_length]
  obtain ⟨C', hC', hCval⟩ := Pkg.call_interp (V := V) reads consts hcl recLeaves hc hv hm hfr (i := i')
    (by rw [hfields]; exact hi) ρ hxsl (by rw [hfields]; exact hfsl)
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
  rw [hCval]
  have hnP : r.nP = P.length := reading.paramCount
  have hilt : i' < view.fields.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨hs, hhs, hframe⟩ : ∃ hs : List V, hs.length = (Pkg.names b).length ∧
      (r.data (V := V)).toLfp.frame ψ (consList (xs.take r.nP) ρ)
        ((r.data (V := V)).toLfp.carrier ψ (consList (xs.take r.nP) ρ)) = consList hs (consList (xs.take r.nP) ρ) :=
    ⟨_, by simp only [List.length_map, List.length_range]; rw [← reading.memberNames]; rfl, rfl⟩
  simp only [BlockReading.ihValue, BlockReading.callFrame, hframe]
  -- the rule layout read at the field's context
  have hQ : Pkg.prefixLocals b = P ++ (Pkg.motiveLocals b ++ Pkg.minorLocals b) := by simp [Pkg.prefixLocals, P]
  have hFsplit : m.fields = view.fields.take i' ++ view.fields.drop i' := by rw [hfields, List.take_append_drop]
  have hndRule : ((P ++ (Pkg.motiveLocals b ++ Pkg.minorLocals b) ++ (view.fields.take i' ++ view.fields.drop i') ++
      rr.arguments).map Local.id).Nodup := by
    have h := Pkg.call_nodup hc hv hm hfr; rwa [hQ, hFsplit] at h
  have hMNlen : (xs.drop r.nP).length = (Pkg.motiveLocals b ++ Pkg.minorLocals b).length := by
    simp [hxsl, hQ, hnP]
  have H1 : ∀ (zs : List V) (e : ConLeche.Expr),
      Good E (((Γ ++ rr.arguments).take (Γ.length + zs.length)).map Local.id) e →
      interp V (consList zs (consList (xs ++ fs) ρ))
          (readAt acval E (place (Pkg.prefixLocals b ++ m.fields ++ rr.arguments) 0)
            ((Pkg.prefixLocals b ++ m.fields).length + zs.length) e ψ) =
        interp V (consList zs (consList (xs.take r.nP ++ fs.take i') ρ))
          (readAt acval E (place (Γ ++ rr.arguments) 0) (Γ.length + zs.length) e ψ) := by
    intro zs e hg
    have h := interp_readAt_rule_bridge (V := V) (E := E) hacl (P := P)
      (MN := Pkg.motiveLocals b ++ Pkg.minorLocals b) (Fa := view.fields.take i') (Fb := view.fields.drop i')
      (As := rr.arguments) hndRule (a := zs.length) (e := e) (by simpa [Γ, List.append_assoc] using hg)
      (xsP := xs.take r.nP) (xsMN := xs.drop r.nP) (fsA := fs.take i') (fsB := fs.drop i') rfl hMNlen
      (by simp only [List.length_take, hfsl]) (by simp [hfsl]) ρ ψ
    rw [List.take_append_drop, List.take_append_drop] at h
    rw [hQ, hFsplit, show (P ++ (Pkg.motiveLocals b ++ Pkg.minorLocals b) ++
        (view.fields.take i' ++ view.fields.drop i')).length + zs.length =
      P.length + (Pkg.motiveLocals b ++ Pkg.minorLocals b).length +
        ((view.fields.take i').length + (view.fields.drop i').length) + zs.length by simp; omega]
    rw [h]
    simp [Γ, List.append_assoc]
  -- the hole layout read at the field's context
  have hFlen : (view.fields.take i').length = i' := by simp; omega
  have hΓlen : Γ.length = P.length + i' := by simp [Γ, hFlen]
  have H2 : ∀ (zs : List V) (e : ConLeche.Expr), zs.length ≤ xs₂.length →
      Good E (((Γ ++ xs₂.take zs.length).take (Γ.length + zs.length)).map Local.id) e →
      interp V (consList zs (consList (fs.take i') (consList hs (consList (xs.take r.nP) ρ))))
          (readAt acval E (pushLocals (xs₂.take zs.length) (P.length + (Pkg.names b).length + i')
            (Pkg.holeLayout b view)) (P.length + (Pkg.names b).length + i' + zs.length) e ψ) =
        interp V (consList zs (consList (xs.take r.nP ++ fs.take i') ρ))
          (readAt acval E (place (Γ ++ xs₂) 0) (Γ.length + zs.length) e ψ) := by
    intro zs e hzl hg
    have hndys : ((P ++ view.fields.take i' ++ xs₂.take zs.length).map Local.id).Nodup :=
      hnd₂.sublist (by
        show ((Γ ++ xs₂.take zs.length).map Local.id).Sublist ((Γ ++ xs₂).map Local.id)
        simp only [List.map_append]; exact (List.Sublist.refl _).append ((List.take_sublist _ _).map _))
    have h := interp_readAt_hole_bridge (V := V) (E := E) hacl (P := P) (F := view.fields)
      (ys := xs₂.take zs.length) (i := i') (K := (Pkg.names b).length) (a := zs.length) hilt.le hnd hndys
      (e := e) (by rw [hΓlen] at hg; simpa [Γ] using hg) (xsP := xs.take r.nP) (fsA := fs.take i') (hs := hs) rfl
      (by simp [hfsl]; omega) hhs ρ ψ
    rw [show Pkg.holeLayout b view = place P 0 ++ place view.fields (P.length + (Pkg.names b).length) from rfl, h,
      hΓlen]
    refine congrArg _ (readAt_place_take (L := Γ) hnd₂ (fun y hy => ?_) _ ψ)
    have := hg.2.2 y hy
    rw [List.map_take] at this
    exact List.mem_of_mem_take this
  -- the context fits and the openings agree there
  have hp : SpineFit ρ (r.params ψ) (xs.take r.nP) := by
    have h := spineFit_take_values r.nP hxs; rwa [Pkg.preParams reading ψ] at h
  have hγ : SpineFit ρ (readTele acval E (place Γ 0) 0 Γ ψ) (xs.take r.nP ++ fs.take i') :=
    Pkg.context_fit reads reading hcv hc hv hp hfs i'
  obtain ⟨hlevel, hresid⟩ := hagree ψ ρ _ hγ
  obtain ⟨-, htele₁, -⟩ := Opening.good (reads _ Pkg.phase_withConstructors) hop₁ hΓnd
  obtain ⟨-, htele₂, -⟩ := Opening.good (reads _ Pkg.phase_withFormers) hop₂ hΓnd
  have hgood₁ : ∀ (a : Nat) (x : Local), rr.arguments[a]? = some x →
      Good E (((Γ ++ rr.arguments).take (Γ.length + a)).map Local.id) x.type := fun a x hx => by
    rw [List.take_append, List.take_of_length_le (show Γ.length ≤ Γ.length + a by omega), Nat.add_sub_cancel_left,
      List.map_append]
    exact htele₁ a x hx
  have hgood₂ : ∀ (a : Nat) (x : Local), xs₂[a]? = some x →
      Good E (((Γ ++ xs₂.take a).take (Γ.length + a)).map Local.id) x.type := fun a x hx => by
    rw [List.take_append, List.take_of_length_le (show Γ.length ≤ Γ.length + a by omega), Nat.add_sub_cancel_left,
      List.take_take, Nat.min_self, List.map_append]
    exact htele₂ a x hx
  -- the rule's argument domains read as the context's
  have hdom₁ : ∀ zs : List V, zs.length < rr.arguments.length →
      (readTele acval E (place (Pkg.prefixLocals b ++ m.fields ++ rr.arguments) 0)
        (Pkg.prefixLocals b ++ m.fields).length rr.arguments ψ)[zs.length]?.map
          (interp V (consList zs (consList (xs ++ fs) ρ))) =
      (readTele acval E (place (Γ ++ rr.arguments) 0) Γ.length rr.arguments ψ)[zs.length]?.map
          (interp V (consList zs (consList (xs.take r.nP ++ fs.take i') ρ))) := by
    intro zs ha
    rw [readTele_getElem?, readTele_getElem?, List.getElem?_eq_getElem ha]
    simp only [Option.map_some]
    exact congrArg some (H1 zs _ (hgood₁ _ _ (List.getElem?_eq_getElem ha)))
  have hfit₁ : ∀ zs : List V, ∀ n, SpineFit (consList (xs ++ fs) ρ)
      ((readTele acval E (place (Pkg.prefixLocals b ++ m.fields ++ rr.arguments) 0)
        (Pkg.prefixLocals b ++ m.fields).length rr.arguments ψ).take n) zs →
      SpineFit (consList (xs.take r.nP ++ fs.take i') ρ)
        ((readTele acval E (place (Γ ++ rr.arguments) 0) Γ.length rr.arguments ψ).take n) zs := by
    intro zs n h
    refine (spineFit_congr_dom _ _ _ _ (by simp [readTele_length]) (fun ws hws => ?_) zs).mp h
    by_cases hw : ws.length < n ∧ ws.length < rr.arguments.length
    · rw [List.getElem?_take_of_lt hw.1, List.getElem?_take_of_lt hw.1]
      exact hdom₁ ws hw.2
    · have : ∀ (L : List Term), L.length = rr.arguments.length → (L.take n)[ws.length]? = none := by
        intro L hL; rw [List.getElem?_eq_none]; simp [hL]; omega
      rw [this _ (readTele_length ψ _ _), this _ (readTele_length ψ _ _)]; rfl
  apply lamTowerA_congr_dom
  · rw [readTele_length, hAslen, hlen]
  · intro zs hzs
    by_cases ha : zs.length < rr.arguments.length
    · have hx₂ : zs.length < xs₂.length := by omega
      obtain ⟨A, hA⟩ : ∃ A, As[zs.length]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hAread := hAs zs.length _ A (List.getElem?_eq_getElem hx₂) hA
      have hlev := hlevel zs.length zs (by simpa [List.length_take] using hfit₁ zs zs.length (by
        simpa using hzs))
      rw [consList_append (xs.take r.nP ++ fs.take i') zs ρ] at hlev
      have hAeq : readAt acval E (pushLocals (xs₂.take zs.length) (P.length + (Pkg.names b).length + i')
          (Pkg.holeLayout b view)) (P.length + (Pkg.names b).length + i' + zs.length) xs₂[zs.length].type ψ = A := by
        simp only [readAt, hAread, Option.getD_some]
      rw [hdom₁ zs ha, hlev, readTele_getElem?, List.getElem?_eq_getElem hx₂, hA]
      simp only [Option.map_some, Option.some.injEq]
      rw [← hAeq, H2 zs _ hx₂.le (hgood₂ _ _ (List.getElem?_eq_getElem hx₂))]
    · rw [List.getElem?_eq_none (by rw [readTele_length]; omega), List.getElem?_eq_none (by omega)]
      rfl
  · intro zs hzs
    simp only [List.nil_append]
    have hzl : zs.length = rr.arguments.length := by rw [hzs.length_eq, readTele_length]
    have hfitFull := hfit₁ zs rr.arguments.length (by
      rwa [List.take_of_length_le (l := readTele acval E (place (Pkg.prefixLocals b ++ m.fields ++ rr.arguments) 0)
        (Pkg.prefixLocals b ++ m.fields).length rr.arguments ψ) (by rw [readTele_length])])
    rw [List.take_of_length_le (l := readTele acval E (place (Γ ++ rr.arguments) 0) Γ.length rr.arguments ψ)
      (by rw [readTele_length])] at hfitFull
    obtain ⟨-, hargs⟩ := hresid zs hfitFull
    have hR : result = apps (.const rr.target b.block.levels) (arguments P ++ rr.indices) := hfam₁.2.2.1
    have hW : w = apps (.const rr.target b.block.levels) (arguments P ++ is) := hfam₂.2.2.1
    have hA := hargs rr.target b.block.levels (by rw [hR, getAppFn_apps_const]) (by rw [hW, getAppFn_apps_const])
    rw [hR, hW, getAppArgs_apps_const, getAppArgs_apps_const, List.map_append, List.map_append] at hA
    have hidx := (List.append_inj hA (by simp)).2
    have hres₁' := hres₁
    have hres₂' := hres₂
    rw [hR] at hres₁'
    rw [hW] at hres₂'
    have hts' := forall₂_some_map hts
    have hidxEq : rr.indices.map (fun e => interp V (consList zs (consList (xs ++ fs) ρ))
          (readAt acval E (place (Pkg.prefixLocals b ++ m.fields ++ rr.arguments) 0)
            ((Pkg.prefixLocals b ++ m.fields).length + rr.arguments.length) e ψ)) =
        ts.map (interp V (consList zs (consList (fs.take i') (consList hs (consList (xs.take r.nP) ρ))))) := by
      rw [hts', List.map_map]
      refine Eq.trans ?_ (Eq.trans (by simpa [consList_append] using hidx) ?_)
      · refine List.map_congr_left fun e he => ?_
        rw [← hzl, H1 zs e (by
          rw [List.take_of_length_le (by simp [hzl])]
          exact (good_apps_inv _ hres₁').2 e (List.mem_append_right _ he)), hzl]
        simp [consList_append]
      · refine List.map_congr_left fun e he => ?_
        have hzl₂ : zs.length = xs₂.length := by omega
        have h := H2 zs e hzl₂.le (by
          rw [hzl₂, List.take_of_length_le (le_refl _), List.take_of_length_le (by simp)]
          exact (good_apps_inv _ hres₂').2 e (List.mem_append_right _ he))
        rw [hzl₂, List.take_of_length_le (le_refl _)] at h
        simp only [Function.comp_apply, readAt] at h ⊢
        rw [h]
        simp [consList_append]
    rw [hidxEq]
    rfl

end Kernel.Proof.ModelConstruction
