import Proof.Nbe.TypeDescriptorFootprintBT
import Proof.Nbe.TypingSpineLoopBT
import Proof.Nbe.FamilyFootprint
import Proof.Nbe.FootprintNeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Spine argument checking keeps the common prefix through domain lookup, typing and conversion. -/
theorem spineArgStep_footprint {W names fs} (ih : CoreSpec W names fs)
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    {self p a check iter out G Δ P A key o n}
    (call : spineArgStepBT fs self p a check iter = ok out)
    (inv : Inv W G Δ names self) (hp : PiReadsBT (Rd.ofEngine names self) p P)
    (scopeP : ScopedBy key P) (originP : (piOriginBT G p).Refines o)
    (captures : PiCapturesBT W o P) (terms : PiTermScopedBT W Δ p)
    (ha : ReadsVal (Rd.ofEngine names self) a A) (scopeA : ScopedBy key A)
    (originA : (G.handles.val a).Refines o) (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (withinP : P.LocalPrefix W n) (withinA : A.LocalPrefix W n) :
    LocalFootprint n self (match out with | .inl (en, _) => en | .inr result => result.2) ∧
      StorePrefixInv W (Rd.ofEngine names (match out with | .inl (en, _) => en | .inr result => result.2)) := by
  unfold spineArgStepBT at call
  cases check with
  | false => cases Result.ok_injective call; exact ⟨.refl _ _, prefixes⟩
  | true =>
    simp only [ite_true] at call
    obtain ⟨⟨r1, en1⟩, domain, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, result1⟩ := pi_domain_state_footprint ih domain inv hp scopeP originP captures terms
      depth usable prefixes withinP
    cases r1 with
    | Err err =>
      try simp only [Aeneas.Std.uncurry, bind_ok] at call
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1⟩
    | Ok d =>
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ :=
        pi_domain_stateBT ih domain inv hp scopeP originP captures terms depth usable
      obtain ⟨D, hD, scopeD, originD, _⟩ := typed1 d rfl
      obtain ⟨D', hD', withinD⟩ := result1 d rfl
      cases Reads.functional hD' hD
      try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at call
      obtain ⟨⟨r2, en2⟩, typed, call⟩ := bind_eq_ok call
      have argUse : G1.UsableVal Δ1 a := by
        change (G1.handles.val a).Allows Δ1
        rw [ghost1.valBT ha]
        exact originA _ (frame1.usable usable)
      obtain ⟨foot2, prefixes2, result2⟩ := checked en1 a _ typed G1 Δ1 A inv1 (ha.mono growth1)
        (scopeA _ (frame1.depth ▸ depth)) argUse n prefixes1 withinA
      have foot02 := foot1.trans foot2
      cases r2 with
      | Err err =>
        try simp only [bind_ok] at call
        cases Result.ok_injective call
        exact ⟨foot02, prefixes2⟩
      | Ok actual =>
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, typed2⟩ := (ih.checked_type.exact) en1 a _ typed G1 Δ1 A
          inv1 (ha.mono growth1) (scopeA _ (frame1.depth ▸ depth)) argUse
        obtain ⟨TA, hTA, scopeTA, originTA, _⟩ := typed2 actual rfl
        obtain ⟨TA', hTA', withinTA⟩ := result2 actual rfl
        cases Reads.functional hTA' hTA
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨r3, en3⟩, compared, call⟩ := bind_eq_ok call
        have domUse : G2.UsableVal Δ2 d := by
          change (G2.handles.val d).Allows Δ2
          rw [ghost2.valBT hD]
          exact originD _ ((frame1.trans frame2).usable usable)
        obtain ⟨foot3, prefixes3⟩ := conv en2 d actual _ compared G2 Δ2 D TA inv2 (hD.mono growth2) hTA
          (scopeD _ ((frame1.trans frame2).depth ▸ depth))
          (scopeTA _ (scopeA _ ((frame1.trans frame2).depth ▸ depth))) domUse
          (originTA _ (frame2.usable argUse)) n prefixes2 withinD withinTA
        have foot03 := foot02.trans foot3
        cases r3 with
        | Err err =>
          try simp only [bind_ok] at call
          cases Result.ok_injective call
          exact ⟨foot03, prefixes3⟩
        | Ok answer =>
          cases answer with
          | false =>
            try simp only [] at call
            obtain ⟨res, herr, call⟩ := bind_eq_ok call
            obtain ⟨err, _, herr⟩ := bind_eq_ok herr
            cases Result.ok_injective herr
            try simp only [bind_ok] at call
            cases Result.ok_injective call
            exact ⟨foot03, prefixes3⟩
          | true =>
            try simp only [bind_ok, ite_true] at call
            cases Result.ok_injective call
            exact ⟨foot03, prefixes3⟩

/-- Projection typing preserves the common prefix of its subject and subject type. -/
def ProjectionTypeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → U32 → U32 → Bool →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ decl field check, Val2FootprintContract W names (fun self s t => f self s t decl field check)

/-- One elimination preserves its lazy type and subject prefix through application or projection. -/
theorem spineElimStep_footprint {W names fs} (ih : CoreSpec W names fs)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (projection : ProjectionTypeFootprintContract W names (Proof.Core.projection_type fs))
    {self e ce iter check cur ty out G Δ key o ch done tc n}
    (call : spineElimStepBT fs self e iter check cur ty = ok out)
    (inv : Inv W G Δ names self) (he : Reads (Rd.ofEngine names self) .elim e ce)
    (originE : ElimUseBT G o e) (scope : ScopedBy key (.neutral ch done))
    (scopeE : ∀ k, key k → CElim.BelowAll k [ce])
    (ht : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hcur : CurRepBT (Rd.ofEngine names self) G o ch done cur)
    (trail : AtOrigin G o Δ (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch done tc))
    (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (within : (CVal.neutral ch done).LocalPrefix W n)
    (withinE : CElim.LocalPrefixAll W n [ce]) (withinTy : TyPrefixBT W n (Rd.ofEngine names self) ty) :
    match out with
    | .inl (en, ty', _, _) => LocalFootprint n self en ∧ StorePrefixInv W (Rd.ofEngine names en) ∧
        TyPrefixBT W n (Rd.ofEngine names en) ty'
    | .inr result => PrefixPost W names n self result := by
  unfold spineElimStepBT at call
  cases he with
  | @app a A ha =>
    try simp only [Aeneas.Std.uncurry] at call
    obtain ⟨⟨r1, en1⟩, viewed, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, result1⟩ := ty_pi_state_footprint tyPi viewed inv ht depth usable prefixes withinTy
    cases r1 with
    | Err err =>
      try simp only [uncurry_apply_pair, bind_ok] at call
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
    | Ok p =>
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := ty_pi_stateBT ih viewed inv ht depth usable
      obtain ⟨P, hP, scopeP, originP, _, captures, terms⟩ := typed1 p rfl
      obtain ⟨P', hP', withinP⟩ := result1 p rfl
      cases PiReadsBT.functional hP' hP
      try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at call
      obtain ⟨arg, checkedArg, call⟩ := bind_eq_ok call
      have originA : (G1.handles.val a).Refines o := by rw [ghost1.valBT ha]; exact originE
      have scopeA : ScopedBy key A := fun k hk => (scopeE k hk).1
      have argSafe := spineArgStep_footprint ih checked conv checkedArg inv1 hP scopeP originP captures terms
        (ha.mono growth1) scopeA originA (frame1.depth ▸ depth) (frame1.usable usable)
        prefixes1 withinP withinE.1
      have argSemantic := spineArgStep_specBT ih checkedArg inv1 hP scopeP originP captures terms
        (ha.mono growth1) scopeA originA (frame1.depth ▸ depth) (frame1.usable usable)
      cases arg with
      | inr result =>
        try simp only [bind_ok] at call
        cases Result.ok_injective call
        exact ⟨foot1.trans argSafe.1, argSafe.2, fun v hv => by
          obtain ⟨_, _, _, _, _, _, bad⟩ := argSemantic
          exact (bad v hv).elim⟩
      | inl arg =>
        rcases arg with ⟨en2, it⟩
        obtain ⟨sameIter, G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := argSemantic
        subst it
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨r3, en3⟩, applied, call⟩ := bind_eq_ok call
        have originP2 : (piOriginBT G2 p).Refines o := by rw [hP.originBT ghost2]; exact originP
        have originA2 : (G2.handles.val a).Refines o := by rw [ghost2.valBT (ha.mono growth1)]; exact originA
        obtain ⟨foot3, prefixes3, result3⟩ := pi_apply_state_footprint piApply applied inv2 (hP.monoBT growth2)
          scopeP originP2 (ha.mono (growth1.trans growth2)) scopeA originA2
          ((frame1.trans frame2).depth ▸ depth) ((frame1.trans frame2).usable usable)
          argSafe.2 withinP withinE.1
        cases r3 with
        | Err err =>
          try simp only [bind_ok] at call
          cases Result.ok_injective call
          exact ⟨(foot1.trans argSafe.1).trans foot3, prefixes3, fun _ he => by cases he⟩
        | Ok ty' =>
          try simp only [bind_ok] at call
          cases Result.ok_injective call
          exact ⟨(foot1.trans argSafe.1).trans foot3, prefixes3, result3 ty' rfl⟩
  | @proj decl field =>
    cases cur with
    | none => simp [core.option.Option.expect, ofOption] at call
    | some c =>
      try simp only [core.option.Option.expect, ofOption, bind_ok] at call
      obtain ⟨⟨r1, en1⟩, materialized, call⟩ := bind_eq_ok call
      obtain ⟨foot1, prefixes1, result1⟩ := ty_value_state_footprint ih materialized inv ht depth usable prefixes withinTy
      cases r1 with
      | Err err =>
        try simp only [uncurry_apply_pair, bind_ok] at call
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
      | Ok t =>
        obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := ty_value_stateBT ih materialized inv ht depth usable
        obtain ⟨T, hT, scopeT, originT, _⟩ := typed1 t rfl
        obtain ⟨T', hT', withinT⟩ := result1 t rfl
        cases Reads.functional hT' hT
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨r2, en2⟩, projected, call⟩ := bind_eq_ok call
        have subjectUse : G1.UsableVal Δ1 c := by
          change (G1.handles.val c).Allows Δ1
          rw [ghost1.valBT hcur.1]
          exact hcur.2 _ (frame1.usable usable)
        obtain ⟨foot2, prefixes2, result2⟩ := projection decl field check en1 c t _ projected G1 Δ1
          (.neutral ch done) T inv1 (hcur.1.mono growth1) hT (scope _ (frame1.depth ▸ depth))
          (scopeT _ (frame1.depth ▸ depth)) subjectUse (originT _ (frame1.usable usable)) n prefixes1 within withinT
        cases r2 with
        | Err err =>
          try simp only [bind_ok] at call
          cases Result.ok_injective call
          exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
        | Ok t' =>
          try simp only [bind_ok] at call
          cases Result.ok_injective call
          exact ⟨foot1.trans foot2, prefixes2, result2 t' rfl⟩

end Kernel.Proof.Nbe
