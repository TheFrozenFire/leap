import Proof.Nbe.SpineElimFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Spine traversal preserves the source prefix in its evolving lazy type. -/
def SpineLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim → nbe.Engine → nbe.Head → Std.U32 →
      Bool → nbe.V → Option nbe.V → nbe.Ty → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → env.Environment → Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
        (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self h sp check t cur ty s s1 e e1 s2 s3 e2 out,
    f iter self h sp check t cur ty s s1 e e1 s2 s3 e2 = ok out →
    ∀ G Δ v ch es done rest tc, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) v (.neutral ch es) →
      (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v → es = done ++ rest →
      List.Forall₂ (fun x ce => Reads (Rd.ofEngine names self) .elim x ce ∧ ElimUseBT G (G.handles.val v) x)
        iter.remaining rest →
      TyRepBT W G Δ (Rd.ofEngine names self) (CVal.neutral ch es).Below (G.handles.val v) ty tc →
      CurRepBT (Rd.ofEngine names self) G (G.handles.val v) ch done cur →
      AtOrigin G (G.handles.val v) Δ (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch done tc) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
      (CVal.neutral ch es).LocalPrefix W n → TyPrefixBT W n (Rd.ofEngine names self) ty →
      PrefixPost W names n self (loopResultBT out)

/-- Splitting an elimination list splits its local-prefix bound. -/
theorem CElim.localPrefixAll_append_iff {W n xs ys} :
    CElim.LocalPrefixAll W n (xs ++ ys) ↔ CElim.LocalPrefixAll W n xs ∧ CElim.LocalPrefixAll W n ys := by
  induction xs with
  | nil => simp [CElim.LocalPrefixAll]
  | cons e xs ih => cases e <;> simp only [List.cons_append, CElim.LocalPrefixAll, ih] <;> tauto

/-- The generated spine loop composes elimination footprints and prefix interning through every exit. -/
theorem spine_type_loop_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (happ : NeutralAppBT W names)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (projection : ProjectionTypeFootprintContract W names (Proof.Core.projection_type fs))
    (loop : SpineLoopFootprintContract W names (Proof.Core.spine_type_loop fs)) :
    SpineLoopFootprintContract W names (Proof.Core.spine_type_loop (Proof.Core.body fs)) := by
  intro iter self h sp check t cur ty s s1 e e1 s2 s3 e2 out call
    G Δ v ch es done rest tc inv hv below usable esEq helims ht hcur trail n prefixes within withinTy
  dsimp only [Proof.Core.spine_type_loop, Proof.Core.body] at call
  change (do
    let (o, it) ← smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (ArrayT8.Insts.SmallvecArray nbe.Elim) iter
    match o with
    | none =>
      let (r, en) ← Proof.Core.ty_value fs self ty
      ok (Sum.inl (r, en))
    | some el =>
      let step ← spineElimStepBT fs self el it check cur ty
      spineContinueBT fs step h sp check t cur s s1 e e1 s2 s3 e2) = ok out at call
  rcases iter with ⟨xs⟩
  cases helims with
  | nil =>
    simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
    obtain ⟨⟨r, en⟩, materialized, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ty_value_state_footprint ih materialized inv ht below usable prefixes withinTy
  | @cons el ce xs rest' he helims =>
    simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at call
    obtain ⟨step, eliminated, call⟩ := bind_eq_ok call
    have scope : ScopedBy (CVal.neutral ch es).Below (.neutral ch done) := by
      intro k hk
      exact ⟨hk.1, (belowAll_appendBT.mp (esEq ▸ hk.2)).1⟩
    have scopeE : ∀ k, (CVal.neutral ch es).Below k → CElim.BelowAll k [ce] := by
      intro k hk
      have hr := (belowAll_appendBT.mp (esEq ▸ hk.2)).2
      cases ce with
      | app A => exact ⟨hr.1, trivial⟩
      | proj n i => trivial
    have splitPrefix := CElim.localPrefixAll_append_iff.mp (esEq ▸ within.2)
    have withinE : CElim.LocalPrefixAll W n [ce] := by
      cases ce <;> first | exact ⟨splitPrefix.2.1, trivial⟩ | trivial
    have safe := spineElimStep_footprint ih tyPi piApply checked conv projection eliminated inv he.1 he.2
      scope scopeE ht hcur trail below usable prefixes ⟨within.1, splitPrefix.1⟩ withinE withinTy
    have semantic := spineElimStep_specBT ih eliminated inv he.1 he.2 scope scopeE ht hcur trail below usable
    cases step with
    | inr result =>
      simp only [spineContinueBT, bind_ok] at call
      cases Result.ok_injective call
      exact safe
    | inl step =>
      rcases step with ⟨en1, ty1, it, el1⟩
      obtain ⟨sameIter, sameElim, G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := semantic
      subst it
      subst el1
      obtain ⟨tc1, ht1, trail1⟩ := typed1 () rfl
      have origin1 : G1.handles.val v = G.handles.val v := ghost1.valBT hv
      have hv1 := hv.mono growth1
      have usable1 : G1.UsableVal Δ1 v := by
        change (G1.handles.val v).Allows Δ1
        rw [origin1]
        exact frame1.usable usable
      have esEq1 : es = (done ++ [ce]) ++ rest' := by simpa [List.append_assoc] using esEq
      have helims1 := elims_monoBT helims ghost1 growth1
      have next (cur1 : Option nbe.V) (hcur1 : CurRepBT (Rd.ofEngine names en1) G1
          (G.handles.val v) ch (done ++ [ce]) cur1)
          (called : Proof.Core.spine_type_loop fs ⟨xs⟩ en1 h sp check t cur1 ty1 s s1 e e1 s2 s3 e2 = ok out) :
          PrefixPost W names n self (loopResultBT out) := by
        rw [← origin1] at ht1 hcur1 trail1 helims1
        obtain ⟨foot, prefixes2, result2⟩ := loop _ en1 h sp check t cur1 ty1
          s s1 e e1 s2 s3 e2 out called G1 Δ1 v ch es (done ++ [ce]) rest' tc1 inv1 hv1
          (frame1.depth ▸ below) usable1 esEq1 helims1 ht1 hcur1 trail1 n safe.2.1 within safe.2.2
        exact ⟨safe.1.trans foot, prefixes2, result2⟩
      cases cur with
      | none =>
        simp only [spineContinueBT, Aeneas.Std.uncurry, bind_ok] at call
        exact next none trivial call
      | some c =>
        simp only [spineContinueBT, Aeneas.Std.uncurry, bind_ok, Aeneas.Std.bind_assoc] at call
        obtain ⟨⟨c1, en2⟩, interned, called⟩ := bind_eq_ok call
        have hcur0 := hcur.monoBT ghost1 growth1
        have he1 := he.1.mono growth1
        have originE1 : ElimUseBT G1 (G.handles.val v) el := by
          cases he.1 with
          | app ha => change (G1.handles.val _).Refines _; rw [ghost1.valBT ha]; exact he.2
          | proj => trivial
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, typed2⟩ := happ en1 c el c1 en2 G1 Δ1 ch done ce _
          interned inv1 hcur0.1 he1 hcur0.2 originE1 (frame1.usable usable)
        obtain ⟨readC, originC⟩ := typed2 c1 rfl
        have origin2 : G2.handles.val v = G.handles.val v := (ghost1.trans ghost2 growth1).valBT hv
        have ht2 := ht1.monoBT ghost2 frame2 growth2
        have trail2 := (trail1.growPredBT ghost2.locals (fun _ _ hf h => h.locals_mono hf)).frameBT frame2
        have helims2 := elims_monoBT helims1 ghost2 growth2
        rw [← origin2] at ht2 trail2 helims2 originC
        obtain ⟨foot3, prefixes3, result3⟩ := loop _ en2 h sp check t (some c1) ty1
          s s1 e e1 s2 s3 e2 out called G2 Δ2 v ch es (done ++ [ce]) rest' tc1 inv2 (hv1.mono growth2)
          ((frame1.trans frame2).depth ▸ below) (by
            change (G2.handles.val v).Allows Δ2
            rw [origin2]
            exact (frame1.trans frame2).usable usable)
          esEq1 helims2 ht2 ⟨readC, originC⟩ trail2 n inv2.prefixes within (safe.2.2.mono growth2)
        exact ⟨(safe.1.trans ((NeedsBE.neutralAppFootprint_spec _ _ _ _ _ interned).mono (Nat.zero_le n))).trans foot3,
          prefixes3, result3⟩

/-- Typing a neutral preserves every source prefix containing its head and eliminations. -/
def SpineTypeFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey) (check : Bool)
    (f : nbe.Engine → nbe.Head → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self h sp out, f self h sp = ok out → ∀ G Δ v ch es,
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .head h ch → Reads (Rd.ofEngine names self) .spine sp es →
    (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (CVal.neutral ch es).LocalPrefix W n →
    PrefixPost W names n self out

/-- Reconstituting a neutral head allocates no term-level local. -/
theorem head_value_local_ids {self self' : nbe.Engine} {head v}
    (call : nbe.Engine.head_value self head = ok (v, self')) : self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.head_value at call
  cases head with
  | Var level ty => exact fresh_local_ids call
  | Local lid =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  | Const constant levels cls =>
    unfold nbe.Engine.constant at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨hit, _, call⟩ := bind_eq_ok call
    cases hit with
    | some cached => cases Result.ok_injective call; rfl
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, en⟩, pushed, call⟩ := bind_eq_ok call
      obtain ⟨_, _, _, rfl⟩ := push_structure pushed
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
      · cases Result.ok_injective call
        rfl

/-- The initialized spine traversal inherits the typed head and the original neutral's prefix. -/
theorem spineFinish_footprint {W names fs}
    (loop : SpineLoopFootprintContract W names (Proof.Core.spine_type_loop fs))
    {self h sp check t cur nodes metas env prior out G Δ v ch es T n}
    (call : spineFinishBT fs self h sp check t cur nodes metas env prior = ok out)
    (inv : Inv W G Δ names self) (hv : (Rd.ofEngine names self).slotVal v = some (.Neutral h sp))
    (hh : Reads (Rd.ofEngine names self) .head h ch) (hsp : Reads (Rd.ofEngine names self) .spine sp es)
    (below : (CVal.neutral ch es).Below Δ.depth) (usable : G.UsableVal Δ v)
    (ht : ReadsVal (Rd.ofEngine names self) t T) (scopeT : ScopedBy (CVal.neutral ch es).Below T)
    (originT : (G.handles.val t).Refines (G.handles.val v))
    (hcur : CurRepBT (Rd.ofEngine names self) G (G.handles.val v) ch [] cur)
    (hhead : AtOrigin G (G.handles.val v) Δ fun Δ'' => Derives W Δ'' (.headTy (if check then .full else .io) ch T))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (within : (CVal.neutral ch es).LocalPrefix W n) (withinT : T.LocalPrefix W n) :
    PrefixPost W names n self out := by
  unfold spineFinishBT at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨elims, eliminated, call⟩ := bind_eq_ok call
  have her := neutralElims_of_invBT W names self view v h sp es elims G Δ viewed eliminated inv hv hsp
  obtain ⟨iter, iterated, call⟩ := bind_eq_ok call
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter] at iterated
  cases Result.ok_injective iterated
  obtain ⟨res, called, call⟩ := bind_eq_ok call
  have safe := loop _ self h sp check t cur (.Value t) nodes metas env prior self.nodes self.meta self.env
    res called G Δ v ch es [] es (.value T) inv (.neutral hv hh hsp) below usable rfl her
    (.value ht scopeT originT) hcur (hhead.mono fun _ h => .start h) n prefixes within ⟨T, ht, withinT⟩
  cases res with
  | inl r => cases Result.ok_injective call; exact safe
  | inr r => cases Result.ok_injective call; exact safe

/-- Creating the optional projection prefix retains its represented head and typed-head prefix. -/
theorem spineRest_footprint {W names fs}
    (headValue : HeadValueBT W names)
    (loop : SpineLoopFootprintContract W names (Proof.Core.spine_type_loop fs))
    {self h sp check t env out G Δ v ch es T n}
    (call : spineRestBT fs self h sp check t env = ok out)
    (inv : Inv W G Δ names self) (hv : (Rd.ofEngine names self).slotVal v = some (.Neutral h sp))
    (hh : Reads (Rd.ofEngine names self) .head h ch) (hsp : Reads (Rd.ofEngine names self) .spine sp es)
    (below : (CVal.neutral ch es).Below Δ.depth) (usable : G.UsableVal Δ v)
    (ht : ReadsVal (Rd.ofEngine names self) t T) (scopeT : ScopedBy (CVal.neutral ch es).Below T)
    (originT : (G.handles.val t).Refines (G.handles.val v))
    (hhead : AtOrigin G (G.handles.val v) Δ fun Δ'' => Derives W Δ'' (.headTy (if check then .full else .io) ch T))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (within : (CVal.neutral ch es).LocalPrefix W n) (withinT : T.LocalPrefix W n) :
    PrefixPost W names n self out := by
  unfold spineRestBT at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  obtain ⟨proj, projected, call⟩ := bind_eq_ok call
  obtain ⟨⟨en, cur⟩, created, call⟩ := bind_eq_ok call
  cases proj with
  | false =>
    cases Result.ok_injective created
    exact spineFinish_footprint loop call inv hv hh hsp below usable ht scopeT originT trivial hhead prefixes within withinT
  | true =>
    obtain ⟨⟨c, en1⟩, interned, created⟩ := bind_eq_ok created
    cases Result.ok_injective created
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := headValue self h c _ G Δ v ch interned inv hh
      (inv.slotOriginsBT hv).2.2 ⟨below.1, trivial⟩ usable
    obtain ⟨C, hC, scopeC, originC, codeC⟩ := typed1 c rfl
    have eq := codeC.here inv1.current (frame1.usable usable)
    subst C
    have read : ReadsVal (Rd.ofEngine names self) v (.neutral ch es) := .neutral hv hh hsp
    have head1 := (hhead.grow ghost1.locals).frameBT frame1
    have origin1 : G1.handles.val v = G.handles.val v := ghost1.valBT read
    obtain ⟨foot, prefixes2, result2⟩ := spineFinish_footprint loop call inv1 (growth1.vals _ _ hv)
      (hh.mono growth1) (hsp.mono growth1) (frame1.depth ▸ below)
      (by change (G1.handles.val v).Allows Δ1; rw [origin1]; exact frame1.usable usable)
      (ht.mono growth1) scopeT (by rw [ghost1.valBT ht, origin1]; exact originT)
      ⟨hC, by rw [origin1]; exact originC⟩ (by rwa [origin1]) inv1.prefixes within withinT
    exact ⟨(LocalFootprint.of_eq (congrArg (·.contents) (head_value_local_ids interned))).trans foot, prefixes2, result2⟩

/-- The spine entry composes the requested head-typing grade with its prefix-bounded traversal. -/
theorem spine_type_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (headValue : HeadValueBT W names)
    (loop : SpineLoopFootprintContract W names (Proof.Core.spine_type_loop fs)) :
    ∀ check, SpineTypeFootprintContractBT W names check
      (fun self h sp => Proof.Core.spine_type (Proof.Core.body fs) self h sp check) := by
  intro check self h sp out call G Δ v ch es inv hv hh hsp below usable n prefixes within
  have ha : ReadsVal (Rd.ofEngine names self) v (.neutral ch es) := .neutral hv hh hsp
  have origins := (inv.slotOriginsBT hv).2.2
  dsimp only [Proof.Core.spine_type, Proof.Core.body] at call
  obtain ⟨start, started, call⟩ := bind_eq_ok call
  cases check with
  | false =>
    obtain ⟨⟨r, en⟩, typed, started⟩ := bind_eq_ok started
    have semantic : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
        ValOut (CVal.neutral ch []).Below (G.handles.val v)
          (fun Δ'' T => Derives W Δ'' (.headTy .io ch T)) Δ' G') := by
      exact ih.head_type self h _ typed G Δ ch v inv hh ⟨below.1, trivial⟩ origins usable
    have safe : PrefixPost W names n self (r, en) := by
      exact ih.head_type_footprint self h _ typed G Δ ch v inv hh ⟨below.1, trivial⟩ origins usable n prefixes within.1
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := semantic
    cases r with
    | Err err =>
      cases Result.ok_injective started
      cases Result.ok_injective call
      exact ⟨safe.1, safe.2.1, fun _ he => by cases he⟩
    | Ok t =>
      cases Result.ok_injective started
      obtain ⟨T, hT, scopeT, originT, codeT⟩ := result1 t rfl
      obtain ⟨T', hT', withinT⟩ := safe.2.2 t rfl
      cases Reads.functional hT' hT
      have origin1 : G1.handles.val v = G.handles.val v := ghost1.valBT ha
      obtain ⟨foot, prefixes2, result2⟩ := spineRest_footprint headValue loop call inv1
        (growth1.vals _ _ hv) (hh.mono growth1) (hsp.mono growth1) (frame1.depth ▸ below)
        (by change (G1.handles.val v).Allows Δ1; rw [origin1]; exact frame1.usable usable)
        hT (fun k hk => scopeT k ⟨hk.1, trivial⟩) (by rw [origin1]; exact originT) (by rwa [origin1])
        safe.2.1 within withinT
      exact ⟨safe.1.trans foot, prefixes2, result2⟩
  | true =>
    obtain ⟨⟨r, en⟩, typed, started⟩ := bind_eq_ok started
    have semantic : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
        ValOut (CVal.neutral ch []).Below (G.handles.val v)
          (fun Δ'' T => Derives W Δ'' (.headTy .full ch T)) Δ' G') := by
      exact ih.checked_head_type self h _ typed G Δ ch v inv hh ⟨below.1, trivial⟩ origins usable
    have safe : PrefixPost W names n self (r, en) := by
      exact ih.checked_head_type_footprint self h _ typed G Δ ch v inv hh ⟨below.1, trivial⟩ origins usable n prefixes within.1
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := semantic
    cases r with
    | Err err =>
      cases Result.ok_injective started
      cases Result.ok_injective call
      exact ⟨safe.1, safe.2.1, fun _ he => by cases he⟩
    | Ok t =>
      cases Result.ok_injective started
      obtain ⟨T, hT, scopeT, originT, codeT⟩ := result1 t rfl
      obtain ⟨T', hT', withinT⟩ := safe.2.2 t rfl
      cases Reads.functional hT' hT
      have origin1 : G1.handles.val v = G.handles.val v := ghost1.valBT ha
      obtain ⟨foot, prefixes2, result2⟩ := spineRest_footprint headValue loop call inv1
        (growth1.vals _ _ hv) (hh.mono growth1) (hsp.mono growth1) (frame1.depth ▸ below)
        (by change (G1.handles.val v).Allows Δ1; rw [origin1]; exact frame1.usable usable)
        hT (fun k hk => scopeT k ⟨hk.1, trivial⟩) (by rw [origin1]; exact originT) (by rwa [origin1])
        safe.2.1 within withinT
      exact ⟨safe.1.trans foot, prefixes2, result2⟩

end Kernel.Proof.Nbe
