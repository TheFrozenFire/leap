import Proof.Nbe.TypingStringBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1048576

/-- Materialization persists when local declarations grow. -/
theorem MaterializesBT.locals_mono {W Δ Δ' tc T} (h : MaterializesBT W Δ tc T)
    (hf : FrameExtends Δ Δ') : MaterializesBT W Δ' tc T := by
  cases tc with
  | value A => exact h
  | term σ e => exact Derives.locals_mono h hf

/-- Instantiation results persist when local declarations grow. -/
theorem InstResultBT.locals_mono {W Δ Δ' P a tc} (h : InstResultBT W Δ P a tc)
    (hf : FrameExtends Δ Δ') : InstResultBT W Δ' P a tc := by
  cases h with
  | value hi => exact .value (hi.locals_mono hf)
  | term => exact .term

/-- Spine argument checks persist when local declarations grow. -/
theorem SpineArgBT.locals_mono {W Δ Δ' g P a} (h : SpineArgBT W Δ g P a)
    (hf : FrameExtends Δ Δ') : SpineArgBT W Δ' g P a := by
  intro hg
  obtain ⟨D, ta, hd, ht, hc⟩ := h hg
  exact ⟨D, ta, hd.locals_mono hf, ht.locals_mono hf, hc.imp (·.locals_mono hf) (·.locals_mono hf)⟩

/-- A neutral's checked traversal prefix persists when local declarations grow. -/
theorem SpineTrailBT.locals_mono {W Δ Δ' g h done tc} (ht : SpineTrailBT W Δ g h done tc)
    (hf : FrameExtends Δ Δ') : SpineTrailBT W Δ' g h done tc := by
  induction ht with
  | start hh => exact .start (hh.locals_mono hf)
  | app _ hm hw hi ha hr ih =>
    exact .app ih (hm.locals_mono hf) (hw.locals_mono hf) hi (ha.locals_mono hf) (hr.locals_mono hf)
  | proj _ hm hp ih => exact .proj ih (hm.locals_mono hf) (hp.locals_mono hf)

/-- Origin evidence for any locally monotone predicate survives ghost growth. -/
theorem AtOrigin.growPredBT {G G' o Δ P} (hg : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ P) (hm : ∀ Δ Δ', FrameExtends Δ Δ' → P Δ → P Δ') :
    AtOrigin G' o Δ P := by
  intro Δ'' hc ho hp hs
  apply hm (Δ''.restrictTo G.locals) Δ''
  · refine ⟨rfl, fun i l hl => ?_⟩
    rw [hc]; exact hg _ _ _ hl
  · exact h _ rfl (by cases o <;> exact ho) hp hs

/-- Pending Π bodies materialize by the ordinary Π instantiation rule. -/
theorem InstResultBT.materializes {W Δ P a tc T} (h : InstResultBT W Δ P a tc)
    (hm : MaterializesBT W Δ tc T) : InstD W Δ P a T := by
  cases h with
  | value hi => cases hm; exact hi
  | term => exact .instPi hm

private theorem spine_append_auxBT {W Δ f} (h : Derives W Δ f) :
    ∀ g ch pref T xs U ys V, f = .spine g (.neutral ch pref) T xs U →
      Derives W Δ (.spine g (.neutral ch (pref ++ xs)) U ys V) →
      Derives W Δ (.spine g (.neutral ch pref) T (xs ++ ys) V) := by
  induction h <;> intro g ch pref T xs U ys V he ht <;> cases he
  · simpa using ht
  · rename_i hw hi hinst hsp ihw ihi ih
    exact .spineAppIO hw hi hinst (by
      apply ih _ _ _ _ _ _ _ _ rfl
      simpa [CVal.snoc, List.append_assoc] using ht)
  · rename_i hw hi hd ha hc hc' hinst hsp ihw ihd iha ihc ihc' ihi ih
    exact .spineAppFull hw hi hd ha hc hc' hinst (by
      apply ih _ _ _ _ _ _ _ _ rfl
      simpa [CVal.snoc, List.append_assoc] using ht)
  · rename_i hp hsp ihp ih
    exact .spineProj hp (by
      apply ih _ _ _ _ _ _ _ _ rfl
      simpa [CVal.snoc, List.append_assoc] using ht)

/-- Adjacent typed spine segments compose. -/
theorem Derives.spine_appendBT {W Δ g ch pref T xs U ys V}
    (h : Derives W Δ (.spine g (.neutral ch pref) T xs U))
    (ht : Derives W Δ (.spine g (.neutral ch (pref ++ xs)) U ys V)) :
    Derives W Δ (.spine g (.neutral ch pref) T (xs ++ ys) V) :=
  spine_append_auxBT h _ _ _ _ _ _ _ _ rfl ht

/-- Materializing a checked traversal prefix supplies the complete spine derivation. -/
theorem SpineTrailBT.materializes {W Δ g ch done tc T}
    (h : SpineTrailBT W Δ g ch done tc) (hm : MaterializesBT W Δ tc T) :
    ∃ T0, Derives W Δ (.headTy g ch T0) ∧ Derives W Δ (.spine g (.neutral ch []) T0 done T) := by
  induction h generalizing T with
  | start hh => cases hm; exact ⟨_, hh, .spineNil⟩
  | @app done tc U P a result ht hmat hw hi ha hr ih =>
    obtain ⟨T0, hh, hs⟩ := ih hmat
    have hinst := hr.materializes hm
    refine ⟨T0, hh, ?_⟩
    apply hs.spine_appendBT
    cases g with
    | io => exact .spineAppIO hw hi hinst .spineNil
    | full =>
      obtain ⟨D, ta, hd, hta, hc⟩ := ha rfl
      obtain ⟨_, hc₁, hc₂⟩ := ConvD.oriented hc
      exact .spineAppFull hw hi hd hta hc₁ hc₂ hinst .spineNil
  | proj ht hmat hp ih =>
    cases hm
    obtain ⟨T0, hh, hs⟩ := ih hmat
    exact ⟨T0, hh, hs.spine_appendBT (.spineProj hp .spineNil)⟩

/-- A call preserves the local origin of a captured term. -/
theorem termOrigin_frameBT {W Δ Δ' e} (hf : FrameGrows Δ Δ') :
    termOrigin W Δ' e = termOrigin W Δ e := by
  unfold termOrigin
  split <;> simp_all [hf.context]

/-- A syntactic Π keeps its term bound across frame growth. -/
theorem PiTermScopedBT.frameBT {W Δ Δ' p} (h : PiTermScopedBT W Δ p)
    (hf : FrameGrows Δ Δ') : PiTermScopedBT W Δ' p := by
  cases p <;> simp_all [PiTermScopedBT, hf.termLocals]

/-- Runtime type representations persist across an evaluator call. -/
theorem TyRepBT.monoBT {W G G' Δ Δ' R R' key o ty tc}
    (h : TyRepBT W G Δ R key o ty tc) (hg : GhostExtends G G' R)
    (hf : FrameGrows Δ Δ') (hs : StoreExtends R R') : TyRepBT W G' Δ' R' key o ty tc := by
  cases h with
  | value hr hsc ho => exact .value (hr.mono hs) hsc (by rw [hg.valBT hr]; exact ho)
  | term hr hsc ho hterms =>
    refine TyRepBT.term (hr.mono hs) hsc ?_ (by rw [hf.termLocals]; exact hterms)
    change ((G'.handles.env _).join (termOrigin W Δ' _)).Refines o
    rw [hg.envBT hr, termOrigin_frameBT hf]
    exact ho

/-- Optional neutral-prefix readings persist across an evaluator call. -/
theorem CurRepBT.monoBT {R R' G G' o ch done cur} (h : CurRepBT R G o ch done cur)
    (hg : GhostExtends G G' R) (hs : StoreExtends R R') : CurRepBT R' G' o ch done cur := by
  cases cur with
  | none => trivial
  | some c => exact ⟨h.1.mono hs, by rw [hg.valBT h.1]; exact h.2⟩

/-- Materializing a represented runtime type retains its scoping and exact
captured evaluation. -/
theorem ty_value_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self ty out G Δ tc key o} (h : Proof.Core.ty_value fs self ty = ok out)
    (hi : Inv W G Δ names self) (hr : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut key o (fun Δ'' T => MaterializesBT W Δ'' tc T) Δ' G') := by
  cases hr with
  | value hv hsc ho =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_value.1 self _ out h G Δ _ hi hv (hsc _ hk) (ho _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hv' => ?_⟩
    obtain ⟨T, hT, hscT, hut, hat⟩ := hq1 v hv'
    exact ⟨T, hT, fun k hk => hscT k (hsc k hk), hut.trans ho, hat.restrict ho⟩
  | term he hsc ho hterms =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_value.2.1 self _ _ out h G Δ _ hi he (hsc _ hk)
      ((LocalOrigin.Refines.join_left _ _).trans ho _ hu) hterms
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hv' => ?_⟩
    obtain ⟨T, hT, hscT, hut, hat⟩ := hq1 v hv'
    exact ⟨T, hT, fun k hk => hscT k (hsc k hk), hut.trans ho, hat.restrict ho⟩

/-- Viewing a represented runtime type as a Π retains materialization and
weak-head evidence together with captured-term dependencies. -/
theorem ty_pi_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self ty out G Δ tc key o} (h : Proof.Core.ty_pi fs self ty = ok out)
    (hi : Inv W G Δ names self) (hr : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      PiOutBT W key o (fun Δ'' P => ∃ T, MaterializesBT W Δ'' tc T ∧ WhnfD W Δ'' T P) Δ' G') := by
  cases hr with
  | @value v A hv hsc ho =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_pi.1 self v out h G Δ A hi hv (hsc _ hk) (ho _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun p hp => ?_⟩
    obtain ⟨P, hP, hscP, hup, hat, hcap, hscTerms⟩ := hq1 p hp
    exact ⟨P, hP, fun k hk => hscP k (hsc k hk), hup.trans ho,
      (hat.restrict ho).mono (fun _ hw => ⟨A, rfl, hw⟩), hcap.refines ho, hscTerms⟩
  | @term env e σ he hsc ho hterms =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_pi.2 self env e out h G Δ σ hi he (hsc _ hk)
      ((LocalOrigin.Refines.join_left _ _).trans ho _ hu) hterms
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun p hp => ?_⟩
    obtain ⟨P, hP, hscP, hup, hat, hcap, hscTerms⟩ := hq1 p hp
    exact ⟨P, hP, fun k hk => hscP k (hsc k hk), hup.trans ho, hat.restrict ho, hcap.refines ho, hscTerms⟩

/-- A represented Π view returns its domain with the enclosing neutral's
scoping and origin. -/
theorem pi_domain_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self p out G Δ P key o} (h : Proof.Core.pi_domain fs self p = ok out)
    (hi : Inv W G Δ names self) (hr : PiReadsBT (Rd.ofEngine names self) p P)
    (hsc : ScopedBy key P) (ho : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hterms : PiTermScopedBT W Δ p)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' => ValOut key o (fun Δ'' D => Derives W Δ'' (.dom P D)) Δ' G') := by
  cases hr with
  | @term env d b σ he =>
    have hoe : (G.termOrigin W Δ env d).Refines o := LocalOrigin.Refines.join ho
      (termOrigin_refines hu (fun hf => hcap (Or.inl hf)))
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.pi_domain.1 b).1 self env d out h G Δ σ hi he (hsc _ hk) (ho _ hu) hterms.1
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hv => ?_⟩
    obtain ⟨D, hD, hscD, hud, hat⟩ := hq1 v hv
    exact ⟨D, hD, fun k hk => hscD k (hsc k hk), hud.trans hoe, (hat.restrict hoe).mono fun _ he => .domPi he⟩
  | @closure v env d b σ hv he =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.pi_domain.2.1 env b self v out h G Δ _ hi (.pi hv he) (hsc _ hk) (ho _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hv => ?_⟩
    obtain ⟨D, hD, hscD, hud, hat⟩ := hq1 v hv
    exact ⟨D, hD, fun k hk => hscD k (hsc k hk), hud.trans ho, hat.restrict ho⟩
  | value hv hpi =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.pi_domain.2.2 self _ out h G Δ _ hi hv (hsc _ hk) (ho _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hv => ?_⟩
    obtain ⟨D, hD, hscD, hud, hat⟩ := hq1 v hv
    exact ⟨D, hD, fun k hk => hscD k (hsc k hk), hud.trans ho, hat.restrict ho⟩

/-- The elimination traversal with the snapshots retained by the translation. -/
noncomputable def spineFinishBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (h : nbe.Head) (sp : Std.U32) (check : Bool) (t : nbe.V) (cur : Option nbe.V)
    (nodes : Slice expr_ast.Node) (metas : Slice scope_backend.Meta)
    (env prior : Kernel.env.Environment) : Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let elims ← nbe.View.elims view sp
  let iter ← smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
    (ArrayT8.Insts.SmallvecArray nbe.Elim) elims
  let out ← Proof.Core.spine_type_loop fs iter self h sp check t cur (.Value t)
    nodes metas env prior self.nodes self.meta self.env
  match out with
  | .inl out => ok out
  | .inr out => ok out

/-- The initialized traversal discharges the spine loop's empty-prefix invariant. -/
theorem spineFinish_specBT {W names fs} (ih : CoreSpec W names fs)
    {self h sp check t cur nodes metas env prior out G Δ v ch sourceHead es T}
    (hcall : spineFinishBT fs self h sp check t cur nodes metas env prior = ok out)
    (hi : Inv W G Δ names self) (hv : (Rd.ofEngine names self).slotVal v = some (.Neutral h sp))
    (hh : Reads (Rd.ofEngine names self) .head h sourceHead) (hsp : Reads (Rd.ofEngine names self) .spine sp es)
    (hb : (CVal.neutral ch es).Below Δ.depth) (hu : G.UsableVal Δ v)
    (ht : ReadsVal (Rd.ofEngine names self) t T) (hsc : ScopedBy (CVal.neutral ch es).Below T)
    (hut : (G.handles.val t).Refines (G.handles.val v))
    (hcur : CurRepBT (Rd.ofEngine names self) G (G.handles.val v) ch [] cur)
    (hhead : AtOrigin G (G.handles.val v) Δ fun Δ'' => Derives W Δ'' (.headTy (if check then .full else .io) ch T)) :
    EnginePost W names G Δ self out (fun Δ' G' => ValOut (CVal.neutral ch es).Below (G.handles.val v)
      (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) T) Δ' G') := by
  unfold spineFinishBT at hcall
  obtain ⟨view, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨elims, he, hcall⟩ := bind_eq_ok hcall
  have her := neutralElims_of_invBT W names self view v h sp es elims G Δ hvw he hi hv hsp
  obtain ⟨iter, hit, hcall⟩ := bind_eq_ok hcall
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter] at hit
  cases Result.ok_injective hit
  obtain ⟨res, hloop, hcall⟩ := bind_eq_ok hcall
  have hp := ih.spine_type_loop _ self h sp check t cur (.Value t) nodes metas env prior self.nodes self.meta self.env res hloop
    G Δ v ch es [] es (.value T) hi (.neutral hv hh hsp) hb hu rfl her
    (.value ht hsc hut) hcur (hhead.mono fun _ hh => .start hh)
  cases res with
  | inl r => cases Result.ok_injective hcall; exact hp
  | inr r => cases Result.ok_injective hcall; exact hp

/-- The traversal after a neutral's head has been typed. -/
noncomputable def spineRestBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (h : nbe.Head) (sp : Std.U32) (check : Bool) (t : nbe.V) (env : env.Environment) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let view ← nbe.Engine.view self
  let projections ← nbe.View.has_projections view sp
  let (en, cur) ← if projections then do
      let (v, en) ← nbe.Engine.head_value self h
      ok (en, some v)
    else ok (self, none)
  let view1 ← nbe.Engine.view en
  let elims ← nbe.View.elims view1 sp
  let iter ← smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
    (ArrayT8.Insts.SmallvecArray nbe.Elim) elims
  let out ← Proof.Core.spine_type_loop fs iter en h sp check t cur (.Value t)
    self.nodes self.meta self.env env en.nodes en.meta en.env
  match out with
  | .inl out => ok out
  | .inr out => ok out

/-- Initializing the optional prefix preserves the typed head and the original
neutral before traversal begins. -/
theorem spineRest_specBT {W names fs} (ih : CoreSpec W names fs)
    (hheadValue : HeadValueBT W names)
    {self h sp check t env out G Δ v ch es T}
    (hcall : spineRestBT fs self h sp check t env = ok out)
    (hi : Inv W G Δ names self) (hv : (Rd.ofEngine names self).slotVal v = some (.Neutral h sp))
    (hh : Reads (Rd.ofEngine names self) .head h ch) (hsp : Reads (Rd.ofEngine names self) .spine sp es)
    (hb : (CVal.neutral ch es).Below Δ.depth) (hu : G.UsableVal Δ v)
    (ht : ReadsVal (Rd.ofEngine names self) t T) (hsc : ScopedBy (CVal.neutral ch es).Below T)
    (hut : (G.handles.val t).Refines (G.handles.val v))
    (hhead : AtOrigin G (G.handles.val v) Δ fun Δ'' => Derives W Δ'' (.headTy (if check then .full else .io) ch T)) :
    EnginePost W names G Δ self out (fun Δ' G' => ValOut (CVal.neutral ch es).Below (G.handles.val v)
      (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) T) Δ' G') := by
  unfold spineRestBT at hcall
  obtain ⟨view, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨proj, hproj, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨en, cur⟩, hcur, hcall⟩ := bind_eq_ok hcall
  cases proj with
  | false =>
    cases Result.ok_injective hcur
    exact spineFinish_specBT ih hcall hi hv hh hsp hb hu ht hsc hut trivial hhead
  | true =>
    obtain ⟨⟨c, en1⟩, hhv, hcur⟩ := bind_eq_ok hcur
    cases Result.ok_injective hcur
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hheadValue self h c _ G Δ v ch sp hhv hi hv hh
      (hi.slotOriginsBT hv).2.2 ⟨hb.1, trivial⟩ hu
    obtain ⟨C, hC, hscC, huC, hatC⟩ := hq1 c rfl
    obtain ⟨ch', materialized, fitting, rfl⟩ := hatC.here hi1.current (LocalOrigin.allows_frameBT hu hf1)
    have hread : ReadsVal (Rd.ofEngine names self) v (.neutral ch es) := .neutral hv hh hsp
    have variant := materialized.neutralVariant fitting (hread.tagsFit hi.store.classes)
    have hhead1 := ((hhead.grow hg1.locals).frameBT hf1).mono
      fun _ typed => typed.headTy_materializesBT materialized
    have ho : G1.handles.val v = G.handles.val v := hg1.valBT hread
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := spineFinish_specBT ih hcall hi1 (hs1.vals _ _ hv)
      (hh.mono hs1) (hsp.mono hs1) (hf1.depth ▸ (variant.below_iff _).mp hb)
      (by change (G1.handles.val v).Allows Δ1; rw [ho]; exact LocalOrigin.allows_frameBT hu hf1)
      (ht.mono hs1) (fun k hk => hsc k ((variant.below_iff k).mpr hk)) (by rw [hg1.valBT ht, ho]; exact hut)
      ⟨hC, by rw [ho]; exact huC⟩ (by rwa [ho])
    rw [ho] at hq2
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun result returned => ?_⟩
    obtain ⟨type, reading, scope, origin, checked⟩ := hq2 result returned
    exact ⟨type, reading, fun k hk => scope k ((variant.below_iff k).mp hk), origin,
      checked.mono fun _ typed => .vtypeVariant variant typed⟩

/-- Readable Π views retain their constructor and readings as the store grows. -/
theorem PiReadsBT.monoBT {R R' p P} (h : PiReadsBT R p P) (hs : StoreExtends R R') : PiReadsBT R' p P := by
  cases h with
  | term he => exact .term (he.mono hs)
  | closure hv he => exact .closure (hs.vals _ _ hv) (he.mono hs)
  | value hv hp => exact .value (hv.mono hs) hp

/-- Readable Π views keep the origin of their retained handle. -/
theorem PiReadsBT.originBT {R G G' p P} (h : PiReadsBT R p P) (hg : GhostExtends G G' R) :
    piOriginBT G' p = piOriginBT G p := by
  cases h with
  | term he => exact hg.envBT he
  | closure hv he => exact hg.valBT (.pi hv he)
  | value hv hp => exact hg.valBT hv

/-- A represented Π is an ordinary Π or a delayed lambda type. -/
theorem PiReadsBT.isPiBT {R p P} (h : PiReadsBT R p P) : IsPi P := by
  cases h with
  | term he => trivial
  | closure hv he => trivial
  | value hv hp => exact hp


/-- Applying a represented Π retains the exact pending instantiation and all
origins needed when its body is materialized. -/
theorem pi_apply_stateBT {W names fs} (ih : CoreSpec W names fs)
    {self p a out G Δ P A key o} (h : Proof.Core.pi_apply fs self p a = ok out)
    (hi : Inv W G Δ names self) (hr : PiReadsBT (Rd.ofEngine names self) p P)
    (hscP : ScopedBy key P) (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hterms : PiTermScopedBT W Δ p)
    (ha : ReadsVal (Rd.ofEngine names self) a A) (hscA : ScopedBy key A)
    (hoa : (G.handles.val a).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' R ty =>
      ∃ tc, TyRepBT W G' Δ' R key o ty tc ∧
        AtOrigin G' o Δ' (fun Δ'' => InstResultBT W Δ'' P A tc)) := by
  cases hr with
  | @term env dom body σ he =>
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.pi_apply.1 dom self env body a out h G Δ σ A hi he ha
      (hscP _ hk) (hscA _ hk) (hop _ hu) (hoa _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun ty ht => ?_⟩
    obtain ⟨inner, rfl, hinner, hoinner⟩ := hq1 ty ht
    refine ⟨.term (σ.push A) body, .term hinner (fun k hk => (hscP k hk).push (hscA k hk)) ?_ (by rw [hf1.termLocals]; exact hterms.2),
      fun _ _ _ _ _ => .term⟩
    apply LocalOrigin.Refines.join (hoinner.trans (LocalOrigin.Refines.join hop hoa))
    exact termOrigin_refines (LocalOrigin.allows_frameBT hu hf1) (fun hf => hcap (Or.inr hf))
  | @closure v env dom body σ hv he =>
    have hoe : (G.handles.env env).Refines o := (hi.slotOriginsBT hv).2.1.trans hop
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.pi_apply.2.1 v self env body a out h G Δ σ A hi he ha
      (hscP _ hk) (hscA _ hk) (hoe _ hu) (hoa _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun ty ht => ?_⟩
    obtain ⟨inner, rfl, hinner, hoinner⟩ := hq1 ty ht
    refine ⟨.term (σ.push A) body, .term hinner (fun k hk => (hscP k hk).push (hscA k hk)) ?_ (by rw [hf1.termLocals]; exact (hi.termScopes.closures v _ hv (hop _ hu)).2),
      fun _ _ _ _ _ => .term⟩
    apply LocalOrigin.Refines.join (hoinner.trans (LocalOrigin.Refines.join hoe hoa))
    exact termOrigin_refines (LocalOrigin.allows_frameBT hu hf1) (fun hf => hcap (Or.inr hf))
  | value hv hp =>
    have hopair : (G.pairOrigin _ a).Refines o := LocalOrigin.Refines.join hop hoa
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.pi_apply.2.2 self _ a out h G Δ P A hi hv ha
      (hscP _ hk) (hscA _ hk) (hop _ hu) (hoa _ hu)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun ty ht => ?_⟩
    obtain ⟨v, rfl, T, hT, hscT, huT, hat⟩ := hq1 ty ht
    exact ⟨.value T, .value hT (fun k hk => hscT k ⟨hscP k hk, hscA k hk⟩) (huT.trans hopair),
      (hat.restrict hopair).mono fun _ hi => .value hi⟩

end Kernel.Proof.Nbe
