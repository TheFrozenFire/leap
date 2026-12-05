module

public import SessionTheory.Inductive.DiscoverRaw
public import SessionTheory.Inductive.Certified

@[expose] public section

/-!
# The submitted correspondence at read sites

The submitted inductive correspondence with its predecessor and family-stage tables given per read
site (former signatures, constructor signatures, discovery), declaration heads read through a typed
head, the container catalogue keyed by that head, and the stage readings certified. At the session's
structural heads and one predecessor table it gives the signed correspondence.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

section Raw

variable {index}

/-- A decoding at structural-name heads is a raw decoding. -/
theorem DExprDenotes.toRaw {c : Cells H} {head : H → Lean.Name → Prop}
    (hhead : ∀ n nm, head n nm → NameDenotes index c.key n nm) {e : H} {d : DExpr Lean.Name}
    (h : DExprDenotes index head c e d) : RawExprTreeDenotes index c e d.toRaw := by
  induction h with
  | bound hn => exact .bound hn
  | sort hn hu => exact .sort hn hu
  | const hn hh hus => exact .const hn (hhead _ _ hh) hus
  | app hn _ _ ih1 ih2 => exact .app hn ih1 ih2
  | lam hn _ _ ih1 ih2 => exact .lam hn ih1 ih2
  | pi hn _ _ ih1 ih2 => exact .pi hn ih1 ih2
  | letE hn _ _ _ ih1 ih2 ih3 => exact .letE hn ih1 ih2 ih3
  | proj hn hh _ ih => exact .proj hn (hhead _ _ hh) ih
  | natLit hn => exact .natLit hn
  | strLit hn => exact .strLit hn

/-- A reading of a decoded tree at structural-name heads, resolved through name slots of `c`, is a
reading of the raw tree. -/
theorem DExprReadsIn.toRaw {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable H E pre} {c : Cells H} {psNames : List Lean.Name} {n m : Nat}
    {Ξ : LocalTele ζ psNames.length n m} {d : DExpr Lean.Name} {e : Expr ζ psNames.length n}
    (h : DExprReadsIn E K B (fun nm o => ∃ slot, NameDenotes index c.key slot nm ∧ B.resolve slot = some o)
      psNames Ξ d e) :
    RawExprReadsIn index E K B c psNames Ξ d.toRaw e := by
  induction h with
  | bound hlt => exact .bound hlt
  | sort hl => exact .sort hl
  | const hat hc hls hd =>
    obtain ⟨slot, hn, hr⟩ := hat
    exact .const hn hr hc hls hd
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | natLit ht => exact .natLit ht
  | strLit ht => exact .strLit ht
  | proj hat hc hd hu hlt hf _ hty hown htp ih =>
    obtain ⟨slot, hn, hr⟩ := hat
    exact .proj hn hr hc hd hu hlt hf ih hty hown htp

end Raw

/-- The predecessor container catalogue keyed by the typed head: a head is a container when the slot
it reads resolves under `B₀` to a former, whose sibling formers are the rows `rowAt` gives at their
placements and whose sibling constructor trees are decoded at those rows' own head readings. -/
def ContainerCatalogueAt {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable H E₀ pre₀)
    {Hd : Type} (slotHead : H → Hd → Prop) (rowAt : Placement → Option (PlacedRow H))
    (rowHead : PlacedRow H → H → Hd → Prop) (containers : Hd → Option (ContainerAt Hd)) : Prop :=
  ∀ hd,
    match containers hd with
    | some ci =>
      ∃ (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts)
        (hso : ci.siblingOccs.length = ι_c.nsorts) (hsc : ci.siblingCtors.length = ι_c.nsorts),
        (∃ slot, slotHead slot hd ∧ B₀.resolve slot = some ci.occ) ∧
        B₀.coord ci.occ = some (.ind η_c s_c) ∧
        ci.sortIdx = s_c.val ∧ ci.nsorts = ι_c.nsorts ∧ ci.nlevels = ι_c.nlevels ∧ ci.nparams = ι_c.nparams ∧
        ci.levelParams.length = ι_c.nlevels ∧
        ∀ j : Fin ι_c.nsorts,
          let sibOcc := ci.siblingOccs[j.val]'(by omega)
          B₀.coord sibOcc = some (.ind η_c j) ∧
          ∃ (sib : PlacedRow H) (pSz iSz : Nat) (ctorsV : List H) (recF reflF : Bool) (nSz : Nat)
            (allV : List H) (resL idxL : H),
            rowAt sibOcc = some sib ∧
            sib.row.kind = .former pSz iSz ctorsV recF reflF nSz allV resL idxL ∧
            pSz = ι_c.nparams ∧
            List.Forall₂ (NameDenotes index sib.cells.key) sib.row.params ci.levelParams ∧
            ctorsV.length = ι_c.nctors j ∧
            List.Forall₂ (fun (_ctorKey : H) ctor =>
              ∃ (o : Placement) (cIdx : Fin (ι_c.nctors j)) (r : PlacedRow H),
                rowAt o = some r ∧ B₀.coord o = some (.ctor η_c j cIdx) ∧
                DExprDenotes index (rowHead r) r.cells r.row.ty ctor)
              ctorsV (ci.siblingCtors[j.val]'(by omega))
    | none =>
      ∀ slot o (ι_c : IndSig) (η_c : Head ζ₀ (.inductive ι_c)) (s_c : Fin ι_c.nsorts),
        slotHead slot hd → B₀.resolve slot = some o → B₀.coord o ≠ some (.ind η_c s_c)

/-- Nested discovery at typed heads: the decoded primary family heads and universe names, the
container catalogue, the seed queue of the submitted constructor trees below the parameters read at
`discHead`, the FIFO run to the final registry, and per auxiliary sort its container coordinate, sort,
levels and parameter trees read at the discovery stage table `B_F`. -/
def AuxDiscoveryAt {ζ₀ : Sigs} (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable H E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (ps : List H) (hnl : ι.nlevels = ps.length) {Hd : Type} (discHead : H → Hd → Prop) (privAt : Nat → Hd)
    (rowAt : Placement → Option (PlacedRow H)) (rowHead : PlacedRow H → H → Hd → Prop) : Prop :=
  ∃ (primary : List Hd) (psNames : List Lean.Name)
    (hpsNames : List.Forall₂ (NameDenotes index before.key) ps psNames)
    (containers : Hd → Option (ContainerAt Hd))
    (seedQueue : List (List (DExpr Hd)))
    (finalReg : List (AuxEntryAt Hd))
    (hlen : finalReg.length = ι.nnested),
    List.Forall₂ discHead (types.map fun ty => ty.sig.name) primary ∧
    ContainerCatalogueAt index B₀ discHead rowAt rowHead containers ∧
    List.Forall₂ (fun ty item =>
      List.Forall₂ (fun ct body =>
        ∃ d, DExprDenotes index discHead before ct.sig.ty d ∧ d.peelPis params = some body)
        ty.constructors item)
      types seedQueue ∧
    DiscoverQueueAt containers primary privAt params List.nil seedQueue finalReg ∧
    ∀ (a : Fin ι.nnested),
      let k := (finalReg[a.val]'(by omega)).key
      let aux := I.auxSorts a
      let hpsEq : ι.nlevels = psNames.length := by
        have := List.Forall₂.length_eq hpsNames; omega
      B₀.coord k.containerOcc = some (.ind aux.head aux.sort) ∧
      k.containerSort = aux.sort.val ∧
      (∃ (hrl : k.rawLevels.length = aux.containerSig.nlevels),
        ∀ (j : Fin aux.containerSig.nlevels),
          rawUnivToLevel psNames (k.rawLevels[j.val]'(by omega)) =
            some (hpsEq ▸ aux.levels j)) ∧
      (∃ (hap : k.abstractedParams.length = aux.containerSig.nparams),
        ∀ (q : Fin aux.containerSig.nparams),
          ∃ eParam,
            DExprReadsIn (E₀.snoc (.inductive I)) stageFRules B_F
              (fun hd o => ∃ slot, discHead slot hd ∧ B_F.resolve slot = some o) psNames
              (LocalTele.ofCtx (hpsEq ▸ (I.params.map (.step .refl))))
              (k.abstractedParams[q.val]'(by omega)) eParam ∧
            HEq eParam (aux.params q))

/-- The rows of a cut by placement. -/
noncomputable def rowsAt (h : Cut H) (o : Placement) : Option (PlacedRow H) :=
  (h.rows index).find? (·.occ = o)

theorem rowsAt_some {h : Cut H} {o : Placement} {r : PlacedRow H} (hr : rowsAt index h o = some r) :
    r ∈ h.rows index ∧ r.occ = o :=
  ⟨List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩

/-- The session catalogue: structural heads, the cut's rows read at their own cells, gives the signed
catalogue. -/
theorem ContainerCatalogueAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {h : Cut H} {before : Cells H}
    {containers : Lean.Name → Option (ContainerAt Lean.Name)}
    (hc : ContainerCatalogueAt index B₀ (NameDenotes index before.key) (rowsAt index h)
      (fun r => NameDenotes index r.cells.key) containers) :
    PriorContainerCatalogue index h B₀ before (toSpecs containers) := by
  intro nm
  have hn := hc nm
  simp only [toSpecs]
  cases hcn : containers nm with
  | none =>
    rw [hcn] at hn
    exact hn
  | some ci =>
    rw [hcn] at hn
    obtain ⟨ι_c, η_c, s_c, hso, hsc, ⟨slot, hsl, hr⟩, hco, hsi, hns, hnl, hnp, hlp, hj⟩ := hn
    refine ⟨slot, ι_c, η_c, s_c, hso, by simpa [ContainerAt.toSpec] using hsc, hsl, hr, hco, hsi, hns, hnl,
      hnp, hlp, fun j => ?_⟩
    obtain ⟨hsib, sib, pSz, iSz, ctorsV, recF, reflF, nSz, allV, resL, idxL, hrow, hk, hp, hlps, hlen, hctors⟩ :=
      hj j
    obtain ⟨hmem, hocc⟩ := rowsAt_some index hrow
    refine ⟨hsib, sib, pSz, iSz, ctorsV, recF, reflF, nSz, allV, resL, idxL, hmem, hocc, hk, hp, hlps, hlen, ?_⟩
    simp only [ContainerAt.toSpec, List.getElem_map, List.forall₂_map_right_iff]
    refine hctors.imp fun _ ctor ⟨o, cIdx, r, hro, hco', hd⟩ => ?_
    obtain ⟨hmem', hocc'⟩ := rowsAt_some index hro
    exact ⟨r, cIdx, hmem', by rw [hocc']; exact hco', DExprDenotes.toRaw (fun _ _ h => h) hd⟩

/-- Discovery at the session's structural heads gives the signed discovery. -/
theorem AuxDiscoveryAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))}
    {params : Nat} {types : List (SubmittedFormer H)} {before : Cells H} {ps : List H}
    {hnl : ι.nlevels = ps.length} {h : Cut H}
    (hd : AuxDiscoveryAt index E₀ B₀ I B_F params types before ps hnl (NameDenotes index before.key)
      auxSpelling (rowsAt index h) (fun r => NameDenotes index r.cells.key)) :
    AuxDiscoverySpec index h E₀ B₀ I B_F params types before ps hnl := by
  obtain ⟨primary, psNames, hpsNames, containers, seedQueue, finalReg, hlen, hprim, hcat, hseeds, hrun, haux⟩ := hd
  refine ⟨primary, psNames, hpsNames, toSpecs containers, seedQueue.map (·.map DExpr.toRaw),
    finalReg.map AuxEntryAt.toEntry, by simpa using hlen, hprim, hcat.session index, ?_, ?_, fun a => ?_⟩
  · simp only [List.forall₂_map_right_iff]
    refine hseeds.imp fun _ _ hi => ?_
    refine hi.imp fun _ _ ⟨d, hdd, hp⟩ => ⟨d.toRaw, DExprDenotes.toRaw (fun _ _ h => h) hdd, ?_⟩
    rw [DExpr.peelPis_toRaw, hp]; rfl
  · simpa using hrun.toRaw
  · obtain ⟨hco, hsort, ⟨hrl, hlv⟩, ⟨hap, hpar⟩⟩ := haux a
    simp only [List.getElem_map, AuxEntryAt.toEntry, AuxKeyAt.toKey]
    refine ⟨hco, hsort, ⟨hrl, hlv⟩, ⟨by simpa using hap, fun q => ?_⟩⟩
    obtain ⟨eParam, hread, heq⟩ := hpar q
    exact ⟨eParam, by simpa only [List.getElem_map] using DExprReadsIn.toRaw hread, heq⟩

/-- The submitted correspondence at read sites: the former signatures read at `formerB`, each
constructor signature at its own predecessor table `ctorB s c` and the family-stage table over it, and
discovery at `discB` and its family-stage table; the family tests and spellings of each site, and the
role placements `occ`. Constructor signatures are read with certificates. -/
structure SubmittedIndCorrespAt {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre₀ : punitEnv.as ⟶ E₀.as) {ι : IndSig}
    (I : Inductive ζ₀ ι) (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here) (occ : Nat → Placement)
    (params : Nat) (types : List (SubmittedFormer H)) (before : Cells H)
    (formerB : Nat → BindingTable H E₀ pre₀) (ctorB : Nat → Nat → BindingTable H E₀ pre₀)
    (ctorFam : Nat → Nat → H → Nat → Prop) (ctorSpell : Nat → Nat → Lean.Name → Nat → Prop)
    (discB : BindingTable H E₀ pre₀) (discFam : H → Nat → Prop) (discSpell : Lean.Name → Nat → Prop)
    {Hd : Type} (discHead : H → Hd → Prop) (privAt : Nat → Hd)
    (rowAt : Placement → Option (PlacedRow H)) (rowHead : PlacedRow H → H → Hd → Prop) : Prop where
  nsortsEq : ι.nsorts = types.length
  nparamsEq : ι.nparams = params
  levelsExist : ∃ (ps : List H) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (ctorF : Nat → Nat → BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
      (discF : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    (∀ s c, FamilyStageTableAt (ctorB s c) I decor occ (fun slot t => ctorFam s c slot t.val)
      (fun k t => ctorSpell s c k t.val) (ctorF s c)) ∧
    FamilyStageTableAt discB I decor occ (fun slot t => discFam slot t.val) (fun k t => discSpell k t.val) discF ∧
    AuxDiscoveryAt index E₀ discB I discF params types before ps hnl discHead privAt rowAt rowHead ∧
    ∀ (s : Fin ι.nsorts),
      let ind := types[s.val]'(by omega)
      ind.sig.params = ps ∧
      ι.nindices s = ind.indices ∧
      ∃ (hnc : ι.nctors s = ind.constructors.length),
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead index E₀ .all (formerB s.val) before.node before.level ps hnodup .nil (fun _ => none)
            ind.sig.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors[c.val]'(by omega)
          ctor.sig.params = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields ∧
          ∃ (C_ty : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedReadC index E₀ pre₀ I stageFRules (ctorF s.val c.val) before.node before.level
              ps hnodup .nil (fun _ => none) ctor.sig.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.inductive I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.inductive I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- The session's family test: the slot names the submitted family `t`. -/
def sessionFam (before : Cells H) (types : List (SubmittedFormer H)) (slot : H) (t : Nat) : Prop :=
  ∃ ht : t < types.length, NameHandleEq index before.key before.key slot (types[t]'ht).sig.name

/-- The session's family spelling: the spelling is the name of the submitted family `t`. -/
def sessionSpell (before : Cells H) (types : List (SubmittedFormer H)) (k : Lean.Name) (t : Nat) : Prop :=
  ∃ ht : t < types.length, NameDenotes index before.key (types[t]'ht).sig.name k

/-- At the session's family tests the family-stage table at a site is the signed one. -/
theorem FamilyStageTableAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι} {types : List (SubmittedFormer H)}
    (hns : ι.nsorts = types.length) {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {epoch eventIdx : Nat} {before : Cells H}
    {B_F : BindingTable H (E₀.snoc (.inductive I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))}
    (h : FamilyStageTableAt B₀ I decor (fun i => ⟨epoch, eventIdx, i⟩)
      (fun slot t => sessionFam index before types slot t.val) (fun k t => sessionSpell index before types k t.val) B_F) :
    FamilyStageTable index B₀ I types hns decor epoch eventIdx before B_F := by
  have e1 : (fun slot (t : Fin ι.nsorts) => sessionFam index before types slot t.val) =
      (fun slot t => NameHandleEq index before.key before.key slot (types[t.val]'(by omega)).sig.name) := by
    funext slot t; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  have e2 : (fun k (t : Fin ι.nsorts) => sessionSpell index before types k t.val) =
      (fun k t => NameDenotes index before.key (types[t.val]'(by omega)).sig.name k) := by
    funext k t; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  rw [e1, e2] at h
  exact (familyStageTable_iff index B₀ I types hns decor epoch eventIdx before B_F).2 h

/-- The submitted correspondence at the session's sites, one predecessor table and structural heads,
gives the signed submitted correspondence. -/
theorem SubmittedIndCorrespAt.session {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {B₀ : BindingTable H E₀ pre₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here} {h : Cut H} {epoch eventIdx : Nat}
    {params : Nat} {types : List (SubmittedFormer H)} {before : Cells H}
    (hs : SubmittedIndCorrespAt index E₀ pre₀ I decor (fun i => ⟨epoch, eventIdx, i⟩) params types before
      (fun _ => B₀) (fun _ _ => B₀) (fun _ _ => sessionFam index before types)
      (fun _ _ => sessionSpell index before types) B₀ (sessionFam index before types)
      (sessionSpell index before types) (NameDenotes index before.key) auxSpelling (rowsAt index h)
      (fun r => NameDenotes index r.cells.key)) :
    SubmittedIndCorresp index h E₀ B₀ I decor epoch eventIdx params types before := by
  obtain ⟨hns, hnp, ⟨ps, hnodup, hnl, ctorF, discF, hctorF, hdiscF, haux, hsorts⟩, hfx⟩ := hs
  have heqF : ∀ s c, ctorF s c = discF := fun s c => (hctorF s c).unique hdiscF
  refine ⟨hns, hnp, ⟨ps, hnodup, hnl, discF, FamilyStageTableAt.session index hns hdiscF, haux.session index,
    fun s => ?_⟩, hfx⟩
  obtain ⟨hp, hi, hnc, hA, hc⟩ := hsorts s
  refine ⟨hp, hi, hnc, hA, fun c => ?_⟩
  obtain ⟨hcp, har, C_ty, uC, hread, heq⟩ := hc c
  exact ⟨hcp, har, C_ty, uC, by rw [← heqF s.val c.val]; exact hread.forget index, heq⟩

end Leap.SessionTheory
