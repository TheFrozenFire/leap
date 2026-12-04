import Layered.Check.RecursorCanon

/-!
# A Recursor Row From the Recursor Declarations' Certificates

The checker's recursor declarations open the block's parameters (`PiPeel` of the first former's type), each
family's index locals, major premise and motive (`MotiveCert`), and the minor premises. Read in the world extended
by the admitted block, these binder lists form the chain `recrType_assemble` consumes.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes listToFinFun
    publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- **The parameter binders.** The parameter locals a `PiPeel` of the first former's type opens read, over the empty
context, as a telescope convertible to the public parameters. -/
theorem params_build {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx}
    {gs : Option inductive.Gadgets} (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {np : Nat} {Pc : Metalean.Ctx L.ζ L.ps.length 0 np} {B : Expr L.ζ L.ps.length np}
    {ty e' : U32} {pqs : List (U32 × RawTerm)} {R : RawTerm} {ty' : Expr L.ζ L.ps.length 0}
    (hpeel : PiPeel W T Δ₀ L.nodes gs ty pqs e')
    (hpw : pqs.Pairwise (fun a b => a.1.val < b.1.val)) (hloc : ∀ q ∈ pqs, ∃ a, RawTermDenotes L.nodes a q.2)
    (hR : RawTermDenotes L.nodes ty R) (hmb : R.maxBound = 0)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < pqs.length, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ Pc.pi B typ) (hlen : pqs.length = np) :
    ∃ (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
      (hn : np = 0 + ((pqs.map (·.1)).reverse).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil pqs
        ((pqs.map (·.1)).reverse) Δ1 (varTele Δ1) ∧
      L.E[Δ1] ⊢ ok ∧ CtxEquiv L.E Δ1 (ctxRecast rfl hn Pc) ∧ ∀ q ∈ pqs, q.2.maxBound = 0 := by
  obtain ⟨u, hu⟩ := hEq.left
  obtain ⟨clos', Δ, t', hclos', hbind, hok, hpi, hmbq⟩ :=
    piPeel_read (k := 0) (φ₀ := fun _ => none) hG hpeel List.nil List.nil .nil ty R ty' rfl
      (by simpa using hpw) (fun _ _ => rfl) hloc .nil ⟨u, hu⟩ hR (by simp [hmb])
      (by rw [List.map_nil, RawTerm.substBlock_nil]; exact hR) hd hpt hlit
  simp only [List.nil_append] at hclos'
  subst hclos'
  rw [Tele.nil_append] at hbind hok hpi
  have hn : np = 0 + ((pqs.map (·.1)).reverse).length := by simp [hlen]
  obtain ⟨hctx, -⟩ := ctx_pi_inj_cast L.hE hn.symm hok (hpi.trans hEq)
  exact ⟨Δ, hn, hbind, hok, hctx, hmbq⟩

#print axioms params_build

/-- **The motive binders.** The motive locals of the families, each read over the parameters by `familyMotive_read`,
read stacked on the parameters as a telescope entrywise convertible to the public motive binders. -/
theorem motives_build {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {ls : Fin ι.nlevels → Level L.ps.length} {l : Level L.ps.length}
    {pqs : List (U32 × RawTerm)} (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length)
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)} (hok1 : L.E[Δ1] ⊢ ok)
    (hΓP : CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{ls})))
    (hcanonM : L.E[(L.E.get η).block.params{ls} ++ L.E.primaryMotiveBinders η ls l] ⊢ ok)
    (hcanonT : ∀ t : Fin ι.nsorts, L.E[(L.E.get η).block.params{ls} ++
      (((L.E.get η).block.indices t){ls}).snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)] ⊢ ok)
    (Mv : List (U32 × RawTerm)) (hMlen : Mv.length = ι.nsorts) {us : List U32} {lsL : List (Level L.ps.length)}
    (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL) (hlsF : listToFinFun lsL ι.nlevels = some ls)
    {elim : U32} (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim l)
    (hfam : ∀ t : Fin ι.nsorts, ∃ (W : World) (T : LocalTable) (Δ₀ : Ctx) (ty tyI eI : U32)
      (qsI : List (U32 × RawTerm)) (xM nI : U32) (R : RawTerm) (ty' : Expr L.ζ L.ps.length 0) (occ : Occurrence)
      (tyM aM : U32),
      InstPis W T Δ₀ L.nodes ty pqs tyI ∧ PiPeel W T Δ₀ L.nodes gs tyI qsI eI ∧ RawTermDenotes L.nodes ty R ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      (∀ j < pqs.length + qsI.length, ∃ a b, rawPiPeel R j = some (.pi a b)) ∧
      L.E[.nil] ⊢ ty' ≡ ((L.E.get η).block.params{ls} ++ ((L.E.get η).block.indices t){ls}).pi
        (.sort ((L.E.get η).block.level{ls})) typ ∧
      (pqs ++ qsI ++ [(xM, majorRaw nI us pqs qsI)]).Pairwise (fun a b => a.1.val < b.1.val) ∧
      (∀ q ∈ qsI, ∃ a, RawTermDenotes L.nodes a q.2) ∧ qsI.length = ι.nindices t ∧
      L.B.resolve nI = some occ ∧ L.B.coord occ = some (.ind η t) ∧
      RawTermDenotes L.nodes tyM (majorRaw nI us pqs qsI) ∧
      (Mv[t.val]'(by omega)).2 = motiveRaw qsI xM (majorRaw nI us pqs qsI) elim ∧
      RawTermDenotes L.nodes aM (Mv[t.val]'(by omega)).2)
    (hnd : (Mv.map (·.1)).Nodup) (hdisj : ∀ x ∈ Mv.map (·.1), x ∉ (pqs.map (·.1)).reverse) :
    ∃ (c2 : List U32) (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
      (hm : ι.nparams + ι.nsorts = 0 + c2.length),
      c2 = (Mv.map (·.1)).reverse ++ (pqs.map (·.1)).reverse ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((pqs.map (·.1)).reverse) (varTele Δ1) Mv c2 ΔM (varTele (Δ1 ++ ΔM)) ∧
      L.E[Δ1 ++ ΔM] ⊢ ok ∧
      CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm ((L.E.get η).block.params{ls} ++ L.E.primaryMotiveBinders η ls l)) := by
  have hBs : ∀ t : Fin ι.nsorts, L.E.allMotiveType η ls Expr.var l (.inl t) =
      ((((L.E.get η).block.indices t){ls}).snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)).pi (.sort l) := by
    intro t
    rw [Env.allMotiveType_inl]
    unfold Inductive.motiveType Inductive.motiveTele
    rw [indexTele_var_eq]
  refine stackedGroup_canon hn hΓP hok1 (fun t => L.E.allMotiveType η ls Expr.var l (.inl t)) hcanonM Mv hMlen
    (fun t => ?_) hnd hdisj
  obtain ⟨W, T, Δ₀, ty, tyI, eI, qsI, xM, nI, R, ty', occ, tyM, aM, hinst, hpeel, hR, hd, hpt, hlit, hEq, hpw,
    hloc, hlen, hres, hco, hMR, hMv, haM⟩ := hfam t
  rw [hMv] at haM
  obtain ⟨A, hAD, hAP, hmb, hAE⟩ := familyMotive_read hG (hcanonT t) hn hinst hpeel hR hd hpt hlit hEq hok1 hΓP hpw
    hloc hlen hres hco hus hlsF hMR hu haM
  refine ⟨aM, A, by rw [hMv]; exact haM, hAD, hAP, by rw [hMv]; exact hmb, ?_⟩
  rw [hBs t]
  exact hAE

#print axioms motives_build

end Layered.Check
