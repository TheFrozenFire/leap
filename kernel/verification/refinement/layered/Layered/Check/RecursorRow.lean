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

end Layered.Check
