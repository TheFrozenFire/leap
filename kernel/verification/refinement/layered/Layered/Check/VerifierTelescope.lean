import Layered.Check.VerifierBuilders
import Layered.Check.VerifierBinders

/-! The three raw terms built by the reverse telescope loop of a native schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Each physical placeholder is closed across the body built for the later binders. -/
def verifierTelescope (bind : RawTerm → RawTerm → RawTerm) (domain : U32 → RawTerm)
    (ctx : List (U32 × U32)) (body : RawTerm) : RawTerm :=
  ctx.foldr (fun (p, ty) b => bind (domain ty) (b.close p 0)) body

private theorem telescope_step {ctx : List (U32 × U32)} {j : Nat} {p dom : U32}
    (read : ctx[j]? = some (p, dom)) (bind : RawTerm → RawTerm → RawTerm)
    (domain : U32 → RawTerm) (body : RawTerm) :
    verifierTelescope bind domain (ctx.take (j + 1)) body =
      verifierTelescope bind domain (ctx.take j) (bind (domain dom) (body.close p 0)) := by
  obtain ⟨inRange, value⟩ := List.getElem?_eq_some_iff.mp read
  simp [verifierTelescope, List.take_succ_eq_append_getElem inRange, value]

theorem holds_loop_terms (ctx : Slice (U32 × U32)) (domain : U32 → RawTerm) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    ∀ rp rl rr, TermsPrivExt v.en.t v.en.t →
    RawTermDenotes (termCell v.en.t.scope) pi rp →
    RawTermDenotes (termCell v.en.t.scope) l rl →
    RawTermDenotes (termCell v.en.t.scope) r rr →
    (∀ pair ∈ ctx.val, RawTermDenotes (termCell v.en.t.scope) pair.2 (domain pair.2)) →
    let nodes := termCell out.1.en.t.scope
    let fields := ctx.val.take i.val
    RawTermDenotes nodes out.2.1 (verifierTelescope .pi domain fields rp) ∧
    RawTermDenotes nodes out.2.2.1 (verifierTelescope .lam domain fields rl) ∧
    RawTermDenotes nodes out.2.2.2 (verifierTelescope .lam domain fields rr) := by
  sorry

/-- The certificate and all three physical readings use the same handles and returned verifier. -/
theorem holds_telescope_certificate {v out : native.Verifier} {ctx : Slice (U32 × U32)}
    {ty lhs rhs : U32} {rp rl rr : RawTerm} {rows G Δ} (state : VerifierState rows G Δ v.en)
    (domain : U32 → RawTerm)
    (tp : RawTermDenotes (termCell v.en.t.scope) ty rp)
    (tl : RawTermDenotes (termCell v.en.t.scope) lhs rl)
    (tr : RawTermDenotes (termCell v.en.t.scope) rhs rr)
    (domains : ∀ pair ∈ ctx.val, RawTermDenotes (termCell v.en.t.scope) pair.2 (domain pair.2))
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ G' pi l r, VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      TermsPrivExt v.en.t out.en.t ∧ SchemaCert (natFree (engineWorld out.en)) G'.locals Δ pi l r ∧
      RawTermDenotes (termCell out.en.t.scope) pi (verifierTelescope .pi domain ctx.val rp) ∧
      RawTermDenotes (termCell out.en.t.scope) l (verifierTelescope .lam domain ctx.val rl) ∧
      RawTermDenotes (termCell out.en.t.scope) r (verifierTelescope .lam domain ctx.val rr) := by
  sorry

end Layered.Check
