module

public import Proof.Native.SupportPlacement

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- The syntax of reference support without string literals. Natural literals
are permitted and keep their fixed constructor names. The condition is
structural, so it can be checked on each fixed release's template data. -/
def NatSupportSyntax : Expr → Prop
  | .lit (.strVal _) => False
  | .app f a | .lam f a | .forallE f a => NatSupportSyntax f ∧ NatSupportSyntax a
  | .letE t a b => NatSupportSyntax t ∧ NatSupportSyntax a ∧ NatSupportSyntax b
  | .proj _ _ e | .fvar _ e => NatSupportSyntax e
  | _ => True

/-- The lookup and valuation obligations for interpreting a renamed fixed
support template in an auxiliary model. The model-construction package
establishes these from fresh placement and its definition of the auxiliary
valuation. Universe parameters correspond by position; their bound names may differ. Projection
entries need only exist because `Denotes` uses their field position. -/
structure SupportInterpretation (source target : Env) (place : Name → Name)
    (sourceVal targetVal : Name → (Name → Nat) → V) : Prop where
  constants : ∀ n ci, source.find? n = some ci → ∃ copied,
    target.find? (place n) = some copied ∧
      copied.toConstantVal.levelParams.length = ci.toConstantVal.levelParams.length ∧
      ∀ us φ, us.length = ci.toConstantVal.levelParams.length →
        sourceVal n (Level.substFn φ ci.toConstantVal.levelParams us) =
          targetVal (place n) (Level.substFn φ copied.toConstantVal.levelParams us)
  projections : ∀ n i entry, source.findProj? n i = some entry →
    ∃ copied, target.findProj? (place n) i = some copied

private theorem rename_natCtor (place : Name → Name)
    (hz : place natZeroName = natZeroName) (hs : place natSuccName = natSuccName) (n : Nat) :
    renameSupportExpr place (natLitToConstructor n) = natLitToConstructor n := by
  cases n <;> simp [natLitToConstructor, renameSupportExpr, hz, hs]

private theorem natCtor_supportSyntax (n : Nat) : NatSupportSyntax (natLitToConstructor n) := by
  cases n <;> trivial

/-- Renaming fixed support preserves its exact set denotation at the same
universe assignment and bound valuation. Names occupied by unrelated actual
declarations may be copied freshly; only the natural-literal constructor pins
must remain fixed. No arithmetic recurrence law is assumed by this transport. -/
theorem SupportInterpretation.denotes {source target : Env} {place : Name → Name}
    {sourceVal targetVal : Name → (Name → Nat) → V}
    (hi : SupportInterpretation source target place sourceVal targetVal)
    (hz : place natZeroName = natZeroName) (hs : place natSuccName = natSuccName)
    {φ ρ e x} (he : NatSupportSyntax e) (h : Denotes sourceVal source φ ρ e x) :
    Denotes targetVal target φ ρ (renameSupportExpr place e) x := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci hf hlen =>
    obtain ⟨copied, hc, hp, hv⟩ := hi.constants n ci hf
    rw [hv us φ hlen]
    exact .const hc (hlen.trans hp.symm)
  | app _ _ ihf iha => exact .app (ihf he.1) (iha he.2)
  | lam _ _ ihA ihB => exact .lam (ihA he.1) (fun x hx => ihB x hx he.2)
  | pi _ _ ihA ihB => exact .pi (ihA he.1) (fun x hx => ihB x hx he.2)
  | letE _ _ ihv ihb => exact .letE (ihv he.2.1) (ihb he.2.2)
  | proj_table ht _ ih =>
    obtain ⟨entry, ht'⟩ := hi.projections _ _ _ ht
    exact .proj_table ht' (ih he)
  | @natLit ρ n x _ ih =>
    exact .natLit (by simpa only [rename_natCtor place hz hs] using ih (natCtor_supportSyntax n))
  | strLit => exact False.elim he

/-- A denotation of a freshly placed reference expression restricts to the
actual environment whenever that expression resolves there. The reflected
value is unchanged, including for literals and positional universe arguments. -/
theorem support_denotes_actual {source actual extended : Env} {place : Name → Name}
    {sourceVal targetVal : Name → (Name → Nat) → V}
    (hi : SupportInterpretation source extended place sourceVal targetVal)
    (hext : LookupExtension actual extended)
    (hz : place natZeroName = natZeroName) (hs : place natSuccName = natSuccName)
    {φ ρ e x} (he : NatSupportSyntax e) (hr : Resolved actual (renameSupportExpr place e))
    (h : Denotes sourceVal source φ ρ e x) :
    Denotes targetVal actual φ ρ (renameSupportExpr place e) x :=
  (hext.denotes_iff hr).mp (hi.denotes hz hs he h)

/-- Exact copies supply the support interpretation from leaf agreement alone.
Fresh placement proves lookup correspondence; the model construction proves
the equality of its interpreted leaves, at every universe assignment. -/
theorem supportInterpretation_copy (source : Env) (place : Name → Name)
    (hi : Function.Injective place) (sourceVal targetVal : Name → (Name → Nat) → V)
    (hv : ∀ n ci, source.find? n = some ci → ∀ φ,
      sourceVal n φ = targetVal (place n) φ) :
    SupportInterpretation source (renameSupportEnv place source) place sourceVal targetVal where
  constants n ci hf := by
    refine ⟨renameSupportDecl place ci, ?_, ?_, ?_⟩
    · rw [renameSupportEnv_find place hi, hf]; rfl
    · rw [renameSupportDecl_params]
    · intro us φ _
      rw [renameSupportDecl_params]
      exact hv n ci hf _
  projections _ _ _ hf := renameSupportEnv_findProj place hi hf

end Kernel.Proof.Native
