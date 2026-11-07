import Proof.Nbe.SemanticSpec
import Proof.Spec.Read
import Proof.Native.Numerals
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

open Nbe

/-- Each installed recursor rule's constructor belongs to the family that
its recursor eliminates. This fact belongs in `Spec.InstallerInvariant.rules`;
the installer proof package establishes it from `Recursors.rules` filtering
constructors by owner and `declare_supplied` preserving the generated owner. -/
def RecursorOwners (e : env.Environment) : Prop :=
  ∀ n d np ni nm minors rules k parent rule cd ctorParent ctorParams,
    Spec.lookupDecl e n = ok (some d) →
    d.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
    Spec.lookupDecl e rule.ctor = ok (some cd) →
    cd.kind = .Constructor ctorParent ctorParams rule.nfields → ctorParent = parent

/-- Declared constructors structurally named `Nat.zero` and `Nat.succ`
are the world's known Nat constructors. This fact belongs in `WorldMatches`;
the engine proof package establishes it from `Known::new` and coherent
structural names and name-map lookups. -/
def NatConstructorCompleteness (W : World) (e : env.Environment) : Prop :=
  ∀ n d parent params fields, W.decl n = some d →
    d.kind = .Constructor parent params fields →
    (Spec.CNameReads e n ConLeche.natZeroName → W.Known W.known.nat_zero n) ∧
    (Spec.CNameReads e n ConLeche.natSuccName → W.Known W.known.nat_succ n)

/-- Named, declared Nat constructor heads determine the literal spine under
engine-supplied constructor completeness and the clean literal law. -/
theorem numeral_spine_of_named_constructors {V : Type u} [ConLeche.SetTheory V]
    {W : World} {M : Model V} {e : env.Environment}
    (hn : NatConstructorCompleteness W e) (hc : NumeralConstructorLaw W M)
    {z s : U32} {zd sd : DeclInfo} {zp zf sp sf : Usize}
    {zi si : U32}
    (hz : W.decl z = some zd) (hzk : zd.kind = .Constructor zi zp zf)
    (hs : W.decl s = some sd) (hsk : sd.kind = .Constructor si sp sf)
    (hzn : Spec.CNameReads e z ConLeche.natZeroName)
    (hsn : Spec.CNameReads e s ConLeche.natSuccName)
    (Δ : Ctx) (θ : Valuation V) (zero succ : ConLeche.Term.Term) (ρ : Nat → V)
    (hzero : ConLeche.Semantics.interp V ρ zero = M.const z [])
    (hsucc : ConLeche.Semantics.interp V ρ succ = M.const s []) :
    ∀ k, M.nat k = ConLeche.Semantics.interp V ρ (ConLeche.Verify.natLitT zero succ k) :=
  numeral_spine hc ((hn z zd zi zp zf hz hzk).1 hzn)
    ((hn s sd si sp sf hs hsk).2 hsn) Δ θ zero succ ρ hzero hsucc

/-- The denotation reading does not retain a recursor's owning family.
Its counts and rules are retained, so an owner fact must come from the
installer's raw declaration invariant rather than equality of readings. -/
theorem recursor_reading_ignores_owner {t : term.Terms} {e : env.Environment}
    {cv : ConLeche.ConstantVal} {np ni nm minors : Usize} {rules : alloc.vec.Vec env.Rule}
    {k : Bool} {parent other : U32} {ci : ConLeche.ConstantInfo}
    (h : Spec.KindReads t e cv (.Recursor np ni nm minors rules k parent) ci) :
    Spec.KindReads t e cv (.Recursor np ni nm minors rules k other) ci := by
  cases h with
  | recursor hr => exact .recursor hr

/-- No recursor computation premise can hold when the rule's constructor
and the recursor have different owning families. -/
theorem recFires_owner_obstruction {V : Type u} [ConLeche.SetTheory V]
    {W : World} {M : Model V} {parent : U32} {np : Nat} {indUs : List Nat}
    {k : Bool} {ctor ctorParent : U32} {cus : List Nat} {pre idx cps fs : List V}
    {major : V} (h : ctorParent ≠ parent) :
    ¬ RecFires W M parent np indUs k ctor ctorParent cus pre idx cps fs major :=
  fun hf => h hf.parent

/-- Missing known Nat constructor entries make every literal-constructor
premise false, even if declarations with those names exist in the world. -/
theorem natCtor_missing_known {W : World}
    (hz : W.known.nat_zero = none) (hs : W.known.nat_succ = none)
    (k : Nat) (c : CVal) : ¬ NatCtor W k c := by
  cases k with
  | zero =>
    rintro ⟨z, hk, _⟩
    simp only [World.Known, hz, reduceCtorEq, false_and] at hk
  | succ k =>
    rintro ⟨s, cl, hk, _, _⟩
    simp only [World.Known, hs, reduceCtorEq, false_and] at hk

/-- Without known Nat constructors, the clean literal-constructor law imposes
no restriction on the numeral interpretation of any model. Native semantics
therefore needs known-head completeness in addition to that law. -/
theorem numeral_law_missing_known {V : Type u} [ConLeche.SetTheory V]
    {W : World} (hz : W.known.nat_zero = none) (hs : W.known.nat_succ = none)
    (M : Model V) : NumeralConstructorLaw W M := by
  intro k c Δ θ x hc _
  exact (natCtor_missing_known hz hs k c hc).elim

/-- The raw owner invariant supplies precisely the parent equality needed by
the semantic recursor clause at an installed rule. -/
theorem recursor_owner_of_installed {e : env.Environment} (h : RecursorOwners e)
    {n d np ni nm minors rules k parent rule cd ctorParent ctorParams}
    (hd : Spec.lookupDecl e n = ok (some d))
    (hk : d.kind = .Recursor np ni nm minors rules k parent) (hr : rule ∈ rules.val)
    (hc : Spec.lookupDecl e rule.ctor = ok (some cd))
    (hck : cd.kind = .Constructor ctorParent ctorParams rule.nfields) :
    ctorParent = parent := h n d np ni nm minors rules k parent rule cd ctorParent ctorParams
      hd hk hr hc hck

/-- Engine/world declaration agreement transports the installer's rule-owner
bridge to the parent equality required by the clean recursor law. -/
theorem recursor_owner_of_world {W : World} {names : verified_arena.Arena env.NameKey}
    {en : nbe.Engine} (hw : WorldMatches W names en) (ho : RecursorOwners en.env)
    {n d np ni nm minors rules k parent rule cd ctorParent ctorParams}
    (hd : W.decl n = some d)
    (hk : d.kind = .Recursor np ni nm minors rules k parent) (hr : rule ∈ rules.val)
    (hc : W.decl rule.ctor = some cd)
    (hck : cd.kind = .Constructor ctorParent ctorParams rule.nfields) :
    ctorParent = parent := by
  rcases hw.decls n with ⟨raw, di, hraw, hdi, hread⟩ | ⟨_, hnone⟩
  · rw [hd] at hdi
    cases Option.some.inj hdi
    rcases hw.decls rule.ctor with ⟨rawc, cdi, hrawc, hcdi, hreadc⟩ | ⟨_, hnone⟩
    · rw [hc] at hcdi
      cases Option.some.inj hcdi
      exact recursor_owner_of_installed ho hraw (hread.kind.symm.trans hk) hr
        hrawc (hreadc.kind.symm.trans hck)
    · rw [hc] at hnone
      cases hnone
  · rw [hd] at hnone
    cases hnone

end Kernel.Proof.Native
