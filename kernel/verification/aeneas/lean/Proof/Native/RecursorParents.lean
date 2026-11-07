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

/-- Engine-supplied completeness makes a named zero constructor available
as the constructor form used by the exact literal reading. -/
theorem natCtor_zero_of_named_constructor {W : World} {e : env.Environment}
    (hn : NatConstructorCompleteness W e) {z : U32} {d : DeclInfo} {i : U32} {p f : Usize}
    (hd : W.decl z = some d) (hk : d.kind = .Constructor i p f)
    (hz : Spec.CNameReads e z ConLeche.natZeroName) :
    NatCtor W 0 (.neutral (.const z [] .Opaque) []) :=
  ⟨z, (hn z d i p f hd hk).1 hz, .Opaque, Or.inr rfl, rfl⟩

/-- Engine-supplied completeness makes a named successor constructor
available as the constructor form used by the exact literal reading. -/
theorem natCtor_succ_of_named_constructor {W : World} {e : env.Environment}
    (hn : NatConstructorCompleteness W e) {s : U32} {d : DeclInfo} {i : U32} {p f : Usize}
    (hd : W.decl s = some d) (hk : d.kind = .Constructor i p f)
    (hs : Spec.CNameReads e s ConLeche.natSuccName) (k : Nat) :
    NatCtor W (k + 1) (.neutral (.const s [] .Opaque) [.app (.nat k)]) :=
  ⟨s, .Opaque, (hn s d i p f hd hk).2 hs, Or.inr rfl, rfl⟩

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
    {R : Reading V} {parent : U32} {np : Nat} {indUs : List Lvl}
    {k : Bool} {ctor ctorParent : U32} {cus : List Lvl} {φ : Assign} {pre idx cps fs : List V}
    {major : V} (h : ctorParent ≠ parent) :
    ¬ RecFires R parent np indUs k ctor ctorParent cus φ pre idx cps fs major :=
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
