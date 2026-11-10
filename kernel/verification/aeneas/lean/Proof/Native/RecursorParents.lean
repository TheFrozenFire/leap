import Proof.Nbe.SemanticSpec
import Proof.Spec.Read
import Proof.Native.Numerals
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

open Nbe

/-- A declared constructor named `Nat.zero` is available as the constructor
form used by the exact literal reading. -/
theorem natCtor_zero_of_named_constructor {W : World} {names : verified_arena.Arena env.NameKey}
    {en : nbe.Engine} (hw : StructuralWorldMatches W names en) {z : U32} {d : DeclInfo} {i : U32} {p f : Usize}
    (hd : W.decl z = some d) (hk : d.kind = .Constructor i p f)
    (hz : Spec.CNameReads en.env z ConLeche.natZeroName) :
    NatCtor W 0 (.neutral (.const z [] .Opaque) []) :=
  ⟨z, (hw.natConstructors z d i p f hd hk).1 hz, .Opaque, Or.inr rfl, rfl⟩

/-- A declared constructor named `Nat.succ` is available as the constructor
form used by the exact literal reading. -/
theorem natCtor_succ_of_named_constructor {W : World} {names : verified_arena.Arena env.NameKey}
    {en : nbe.Engine} (hw : StructuralWorldMatches W names en) {s : U32} {d : DeclInfo} {i : U32} {p f : Usize}
    (hd : W.decl s = some d) (hk : d.kind = .Constructor i p f)
    (hs : Spec.CNameReads en.env s ConLeche.natSuccName) (k : Nat) :
    NatCtor W (k + 1) (.neutral (.const s [] .Opaque) [.app (.nat k)]) :=
  ⟨s, .Opaque, (hw.natConstructors s d i p f hd hk).2 hs, Or.inr rfl, rfl⟩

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

/-- The installer invariant's rules give each installed rule's constructor the
recursor's owning family, the parent equality required by the clean recursor law. -/
theorem recursor_owner_of_world {W : World} {names : verified_arena.Arena env.NameKey}
    {en : nbe.Engine} (hw : StructuralWorldMatches W names en)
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
      obtain ⟨image, inv⟩ := hw.installer
      obtain ⟨ctor, params, hctor, hckind⟩ := inv.rules n raw np ni nm minors rules k parent hraw
        (hread.kind.symm.trans hk) rule hr
      cases Result.ok_injective (hrawc.symm.trans hctor)
      have := (hreadc.kind.symm.trans hck).symm.trans hckind
      cases this
      rfl
    · rw [hc] at hnone
      cases hnone
  · rw [hd] at hnone
    cases hnone

end Kernel.Proof.Native
