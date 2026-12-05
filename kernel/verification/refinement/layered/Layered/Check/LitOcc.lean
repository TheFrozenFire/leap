import Layered.Check.HasOcc
import Layered.Check.RigidTele
import Layered.Nbe.LitRaw

/-!
# Literal occurrences of a block's names

`inductive::uniform` refuses a literal in a constructor type when the block declares one of the literal's
support names, and a literal occurrence found by `has_occ` is a literal of the term it walks. Together these
rule out a literal occurrence in a field of an accepted constructor.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms
open Layered.Terms Layered.Nbe

namespace Layered.Check

/-- A gated literal of an application is in its head or in one of its arguments. -/
theorem RawHasLit.spine {g : LitGate} : ∀ {e : RawTerm}, RawHasLit g e →
    RawHasLit g (RawTerm.spine e).1 ∨ ∃ a ∈ (RawTerm.spine e).2, RawHasLit g a
  | .app f a, h => by
    simp only [RawHasLit] at h
    simp only [RawTerm.spine]
    rcases h with h | h
    · rcases RawHasLit.spine h with h' | ⟨b, hb, h'⟩
      · exact .inl h'
      · exact .inr ⟨b, List.mem_append_left _ hb, h'⟩
    · exact .inr ⟨a, by simp, h⟩
  | .bound _, h | .free _, h | .sort _, h | .const .., h | .lam .., h | .pi .., h | .letE .., h
  | .proj .., h | .natLit _, h | .strLit _, h => .inl h

/-- A gated literal of a uniform term is admitted by the walk's literal flag of its kind. -/
theorem Uniform.hasLit {names levels : List U32} {np : Nat} {natOK strOK : Prop} {g : LitGate}
    {d : Nat} {r : RawTerm} (h : Uniform names levels np natOK strOK d r) (hl : RawHasLit g r) :
    (g.nat = true ∧ natOK) ∨ (g.str = true ∧ strOK) := by
  induction h with
  | hit hhead _ hlen _ _ hargs =>
    exfalso
    rcases RawHasLit.spine hl with h' | ⟨a, ha, h'⟩
    · rw [hhead] at h'
      exact h'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := hargs i (hlen ▸ hi)
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at this
      rw [this] at h'
      exact h'
  | bound | free | sort | const _ => exact hl.elim
  | app _ _ _ ihf iha =>
    simp only [RawHasLit] at hl
    exact hl.elim ihf iha
  | lam _ _ iht ihb | pi _ _ iht ihb =>
    simp only [RawHasLit] at hl
    exact hl.elim iht ihb
  | letE _ _ _ iht ihv ihb =>
    simp only [RawHasLit] at hl
    exact hl.elim iht (fun h => h.elim ihv ihb)
  | proj _ _ ih =>
    simp only [RawHasLit] at hl
    exact ih hl
  | natLit h => exact .inl ⟨hl, h⟩
  | strLit h => exact .inr ⟨hl, h⟩

/-- An occurrence of a block's names is a constant occurrence, or a literal of the walked term whose kind's
occurrence flag holds. -/
theorem Occ.lit_cases {names : List U32} {natOcc strOcc : Prop} {r : RawTerm}
    (h : Occ names natOcc strOcc r) :
    (natOcc ∧ RawHasLit ⟨true, false⟩ r) ∨ (strOcc ∧ RawHasLit ⟨false, true⟩ r) ∨ Occ names False False r := by
  induction h with
  | const hn => exact .inr (.inr (.const hn))
  | projOwner hn => exact .inr (.inr (.projOwner hn))
  | natLit h => exact .inl ⟨h, rfl⟩
  | strLit h => exact .inr (.inl ⟨h, rfl⟩)
  | appF _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.appF o))
  | appA _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.appA o))
  | lamT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.lamT o))
  | lamB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.lamB o))
  | piT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.piT o))
  | piB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr l⟩
    · exact .inr (.inl ⟨h, .inr l⟩)
    · exact .inr (.inr (.piB o))
  | letT _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inl l⟩
    · exact .inr (.inl ⟨h, .inl l⟩)
    · exact .inr (.inr (.letT o))
  | letV _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr (.inl l)⟩
    · exact .inr (.inl ⟨h, .inr (.inl l)⟩)
    · exact .inr (.inr (.letV o))
  | letB _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, .inr (.inr l)⟩
    · exact .inr (.inl ⟨h, .inr (.inr l)⟩)
    · exact .inr (.inr (.letB o))
  | projS _ ih =>
    rcases ih with ⟨h, l⟩ | ⟨h, l⟩ | o
    · exact .inl ⟨h, l⟩
    · exact .inr (.inl ⟨h, l⟩)
    · exact .inr (.inr (.projS o))

/-- A gated literal of a peeled binder domain is a literal of the whole term. -/
theorem RawHasLit.of_piPeel {g : LitGate} {a b : RawTerm} : ∀ {k : Nat} {r : RawTerm},
    rawPiPeel r k = some (.pi a b) → RawHasLit g a → RawHasLit g r
  | 0, r, h, hl => by
    simp only [rawPiPeel, Option.some.injEq] at h
    subst h
    exact .inl hl
  | k + 1, .pi _ b', h, hl => .inr (RawHasLit.of_piPeel (k := k) (r := b') h hl)
  | _ + 1, .bound _, h, _ | _ + 1, .free _, h, _ | _ + 1, .sort _, h, _ | _ + 1, .const .., h, _
  | _ + 1, .app .., h, _ | _ + 1, .lam .., h, _ | _ + 1, .letE .., h, _ | _ + 1, .proj .., h, _
  | _ + 1, .natLit _, h, _ | _ + 1, .strLit _, h, _ => by simp [rawPiPeel] at h

/-- Free-variable arguments have no literal. -/
theorem RawHasLit.not_free_map {α : Type} {g : LitGate} (f : α → U32) (l : List α) :
    ∀ x ∈ l.map (fun a => RawTerm.free (f a)), ¬ RawHasLit g x := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact id

/-- A field of a constructor whose type `rc` has no gated literal of a kind whose occurrence flag holds,
read after substituting literal-free arguments for the earlier binders, has no literal occurrence: an
occurrence of the block's names in it is a constant occurrence. -/
theorem Occ.const_of_piPeel {names : List U32} {natOcc strOcc : Prop} {rc ra rb : RawTerm} {k : Nat}
    {args : List RawTerm} (hPeel : rawPiPeel rc k = some (.pi ra rb))
    (hargs : ∀ g : LitGate, ∀ x ∈ args, ¬ RawHasLit g x)
    (hnat : natOcc → ¬ RawHasLit ⟨true, false⟩ rc) (hstr : strOcc → ¬ RawHasLit ⟨false, true⟩ rc)
    (h : Occ names natOcc strOcc (ra.substBlock args 0)) : Occ names False False (ra.substBlock args 0) := by
  rcases Occ.lit_cases h with ⟨ho, l⟩ | ⟨ho, l⟩ | o
  · exact absurd (RawHasLit.of_piPeel hPeel (RawHasLit.substBlock (hargs _) l)) (hnat ho)
  · exact absurd (RawHasLit.of_piPeel hPeel (RawHasLit.substBlock (hargs _) l)) (hstr ho)
  · exact o

end Layered.Check
