import Layered.Builtins.Validate
import Layered.Check.InstallFrame
import Layered.Session.Spelling
import Layered.Session.Views

/-!
# Reserved names of constant records

`builtins::validate` (`builtins.rs:68-137`) accepts a declaration with a quotient name only as a quotient, and one with the name of a reserved inductive or constructor only with that shape. An axiom, definition or opaque declaration it accepts therefore carries none of the eleven names `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`: its name text is none of their spellings, and a slot denoting one of them has that spelling as its text.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- The names a constant record may not take. -/
def constReservedNames : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Their spellings. -/
def constReservedStrings : List String :=
  ["Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.true", "Bool.false", "Eq", "Quot", "Quot.mk", "Quot.lift",
   "Quot.ind"]

theorem constReserved_cases {P : String → Prop} (h1 : P "Nat") (h2 : P "Nat.zero") (h3 : P "Nat.succ")
    (h4 : P "Bool") (h5 : P "Bool.true") (h6 : P "Bool.false") (h7 : P "Eq") (h8 : P "Quot") (h9 : P "Quot.mk")
    (h10 : P "Quot.lift") (h11 : P "Quot.ind") : ∀ s ∈ constReservedStrings, P s := by
  intro s hs
  simp only [constReservedStrings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem constReserved_short : ∀ s ∈ constReservedStrings, s.length ≤ 1000 :=
  constReserved_cases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def asciiB (s : String) : Bool := s.toList.all fun c => decide (c.toNat < 128)

theorem constReserved_asciiB : constReservedStrings.all asciiB = true := by decide

theorem constReserved_ascii : ∀ s ∈ constReservedStrings, ∀ c ∈ s.toList, c.toNat < 128 := by
  intro s hs c hc
  have h := List.all_eq_true.mp constReserved_asciiB s hs
  simp only [asciiB, List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc

def reservedStrings' : List String :=
  ["False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.false", "Bool.true",
   "Nonempty", "Nonempty.intro", "Iff", "Iff.intro", "propext", "Classical.choice", "Quot.sound", "Lean.trustCompiler"]

def quotientStrings : List String := ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

theorem constReserved_mem : ∀ s ∈ constReservedStrings,
    toStr s ∈ Layered.Builtins.reservedNames ∨ toStr s ∈ Layered.Builtins.quotientNames := by
  have hr : Layered.Builtins.reservedNames = reservedStrings'.map toStr := rfl
  have hq : Layered.Builtins.quotientNames = quotientStrings.map toStr := rfl
  rw [hr, hq]
  refine constReserved_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | exact .inl (List.mem_map_of_mem (by decide))
    | exact .inr (List.mem_map_of_mem (by decide))

/-- `validate` accepts an axiom, definition or opaque declaration only under a name text other than the eleven
reserved spellings. -/
theorem validate_const_name {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} (hNWF : InMemoryArenaWF ev.names)
    (hk : d.kind = .Axiom ∨ (∃ v hs, d.kind = .Definition v hs) ∨ d.kind = .Opaque)
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    ∀ q, arenaCell ev.names d.name.val = some q → ∀ s ∈ constReservedStrings, q ≠ toStr s := by
  intro q hq s hs hqs
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.as_ref] at h
  have hCell : arenaCell ev.names d.name.val = some a1 := by
    have := arena_index_cell hNWF ha1
    simpa [cast_usize_val] using this
  rw [hCell] at hq
  cases Option.some.inj hq
  obtain ⟨q1, hq1, h⟩ := bind_eq_ok h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0' : s0 = .inl sh := by
    cases q1 with
    | true =>
      simp only [↓reduceIte] at hs0
      exact (Result.ok_injective hs0).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      cases sh with
      | none =>
        exfalso
        rcases constReserved_mem s hs with hr | hr
        · exact Layered.Builtins.reserved_shape_none hsh (hqs ▸ hr)
        · exact Layered.Builtins.quotient_name_false hq1 (hqs ▸ hr)
      | some _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs0
        exact (Result.ok_injective hs0).symm
  subst hs0'
  dsimp only at h
  cases hu : d.unsafe_ with
  | true =>
    simp only [hu, ↓reduceIte] at h
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | false =>
  cases hp : d.partial with
  | true =>
    simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | false =>
  simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
  cases sh with
  | none =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hb' : b = false := by
      rcases hk with hk | ⟨_, _, hk⟩ | hk <;> (rw [hk] at hb; exact (Result.ok_injective hb).symm)
    subst hb'
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some p =>
    rcases p with ⟨arity, shape2⟩
    have h' : (if (alloc.vec.Vec.len d.params != arity) = true then _ else _) =
        Result.ok (core.result.Result.Ok (), t') := h
    split at h'
    · iterate 5 obtain ⟨_, _, h'⟩ := bind_eq_ok h'
      cases (Prod.mk.inj (Result.ok_injective h')).1
    obtain ⟨s1, hs1, h'⟩ := bind_eq_ok h'
    have hErr : ∀ e, s1 ≠ Sum.inr (core.result.Result.Err e, t) := by
      rintro e rfl
      dsimp only at h'
      cases (Prod.mk.inj (Result.ok_injective h')).1
    cases shape2 with
    | Inductive np ni expected =>
      dsimp only at hs1
      rcases hk with hk | ⟨_, _, hk⟩ | hk <;>
      · rw [hk] at hs1; dsimp only at hs1
        iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        exact hErr _ (Result.ok_injective hs1).symm
    | Constructor parent np nf =>
      dsimp only at hs1
      rcases hk with hk | ⟨_, _, hk⟩ | hk <;>
      · rw [hk] at hs1; dsimp only at hs1
        iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        exact hErr _ (Result.ok_injective hs1).symm
    | Axiom =>
      have hsl := lit_fits s (constReserved_short s hs)
      rcases reserved_shape_axiom_name hsh with ha | ha | ha | ha <;>
      · rw [ha] at hqs
        have := (toStr_eq_iff (lit_fits _ (by decide)) hsl).mp hqs
        subst this
        simp [constReservedStrings] at hs

/-- Captured names read in a view are the names the captured keys denote. -/
theorem nameKeyDenotes_of_view {a : CapturedArenas} {n : U32} {nm : Lean.Name}
    (h : NameDenotes index (av a).key n nm) : NameKeyDenotes a.keys n nm := by
  induction h with
  | root hk =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k <;> simp [keyV] at hv
    exact .root hk
  | str hk _ ih =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k with
    | Str p' s' =>
      simp only [keyV, Option.map_eq_some_iff] at hv
      obtain ⟨str, hstr, he⟩ := hv
      cases he
      exact .str hk hstr ih
    | _ => simp [keyV] at hv
  | num hk _ ih =>
    simp only [av, index, Option.bind_eq_some_iff] at hk
    obtain ⟨k, hk, hv⟩ := hk
    cases k with
    | Num p' k' =>
      simp only [keyV, Option.some.injEq, KeyView.num.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .num hk ih
    | _ => simp [keyV] at hv

theorem bv_inj {x y : Str} (h : bv x = bv y) : x = y := by
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ hv => UScalar.eq_of_val_eq hv) h

theorem constReserved_plain : constReservedNames.all plainNameB = true := by decide

/-- The text of a slot denoting one of the eleven names is its spelling. -/
theorem constReserved_text {ev : env.Environment} (hnt : NameTablesOK ev) {n : U32} {sp : Lean.Name}
    (hd : NameKeyDenotes (arenaCell ev.name_keys) n sp) (hsp : sp ∈ constReservedNames) {q : Str}
    (hq : arenaCell ev.names n.val = some q) : ∃ s ∈ constReservedStrings, q = toStr s := by
  obtain ⟨hpl, hne⟩ := plainName_of (List.all_eq_true.mp constReserved_plain sp hsp)
  obtain ⟨q', hq', hb⟩ := denotes_display hnt hd hpl hne
  rw [hq] at hq'
  cases Option.some.inj hq'
  have key : ∀ s ∈ constReservedStrings, joinBytes sp = s.toList.map Char.toNat → ∃ s ∈ constReservedStrings, q = toStr s :=
    fun s hs he => ⟨s, hs, bv_inj (by
      rw [hb, he, bv]
      exact (toStr_ascii (lit_fits s (constReserved_short s hs)) (constReserved_ascii s hs)).symm)⟩
  simp only [constReservedNames, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key "Nat" (by decide) (by decide)
  · exact key "Nat.zero" (by decide) (by decide)
  · exact key "Nat.succ" (by decide) (by decide)
  · exact key "Bool" (by decide) (by decide)
  · exact key "Bool.true" (by decide) (by decide)
  · exact key "Bool.false" (by decide) (by decide)
  · exact key "Eq" (by decide) (by decide)
  · exact key "Quot" (by decide) (by decide)
  · exact key "Quot.mk" (by decide) (by decide)
  · exact key "Quot.lift" (by decide) (by decide)
  · exact key "Quot.ind" (by decide) (by decide)

end Layered.Session
