import JS.Types.Safety.Destructure
import JS.Types.Safety.Assign
import JS.Types.Safety.Props

/-!
# Assignment patterns

A destructuring assignment `[a, b] = e` or `({x, y: z} = e)` of the fragment assigns the value of
`e`, of the type the judgment assigns it at, to its targets: a variable is written; a default is
evaluated when the value is `undefined`; an array pattern iterates its source, an array, tuple or
string, assigning each element to its target, skipping holes, and its rest target a new array of
the remaining elements; an object pattern assigns the properties it names.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- A value of a type that is not `undefined` has the type without `undefined`. -/
theorem ValueHasType.subst_defined {W : StoreTy} {v : Value} {σ : List (String × Ty)} {τ : Ty}
    (hv : ValueHasType W v (τ.subst σ)) (hu : v ≠ .undefined) : ValueHasType W v (τ.defined.subst σ) := by
  obtain ⟨m, hm, hvm⟩ := (ValueHasType.subst_members_iff W v σ τ).mp hv
  refine ValueHasType.subst_ofMembers_iff.mpr ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hvm⟩
  cases m <;> simp_all [ValueHasType]



/-- The value has at least `n` elements if the type is an array type. -/
def MinLen (s : State) (τ : Ty) (v : Value) (n : Nat) : Prop :=
  ∀ t ro l o len w, τ = .array t ro → v = .object l → s.obj? l = some o → o.kind = .array len w → n ≤ len

theorem MinLen.zero {s : State} {τ : Ty} {v : Value} : MinLen s τ v 0 := fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _


/-- An outcome after a step from `s` to `s₁` is one from `s`. -/
theorem Out.after_step {α : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} {o : Except Abort α × State} (hs : StoreOK W s)
    (henv : ∃ e, s.env? env = some e) (h₁ : Step W s W₁ s₁ env {} inits) (h : Out W₁ s₁ env sm inits R o) :
    Out W s env sm inits R o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v =>
      obtain ⟨W₂, hst, hv⟩ := h
      exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
        (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W₂, hst, hr⟩ := h
    exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
      (fun _ h => h), hr⟩


/-- Reading a property of an object type from a value of the type with GetV. -/
theorem readField_getV {call : CallFn} {σ : List (String × Ty)} {W : StoreTy} {s : State} {v : Value} {so τ : Ty} {name : String}
    (hs : StoreOK W s) (hv : ValueHasType W v (so.subst σ)) (hm : so.readField name = some τ) :
    ∃ u, run (getV call v (.string (ofString name))) s = (.ok u, s) ∧ u.Valid s ∧ ValueHasType W u (τ.subst σ) := by
  obtain ⟨u, hr, hu, hut⟩ := readField_read (call := call) hs hv hm
  have hobj : ∃ loc, v = .object loc := by
    unfold Ty.readField at hm
    dsimp only at hm
    split at hm
    · cases hm
    obtain ⟨xs, hxs, _⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨m, hmem, hvm⟩ := (ValueHasType.subst_members_iff W v σ so).mp hv
    obtain ⟨y, hy, _⟩ := List.mapM_option_mem hxs m hmem
    obtain ⟨⟨mode, ft⟩, hfield, _⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨loc, _, _, rfl, _⟩ := hvm.record_finds hs hfield
    exact ⟨loc, rfl⟩
  obtain ⟨loc, rfl⟩ := hobj
  refine ⟨u, ?_, hu, hut⟩
  rw [← hr]
  simp [getMember, run_bind, run_toPropertyKey_string]

theorem keyName_key {k : JSString} {n : String} (h : keyName k = some n) :
    (k : PropertyKey) = .string (ofString n) := by
  unfold keyName at h
  split at h
  · rename_i he; cases h; rw [he]
  · cases h


end JS.Types
