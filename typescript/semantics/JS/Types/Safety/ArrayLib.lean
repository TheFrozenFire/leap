import JS.Types.Safety.StringLib
import JS.Types.Safety.Index

/-!
# The contracts of the array methods

The array methods the library types admit (`arrayMethod`) satisfy their contracts against their
implementations. `indexOf` and `includes` read the length and the elements below it, all own data
properties of the typed array, and return a primitive.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)

section reads

variable {W : StoreTy} {s : State} {l : Loc} {t : Ty} {o : Obj} {len : Nat} {w : Bool}

theorem ArrayView.length (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    (call : CallFn) : run (Builtins.Object.lengthOfArrayLike call l) s = (.ok len, s) := by
  obtain ⟨o', len', w', ho', hk', hlen, _⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  rw [hk] at hk'
  cases hk'
  have hp : Logic.getPropP s l (.string lengthKey) = some (.number (.ofNat len)) := by
    unfold Logic.getPropP
    rw [Logic.findPropertyP_own ho (p := .data (.number (.ofNat len)) w false false) (by simp [Obj.ownProperty?, hk])]
    rfl
  simp [Builtins.Object.lengthOfArrayLike, run_bind, Logic.run_getProp hp,
    Logic.run_toLength_ofNat (show len ≤ 2^53 - 1 by omega)]

theorem ArrayView.element (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) :
    ∃ v, Logic.findPropertyP s l (.ofNat i) = some (some (.data v true true true)) ∧ ValueHasType W v t := by
  obtain ⟨o', len', w', ho', hk', hlen, hel, _⟩ := hv.obj
  rw [ho] at ho'
  cases ho'
  rw [hk] at hk'
  cases hk'
  obtain ⟨v, hlv, hvt⟩ := hel i hi
  have hne : PropertyKey.ofNat i ≠ .string lengthKey := Logic.PropertyKey.ofNat_ne_lengthKey (by omega)
  exact ⟨v, Logic.findPropertyP_own ho (by simp [Obj.ownProperty?, hk, hne, hlv]), hvt⟩

theorem ArrayView.hasIndex (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) : run (Builtins.Array.hasIndex l i) s = (.ok true, s) := by
  obtain ⟨v, hf, _⟩ := hv.element ho hk hi
  simp [Builtins.Array.hasIndex, hasProperty, Logic.run_map, Logic.run_findProperty hf]

theorem ArrayView.getIndex (hv : ArrayView W s l t) (ho : s.obj? l = some o) (hk : o.kind = .array len w)
    {i : Nat} (hi : i < len) (call : CallFn) : ∃ v, run (Builtins.Array.getIndex call l i) s = (.ok v, s) := by
  obtain ⟨v, hf, _⟩ := hv.element ho hk hi
  have hp : Logic.getPropP s l (.ofNat i) = some v := by unfold Logic.getPropP; rw [hf]; rfl
  exact ⟨v, Logic.run_getProp hp⟩

/-- An optional Number converts to an integer without running code. -/
theorem run_integer_opt {call : CallFn} {v : Value} (hv : ValueHasType W v optNumber) (bound : Nat) :
    ∃ n, run (Builtins.Array.integer call v bound) s = (.ok n, s) := by
  obtain ⟨x, hx⟩ := run_toNumber_opt (s := s) (call := call) hv
  simp only [Builtins.Array.integer, run_bind, hx]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  rename_i _ hfin
  have hf : x.toIntegerOrInfinity.isFinite = true := by simpa using hfin
  obtain ⟨r, hr⟩ : ∃ r, x.toIntegerOrInfinity.toRat? = some r :=
    Option.isSome_iff_exists.mp (by simp [Number.toRat?, hf])
  simp [hr, run_pure]

/-- A loop over a range whose steps below its end run no code and keep an invariant. -/
theorem run_forIn_range {β : Type} (P : β → Prop) (n : Nat) (f : Nat → β → M (ForInStep β))
    (h : ∀ i acc, i < n → P acc → ∃ r, run (f i acc) s = (.ok r, s) ∧ P r.value) (init : β) (hi : P init) :
    ∃ r, run (forIn [:n] init f) s = (.ok r, s) ∧ P r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : ∀ (xs : List Nat), (∀ x ∈ xs, x < n) → ∀ init, P init → ∃ r, run (forIn xs init f) s = (.ok r, s) ∧ P r := by
    intro xs
    induction xs with
    | nil => intro _ init hi; exact ⟨init, rfl, hi⟩
    | cons x xs ih =>
      intro hxs init hi
      rw [List.forIn_cons, run_bind]
      obtain ⟨r, hr, hp⟩ := h x init (hxs x (by simp)) hi
      rw [hr]
      cases r with
      | done b => exact ⟨b, rfl, hp⟩
      | yield b => exact ih (fun y hy => hxs y (by simp [hy])) b hp
  refine this _ (fun x hx => ?_) init hi
  simp only [Std.Legacy.Range.size, List.mem_range'] at hx
  omega

/-- `forIn_then` for a loop over a range. -/
theorem forIn_range_then {β γ : Type} {s : State} (P : β → Prop) {n : Nat} {f : Nat → β → M (ForInStep β)}
    {init : β} {k : β → M γ} {Q : Except Abort γ × State → Prop}
    (h : ∀ i acc, i < n → P acc → ∃ r, run (f i acc) s = (.ok r, s) ∧ P r.value) (hi : P init)
    (hk : ∀ r, P r → Q (run (k r) s)) :
    Q (match run (forIn [:n] init f) s with
      | (.ok a, s') => run (k a) s'
      | (.error e, s') => (.error e, s')) := by
  obtain ⟨r, hr, hp⟩ := run_forIn_range P n f h init hi
  rw [hr]
  exact hk r hp

set_option maxRecDepth 100000 in
theorem findBuiltin_arraySearch {m : String} (h : m = "indexOf" ∨ m = "includes") :
    findBuiltin ("Array.prototype." ++ m) =
      some { name := "Array.prototype." ++ m, call := fun _ => Builtins.Array.search m } := by
  rcases h with rfl | rfl <;> rfl

/-- `indexOf` and `includes` of arrays. -/
theorem builtinOK_arraySearch {m : String} (hm : m = "indexOf" ∨ m = "includes") (t : Ty) :
    BuiltinOK ("Array.prototype." ++ m)
      (.fn [] (.array t true) [t, optNumber] none (if m = "includes" then .boolean else .number)) := by
  refine builtinOK_pure (findBuiltin_arraySearch hm) fun W s call thisV args hs hthis hargs => ?_
  obtain ⟨l, rfl, hview⟩ := ValueHasType.arrayView (σ := []) hs (by simpa using hthis)
  obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
  have hlen := hview.length ho hk call
  obtain ⟨n, hn⟩ := run_integer_opt (s := s) (call := call) (args_two hargs).2 (len + 1)
  have hk' : ∀ i, i < len → (∃ v, run (Builtins.Array.getIndex call l i) s = (.ok v, s)) ∧
      run (Builtins.Array.hasIndex l i) s = (.ok true, s) :=
    fun i hi => ⟨hview.getIndex ho hk hi call, hview.hasIndex ho hk hi⟩
  generalize hres : (if m = "includes" then Ty.boolean else Ty.number) = res
  have hfail : ValueHasType W (if m = "includes" then .bool false else .number (.ofInt (-1))) res := by
    rcases hm with rfl | rfl <;> simp [← hres, ValueHasType]
  have hfound : ∀ k, ValueHasType W (if m = "includes" then .bool true else Builtins.Array.num k) res := by
    intro k; rcases hm with rfl | rfl <;> simp [← hres, ValueHasType, Builtins.Array.num]
  rcases hm with rfl | rfl <;>
    simp only [Builtins.Array.search, Builtins.Object.toObject, run_bind, run_pure, hlen, String.reduceBEq,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hfail hfound ⊢ <;>
    (by_cases h0 : len = 0
     · simp only [h0, ↓reduceIte, run_pure]; exact ⟨_, rfl, hfail, trivial⟩
     simp only [h0, ↓reduceIte, run_bind, hn]
     split
     · simp only [run_pure]; exact ⟨_, rfl, hfail, trivial⟩
     generalize (if n < 0 then (Int.ofNat len + n).toNat else min n.toNat (len - 1)) = st
     rw [run_bind]
     refine forIn_range_then (init := ((none : Option Value), ()))
       (Q := fun o => ∃ v, o = (.ok v, s) ∧ ValueHasType W v res ∧ v.Valid s)
       (fun (acc : Option Value × Unit) => ∀ v, acc.1 = some v → ValueHasType W v res ∧ v.Valid s)
       (fun i acc hi _ => ?_) (fun v h => by cases h) (fun r hr => ?_)
     · obtain ⟨⟨v, hv⟩, hh⟩ := hk' (st + i) (by omega)
       simp only [run_bind, hh, hv, ↓reduceIte]
       repeat' split
       all_goals first
         | refine ⟨_, run_pure _, fun v' hv' => ?_⟩
           simp only [ForInStep.value, Option.some.injEq] at hv'
           subst hv'
           exact ⟨by first | exact hfound 0 | exact hfound _, by simp [Builtins.Array.num, Value.Valid]⟩
         | exact ⟨_, run_pure _, fun v' hv' => by simp at hv'⟩
     · rcases h : r.1 with _ | v
       · simp only [run_pure]; exact ⟨_, rfl, hfail, trivial⟩
       · simp only [run_pure]; exact ⟨v, rfl, hr v h⟩)

end reads

end JS.Types
