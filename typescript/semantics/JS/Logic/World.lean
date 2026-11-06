import JS.Logic.Builtins

/-!
# Preservation

How the state updates of evaluation keep a world a world and keep the cells of an earlier state:
allocation of objects and environment records, and writes to cells allocated after an earlier
world `s₀`. Name resolution and property lookup that succeed in a state succeed the same way in
any extension of it.
-/

namespace JS.Logic

section preservation

variable {s₀ s : State}

theorem World.pushObj (hw : World s) {o : Obj}
    (ho : ObjWF { s with objs := s.objs.push o } s.objs.size o) :
    World { s with objs := s.objs.push o } :=
  hw.of_extends (Extends.pushObj o) (hw.cells.pushObj ho)

theorem World.pushEnv (hw : World s) {r : EnvRec} (hr : EnvWF s s.envs.size r) :
    World { s with envs := s.envs.push r } :=
  hw.of_extends (Extends.pushEnv r) (hw.cells.pushEnv hr)

/-- Writing a binding of a record allocated after the world `s₀`. -/
theorem World.write (hw₀ : World s₀) (hx : Extends s₀ s) (hc : CellsWF s) {l : EnvLoc}
    {r : EnvRec} {x : String} {b : Binding} (hl : s₀.envs.size ≤ l) (he : s.env? l = some r)
    (hv : ∀ v, b.value = some v → v.Valid s) :
    World (JS.Logic.writeBinding s l r x b) ∧ Extends s₀ (JS.Logic.writeBinding s l r x b) := by
  have hx' : Extends s₀ (JS.Logic.writeBinding s l r x b) := hx.setEnv hl _
  refine ⟨hw₀.of_extends hx' (hc.setEnv ?_), hx'⟩
  have hr := hc.envs l r he
  refine ⟨hr.outer, fun xb hxb v hv' => ?_, hr.this⟩
  simp only [updateVars, List.mem_map] at hxb
  obtain ⟨⟨y, b'⟩, hm, rfl⟩ := hxb
  by_cases hy : y = x
  · simp only [hy, ↓reduceIte] at hv'; exact hv v hv'
  · simp only [hy, ↓reduceIte] at hv'; exact hr.vars _ hm v hv'

/-- Writing an object allocated after the world `s₀`. -/
theorem World.setObj (hw₀ : World s₀) (hx : Extends s₀ s) (hc : CellsWF s) {l : Loc} {o : Obj}
    (hl : s₀.objs.size ≤ l) (ho : ObjWF s l o) :
    World { s with objs := s.objs.set! l o } ∧ Extends s₀ { s with objs := s.objs.set! l o } :=
  ⟨hw₀.of_extends (hx.setObj hl o) (hc.setObj ho), hx.setObj hl o⟩

theorem ObjWF.numberArray {p l : Loc} {xs : Array Number} (hp : p < l) (hs : xs.size ≤ 2^32 - 1) :
    ObjWF s l (JS.Logic.numberArray p xs) :=
  ⟨fun q hq => by simp [JS.Logic.numberArray] at hq; subst hq; exact hp, fun _ h => by simp [JS.Logic.numberArray] at h,
   ⟨by simpa [JS.Logic.numberArray] using hs, fun e he v hv => by
     simp only [Array.mem_map] at he
     obtain ⟨a, _, rfl⟩ := he
     cases hv; trivial⟩⟩

theorem paramBindings_values {names : List String} {args : List Value} {xb : String × Binding}
    (h : xb ∈ paramBindings names args) {v : Value} (hv : xb.2.value = some v) :
    v ∈ args ∨ v = .undefined := by
  induction names generalizing args with
  | nil => simp [paramBindings] at h
  | cons y ys ih =>
    cases args with
    | nil =>
      simp only [paramBindings, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hv; exact Or.inr hv.symm
      · exact ih h
    | cons a as =>
      simp only [paramBindings, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hv; exact Or.inl (by simp [hv])
      · rcases ih h with h' | h'
        · exact Or.inl (by simp [h'])
        · exact Or.inr h'

theorem EnvWF.callEnvRec {c : Closure} {l : Loc} {thisV : Value} {names : List String}
    {args : List Value} {lex : List (String × Bool)} (hc : c.env < s.envs.size)
    (hl : l < s.objs.size) (ht : thisV.Valid s) (ha : ∀ a ∈ args, a.Valid s) :
    EnvWF s s.envs.size (JS.Logic.callEnvRec c l thisV names args lex) := by
  refine ⟨fun o ho => by simp [JS.Logic.callEnvRec] at ho; subst ho; exact hc,
    fun xb hxb v hv => ?_, fun b hb => ?_⟩
  · simp only [JS.Logic.callEnvRec, List.mem_append, List.mem_map] at hxb
    rcases hxb with h | ⟨p, _, rfl⟩
    · rcases paramBindings_values h hv with h' | rfl
      · exact ha v h'
      · trivial
    · cases hv
  · simp [JS.Logic.callEnvRec] at hb; subst hb
    exact ⟨fun v hv => by cases hv; exact ht, fun f hf => by cases hf; exact hl, trivial⟩

end preservation

/-! ## Lookups in extensions -/

section lookups

variable {s s' : State}

theorem lookupBinding_extends (hx : Extends s s') {env : EnvLoc} {x : String} {r} :
    lookupBinding s env x = some r → lookupBinding s' env x = some r := by
  induction env using Nat.strongRecOn with
  | _ env ih =>
    intro h
    rw [lookupBinding_eq] at h ⊢
    have hl : ∀ {e}, s.env? e ≠ none → s'.env? e = s.env? e := fun {e} he => by
      apply hx.env
      cases h' : s.env? e with
      | none => exact absurd h' he
      | some _ => exact lt_of_env? h'
    split at h
    · cases h
    · rename_i rec hrec
      rw [hl (by simp [hrec]), hrec]
      simp only at h ⊢
      split at h
      · exact h
      · split at h
        · cases h
        · simp only [*, Bool.false_eq_true, ↓reduceIte]
          split at h
          · split at h
            · rename_i o _ hlt; simp only [hlt, ↓reduceIte]; exact ih o hlt h
            · cases h
          · cases h

theorem lookupVar_extends (hx : Extends s s') {env : EnvLoc} {x : String} {v : Value}
    (h : lookupVar s env x = some v) : lookupVar s' env x = some v := by
  simp only [lookupVar, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r, hr, hv⟩ := h
  exact ⟨r, lookupBinding_extends hx hr, hv⟩

theorem findPropertyP_extends (hx : Extends s s') {l : Loc} {k : JSString} {r} :
    findPropertyP s l k = some r → findPropertyP s' l k = some r := by
  induction l using Nat.strongRecOn with
  | _ l ih =>
    intro h
    rw [findPropertyP_eq] at h ⊢
    split at h
    · cases h
    · rename_i o ho
      rw [hx.obj l (lt_of_obj? ho), ho]
      simp only at h ⊢
      split at h
      · exact h
      · split at h
        · cases h
        · simp only [*, Bool.false_eq_true, ↓reduceIte]
          split at h
          · exact h
          · split at h
            · rename_i p _ hlt; simp only [hlt, ↓reduceIte]; exact ih p hlt h
            · cases h

theorem getPropP_extends (hx : Extends s s') {l : Loc} {k : JSString} {v : Value}
    (h : getPropP s l k = some v) : getPropP s' l k = some v := by
  simp only [getPropP, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r, hr, hv⟩ := h
  exact ⟨r, findPropertyP_extends hx hr, hv⟩

theorem DenseNumbers.extends (hx : Extends s s') {l : Loc} {xs : Array Number}
    (h : DenseNumbers s l xs) : DenseNumbers s' l xs := by
  unfold DenseNumbers at h ⊢
  rw [hx.obj l (lt_of_obj? h), h, hx.intrinsics]

end lookups

end JS.Logic
