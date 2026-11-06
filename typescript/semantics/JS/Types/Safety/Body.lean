import JS.Types.Safety.Call
import JS.Types.Safety.Stmts
import JS.Logic.Stmt

/-!
# Calls of closures

A call of a closure of the fragment runs its body in a new function environment record that binds
its parameters to the arguments, declares its lexical names and, for an ordinary function, binds
`arguments`. The record is typed with the parameter and declared types under the call's
instantiation followed by the closure's substitution; the body's context matches it, and the
call's outcome follows from the body's.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw paramBindings)

/-- Binding identifier parameters in the newest record, where they are declared and
uninitialized, at each fuel: out of fuel, or the parameters bound. -/
theorem run_bindParams_idents (s0 : State) :
    ∀ (names : List String) (args : List Value) (pre post : List (String × Binding)) (R : EnvRec),
      R.vars = pre ++ names.map (fun x => (x, ⟨none, true⟩)) ++ post → names.Nodup →
      (∀ x ∈ names, x ∉ pre.map Prod.fst ∧ x ∉ post.map Prod.fst) → ∀ i,
      (∃ s', run (bindParams i s0.envs.size (names.map .ident) none args)
        { s0 with envs := s0.envs.push R } = (.error .outOfFuel, s')) ∨
      run (bindParams i s0.envs.size (names.map .ident) none args) { s0 with envs := s0.envs.push R } =
        (.ok ⟨⟩, { s0 with envs := s0.envs.push { R with vars := pre ++ paramBindings names args ++ post } })
  | [], args, pre, post, R, hv, _, _, i => by
    cases i with
    | zero => exact .inl ⟨_, rfl⟩
    | succ i =>
      refine .inr ?_
      have : ({ R with vars := pre ++ paramBindings [] args ++ post } : EnvRec) = R := by
        cases R; simp_all [paramBindings]
      rw [this]; rfl
  | x :: xs, args, pre, post, R, hv, hnd, hfresh, i => by
    have hx := hfresh x (by simp)
    have hxs : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hrest : x ∉ (xs.map (fun x => (x, ({ value := none, mutable := true } : Binding))) ++ post).map Prod.fst := by
      simp only [List.map_append, List.map_map, List.mem_append, not_or]
      exact ⟨by simpa [Function.comp_def] using hxs, hx.2⟩
    have hlook : R.vars.lookup x = some ⟨none, true⟩ := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append,
        Logic.lookup_append_none (Logic.lookup_none_of_not_mem hx.1)]
      simp
    let a := args.headD .undefined
    let R' : EnvRec :=
      { R with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ xs.map (fun x => (x, ⟨none, true⟩)) ++ post }
    have hR' : Logic.updateVars R.vars x { (⟨none, true⟩ : Binding) with value := some a } = R'.vars := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append, Logic.updateVars_mid hx.1 hrest]
      simp [R']
    have hstep : ∀ j, run (bindPattern (j + 1) s0.envs.size .init (.ident x) a)
        { s0 with envs := s0.envs.push R } = (.ok ⟨⟩, { s0 with envs := s0.envs.push R' }) := by
      intro j
      show run (initializeBinding _ x a) _ = _
      rw [Logic.run_initializeBinding Logic.env?_top hlook]
      simp only [Logic.writeBinding, Logic.push_set, hR']
      rfl
    have hih := run_bindParams_idents s0 xs args.tail (pre ++ [(x, ⟨some a, true⟩)]) post R' rfl
      (List.nodup_cons.1 hnd).2 (fun y hy => by
        have := hfresh y (by simp [hy])
        refine ⟨?_, this.2⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
          not_or]
        exact ⟨this.1, fun h => hxs (h ▸ hy)⟩)
    have heq : ({ R' with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ paramBindings xs args.tail ++ post } : EnvRec) =
        { R with vars := pre ++ paramBindings (x :: xs) args ++ post } := by
      cases args <;> simp [R', paramBindings, a]
    cases i with
    | zero => exact .inl ⟨_, rfl⟩
    | succ i =>
      cases i with
      | zero =>
        refine .inl ⟨{ s0 with envs := s0.envs.push R }, ?_⟩
        cases args <;> simp [bindParams, bindPattern, run_throw]
      | succ i =>
        have hb : run (bindParams (i + 2) s0.envs.size ((x :: xs).map .ident) none args)
            { s0 with envs := s0.envs.push R } =
            run (bindParams (i + 1) s0.envs.size (xs.map .ident) none args.tail)
              { s0 with envs := s0.envs.push R' } := by
          cases args with
          | nil =>
            have h := hstep i
            simp only [a, List.headD_nil] at h
            simp only [List.map_cons, bindParams, run_bind]
            rw [h]
            rfl
          | cons a' as =>
            have h := hstep i
            simp only [a, List.headD_cons] at h
            simp only [List.map_cons, bindParams, run_bind]
            rw [h]
            rfl
        rw [hb, ← heq]
        exact hih (i + 1)

end JS.Types

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw paramBindings)

/-- The function environment record of a call of an arrow closure once its parameters and the
lexical declarations of its body are instantiated. -/
def arrowCallRec (c : Closure) (names : List String) (args : List Value) (lex : List (String × Bool)) :
    EnvRec :=
  { vars := paramBindings names args ++ lex.map fun p => (p.1, ⟨none, p.2⟩), outer := some c.env }

/-- The state in which the body of a call of a closure of the fragment runs. -/
def callState (s : State) (c : Closure) (l : Loc) (thisV : Value) (names : List String)
    (args : List Value) (lex : List (String × Bool)) : State :=
  if c.kind matches .arrow then { s with envs := s.envs.push (arrowCallRec c names args lex) }
  else { s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args),
                envs := s.envs.push (Logic.callEnvRec c l thisV s.objs.size names args lex) }

/-- The value of a call whose body completed. -/
def bodyResult : Completion → M Value
  | .ret v => pure v
  | _ => pure .undefined

/-- A call of a closure of the fragment, at each fuel: out of fuel, or its body in the
instantiated state. -/
theorem run_callFunction_closure {s : State} {l : Loc} {o : Obj} {c : Closure} {nm : Option String}
    {names : List String} {body : List Stmt} {fk : FunctionKind} {thisV : Value} {args : List Value}
    (ho : s.obj? l = some o) (hk : o.kind = .closure c)
    (hcode : c.code = .function (.mk nm (names.map .ident) none body fk))
    (hck : c.kind = .normal ∨ c.kind = .arrow) (hvar : varNames body = []) (hfun : functionDecls body = [])
    (hnodup : (names ++ (lexicalNames body).map Prod.fst).Nodup)
    (harg : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst) (k : Nat) :
    (∃ s', run (callFunction k (.object l) thisV args) s = (.error .outOfFuel, s')) ∨
    ∃ j, run (callFunction k (.object l) thisV args) s =
      run (evalStmts j s.envs.size body >>= bodyResult) (callState s c l thisV names args (lexicalNames body)) := by
  have hargs : names.contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.1
  have hlex : ((lexicalNames body).map Prod.fst).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.2
  have hnd := List.nodup_append.1 hnodup
  cases k with
  | zero => exact .inl ⟨_, rfl⟩
  | succ k =>
  rcases hck with hck | hck
  · simp only [callFunction, run_bind, Logic.run_getObj ho, hk, hck, Bool.false_eq_true, ↓reduceIte,
      newFunctionEnv, Logic.run_allocEnv]
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push (Logic.callEnv c l thisV) }, ?_⟩
      simp only [evalBody, run_throw]
      rfl
    | succ k =>
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push (Logic.callEnv c l thisV) }, ?_⟩
      simp [evalBody, hck, hcode, instantiateFunction, run_throw]
      rfl
    | succ i =>
    simp only [evalBody, hck, hcode, run_bind]
    simp only [instantiateFunction, hcode, hck, Logic.flatMap_boundNames_idents,
      Logic.any_containsExpression_idents, hvar, hfun, List.map_nil, List.append_nil, hargs, hlex,
      Bool.false_or, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      List.forIn_nil, pure_bind, bind_assoc, instantiateLexical, run_bind]
    let s0 : State := { s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) }
    let A : List (String × Binding) := [("arguments", ⟨some (.object s.objs.size), false⟩)]
    let R1 : EnvRec := { Logic.callEnv c l thisV with vars := A }
    let R2 : EnvRec := { R1 with vars := A ++ names.map fun x => (x, ⟨none, true⟩) }
    let R3 : EnvRec := { R2 with vars := A ++ paramBindings names args ++ [] }
    have e1 := Logic.run_createUnmappedArgumentsObject (s := { s with envs := s.envs.push (Logic.callEnv c l thisV) }) args
    have e2 : run (declare s.envs.size "arguments" false (some (.object s.objs.size)))
        { s0 with envs := s0.envs.push (Logic.callEnv c l thisV) } = (.ok ⟨⟩, { s0 with envs := s0.envs.push R1 }) := by
      rw [show s.envs.size = s0.envs.size from rfl, Logic.run_declare (Logic.env?_top (s := s0)) rfl,
        Logic.push_set]
      rfl
    have e3 := Logic.run_forIn_declare s0 true names R1 hnd.1 (fun x hx => by
      have : (x == "arguments") = false := by
        simpa using (fun e => harg (by simp [e ▸ hx]) : x ≠ "arguments")
      simp [R1, A, List.lookup_cons, this])
    dsimp only [s0, R1, A, Logic.callEnv] at e1 e2 e3
    simp only [e1, e2, e3]
    have hb := run_bindParams_idents s0 names args A [] R2 (by simp [R2, A]) hnd.1 (fun x hx =>
      ⟨by simpa [A] using (fun e => harg (by simp [e ▸ hx]) : x ≠ "arguments"), by simp⟩) i
    dsimp only [s0, R3, R2, R1, A, Logic.callEnv] at hb
    rcases hb with ⟨s', hs'⟩ | hs'
    · refine .inl ⟨s', ?_⟩
      simp only [hs']
    · have e4 := Logic.run_forIn_declare_lexical s0 (lexicalNames body) R3 hnd.2.1 (fun p hp => by
        apply Logic.lookup_none_of_not_mem
        simp only [R3, A, List.append_nil, List.map_append, Logic.paramBindings_keys, List.map_cons,
          List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => harg (by simp [← e, List.mem_map_of_mem hp]),
          fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hp) rfl⟩)
      dsimp only [s0, R3, R2, R1, A, Logic.callEnv] at e4
      simp only [hs', e4]
      refine .inr ⟨i + 1, ?_⟩
      simp only [run_pure, callState, hck, Logic.callEnvRec, List.append_nil, Bool.false_eq_true,
        ↓reduceIte]
      generalize run (evalStmts (i + 1) s.envs.size body) _ = r
      rcases r with ⟨r, s'⟩
      rcases r with e | a
      · rfl
      · cases a <;> rfl
  · simp only [callFunction, run_bind, Logic.run_getObj ho, hk, hck, Bool.false_eq_true, ↓reduceIte,
      newFunctionEnv, Logic.run_allocEnv]
    let R0 : EnvRec := { outer := some c.env, thisBinding := none }
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push R0 }, ?_⟩
      simp only [evalBody, run_throw]
      rfl
    | succ k =>
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push R0 }, ?_⟩
      simp [evalBody, hck, hcode, instantiateFunction, run_throw]
      rfl
    | succ i =>
    simp only [evalBody, hck, hcode, run_bind]
    simp only [instantiateFunction, hcode, hck, Logic.flatMap_boundNames_idents,
      Logic.any_containsExpression_idents, hvar, hfun, List.map_nil, List.append_nil, hargs, hlex,
      Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.forIn_nil, pure_bind, bind_assoc, instantiateLexical, run_bind]
    let R2 : EnvRec := { R0 with vars := [] ++ names.map fun x => (x, ⟨none, true⟩) }
    let R3 : EnvRec := { R2 with vars := [] ++ paramBindings names args ++ [] }
    have e3 := Logic.run_forIn_declare s true names R0 hnd.1 (fun x _ => rfl)
    dsimp only [R0] at e3
    simp only [e3]
    have hb := run_bindParams_idents s names args [] [] R2 (by simp [R2]) hnd.1
      (fun x _ => ⟨by simp, by simp⟩) i
    dsimp only [R3, R2, R0] at hb
    rcases hb with ⟨s', hs'⟩ | hs'
    · refine .inl ⟨s', ?_⟩
      simp only [hs']
    · have e4 := Logic.run_forIn_declare_lexical s (lexicalNames body) R3 hnd.2.1 (fun p hp => by
        apply Logic.lookup_none_of_not_mem
        simp only [R3, List.append_nil, List.nil_append, Logic.paramBindings_keys]
        exact fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hp) rfl)
      dsimp only [R3, R2, R0] at e4
      simp only [hs', e4]
      refine .inr ⟨i + 1, ?_⟩
      simp only [run_pure, callState, hck, arrowCallRec, List.append_nil, List.nil_append, ↓reduceIte]
      generalize run (evalStmts (i + 1) s.envs.size body) _ = r
      rcases r with ⟨r, s'⟩
      rcases r with e | a
      · rfl
      · cases a <;> rfl
theorem exists_idents : ∀ {params : List Pattern}, params.all Pattern.isIdent = true →
    ∃ names : List String, params = names.map .ident
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨names, rfl⟩ := exists_idents h.2
    cases p with
    | ident x => exact ⟨x :: names, rfl⟩
    | _ => simp at h

theorem listNames_idents (names : List String) : Pattern.listNames (names.map .ident) = names := by
  induction names with
  | nil => rfl
  | cons x xs ih => simp [Pattern.listNames, Pattern.names, ih]

mutual

theorem varNames_stmt_nil : ∀ {st : Stmt}, st.inFragment = true → varNames.stmt st = []
  | .expr _, _ | .empty, _ | .break _, _ | .continue _, _ | .return _, _ | .throw _, _ => by
    simp [varNames.stmt]
  | .decl .let _, _ | .decl .const _, _ => by simp [varNames.stmt]
  | .block body, h => by
    simp only [varNames.stmt]
    exact varNames_nil (by simpa [Stmt.inFragment] using h)
  | .if _ a b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, varNames_stmt_nil h.1.2, List.nil_append]
    cases b with
    | none => rfl
    | some b => exact varNames_stmt_nil (by simpa [Stmt.optInFragment] using h.2)
  | .while _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.2
  | .labeled _ b, h => by
    simp only [varNames.stmt]
    exact varNames_stmt_nil (by simpa [Stmt.inFragment] using h)
  | .decl .var _, h | .funDecl _ _, h | .classDecl _ _, h | .doWhile _ _, h | .for _ _ _ _, h
  | .forOf _ _ _ _, h | .try _ _ _, h | .switch _ _, h => by simp [Stmt.inFragment] at h

theorem varNames_nil : ∀ {body : List Stmt}, Stmt.listInFragment body = true → varNames body = []
  | [], _ => rfl
  | st :: body, h => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    simp only [varNames, varNames_stmt_nil h.1, varNames_nil h.2, List.append_nil]

end

/-- Binding named parameters: each parameter's current type holds of its argument, and of its
declared type; the facts about other names are unchanged. -/
theorem bindsParams_idents {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} :
    ∀ (names : List String) (args : List Value) (ps : List Ty) (Φ : Flow) (Φ' : Fl),
    BindsParams Γ (some Φ) (names.map .ident) ps Φ' → names.Nodup →
    ArgsHaveTypes W args (ps.map (·.subst σ)) none →
    ∃ Ψ, Φ' = some Ψ ∧ (∀ y, y ∉ names → Ψ.typeOf Γ y = Φ.typeOf Γ y) ∧
      (∀ y t b, (paramBindings names args).lookup y = some b → Ψ.typeOf Γ y = some t →
        ∀ v, b.value = some v → ValueHasType W v (t.subst σ)) ∧
      (∀ y vt b, Γ.lookup y = some vt → (paramBindings names args).lookup y = some b →
        ∀ v, b.value = some v → ValueHasType W v (vt.ty.subst σ)) ∧
      (∀ p ∈ Ψ.types, p ∈ Φ.types ∨ p.1 ∈ names) ∧ (∀ p ∈ Ψ.bounds, p ∈ Φ.bounds)
  | [], args, ps, Φ, Φ', h, _, _ => by
    cases h
    exact ⟨Φ, rfl, fun _ _ => rfl, fun y t b hb => by simp [paramBindings] at hb,
      fun y vt b _ hb => by simp [paramBindings] at hb, fun p hp => .inl hp, fun p hp => hp⟩
  | x :: xs, args, τ :: ps, Φ, Φ', h, hnd, ha => by
    cases h with
    | cons hp hrest =>
    cases hp with
    | ident hx hsub _ =>
    rename_i vt
    have hxs : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hv : ∀ v, (args.headD .undefined) = v → ValueHasType W v (τ.subst σ) := by
      intro v hv; subst hv
      cases args with
      | nil => exact ha _ (by simp)
      | cons a as => exact ha.1
    have ha' : ArgsHaveTypes W args.tail (ps.map (·.subst σ)) none := by
      cases args with
      | nil => exact fun p hp => ha p (List.mem_cons_of_mem _ hp)
      | cons a as => exact ha.2
    obtain ⟨Ψ, rfl, hoth, hcur, hdecl, htys, hbds⟩ :=
      bindsParams_idents xs args.tail ps (Φ.init x τ) Φ' hrest (List.nodup_cons.1 hnd).2 ha'
    have hpb : paramBindings (x :: xs) args = (x, ⟨some (args.headD .undefined), true⟩) ::
        paramBindings xs args.tail := by
      cases args <;> rfl
    refine ⟨Ψ, rfl, fun y hy => ?_, fun y t b hb ht v hbv => ?_, fun y vt' b hy hb v hbv => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · simp only [List.mem_cons, not_or] at hy
      rw [hoth y hy.2]
      exact Flow.assign_typeOf_other Γ Φ x y τ hy.1
    · rw [hpb] at hb
      by_cases hyx : y = x
      · subst hyx
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hb
        subst hb
        rw [hoth y hxs, show (Φ.init y τ).typeOf Γ y = some τ from Flow.assign_typeOf_self Γ Φ y τ] at ht
        cases ht; cases hbv
        exact hv _ rfl
      · have : (y == x) = false := by simpa using hyx
        simp only [List.lookup_cons, this] at hb
        exact hcur y t b hb ht v hbv
    · rw [hpb] at hb
      by_cases hyx : y = x
      · subst hyx
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hb
        subst hb; cases hbv
        rw [hx] at hy; cases hy
        exact (hv _ rfl).of_subtype (sub_subst σ _ _ hsub)
      · have : (y == x) = false := by simpa using hyx
        simp only [List.lookup_cons, this] at hb
        exact hdecl y vt' b hy hb v hbv
    · rcases htys p hp with hp | hp
      · simp only [Flow.init, Flow.assign, Flow.forget, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact .inr (by simp)
        · exact .inl (List.mem_filter.mp hp).1
      · exact .inr (List.mem_cons_of_mem _ hp)
    · have := hbds p hp
      simp only [Flow.init, Flow.assign, Flow.forget] at this
      exact (List.mem_filter.mp this).1
  | _ :: _, _, [], _, _, h, _, _ => by cases h

end JS.Types
