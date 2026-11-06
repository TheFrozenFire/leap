import JS.Types.Safety.Call
import JS.Types.Safety.Scope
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

/-- The state in which the body of a call of a closure of the fragment runs: the call's record,
with the body's function declarations bound to new closures over it. -/
def callState (s : State) (c : Closure) (l : Loc) (thisV : Value) (names : List String)
    (args : List Value) (lex : List (String × Bool)) (fds : List (String × Function)) : State :=
  if c.kind matches .arrow then fnState s (arrowCallRec c names args lex) fds
  else fnState { s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) }
    (Logic.callEnvRec c l thisV s.objs.size names args lex) fds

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
    (hck : c.kind = .normal ∨ c.kind = .arrow) (hvar : varNames body = [])
    (hnodup : (names ++ (lexicalNames body).map Prod.fst ++ (functionDecls body).map Prod.fst).Nodup)
    (harg : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst ++ (functionDecls body).map Prod.fst)
    (hnorm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2) (k : Nat) :
    (∃ s', run (callFunction k (.object l) thisV args) s = (.error .outOfFuel, s')) ∨
    ∃ j, j + 2 ≤ k ∧ run (callFunction k (.object l) thisV args) s =
      run (evalStmts j s.envs.size body >>= bodyResult)
        (callState s c l thisV names args (lexicalNames body) (functionDecls body)) := by
  have hargs : names.contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.1.1
  have hlex : ((lexicalNames body).map Prod.fst).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.1.2
  have hfns : ((functionDecls body).map Prod.fst).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.2
  have hnd₀ := List.nodup_append.1 hnodup
  have hnd := List.nodup_append.1 hnd₀.1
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
      Logic.any_containsExpression_idents, hvar, hargs, hlex, hfns, List.contains_append,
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
      let R4 : EnvRec := { R3 with vars := R3.vars ++ (lexicalNames body).map fun p => (p.1, ⟨none, p.2⟩) }
      have hR4 : ∀ p ∈ functionDecls body, R4.vars.lookup p.1 = none := by
        intro p hp
        apply Logic.lookup_none_of_not_mem
        have hpf : p.1 ∈ (functionDecls body).map Prod.fst := List.mem_map_of_mem hp
        simp only [R4, R3, A, List.append_nil, List.map_append, Logic.paramBindings_keys, List.map_cons,
          List.map_nil, List.map_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨⟨fun e => harg (by simp [← e, hpf]), fun hm => hnd₀.2.2 _ (by simp [hm]) _ hpf rfl⟩,
          fun hm => hnd₀.2.2 _ (by simp at hm ⊢; exact .inr hm) _ hpf rfl⟩
      have e5 := run_fn_loop_push (s := s0) (r := R4) hR4 hnd₀.2.1 hnorm
      dsimp only [s0, R4, R3, R2, R1, A, Logic.callEnv] at e4 e5
      simp only [hs', e4, e5]
      refine .inr ⟨i + 1, by omega, ?_⟩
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
      Logic.any_containsExpression_idents, hvar, hargs, hlex, hfns, List.contains_append,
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
      let R4 : EnvRec := { R3 with vars := R3.vars ++ (lexicalNames body).map fun p => (p.1, ⟨none, p.2⟩) }
      have hR4 : ∀ p ∈ functionDecls body, R4.vars.lookup p.1 = none := by
        intro p hp
        apply Logic.lookup_none_of_not_mem
        have hpf : p.1 ∈ (functionDecls body).map Prod.fst := List.mem_map_of_mem hp
        simp only [R4, R3, List.append_nil, List.nil_append, List.map_append, Logic.paramBindings_keys,
          List.map_map, List.mem_append, not_or]
        exact ⟨fun hm => hnd₀.2.2 _ (by simp [hm]) _ hpf rfl,
          fun hm => hnd₀.2.2 _ (by simp at hm ⊢; exact .inr hm) _ hpf rfl⟩
      have e5 := run_fn_loop_push (s := s) (r := R4) hR4 hnd₀.2.1 hnorm
      dsimp only [R4, R3, R2, R0] at e4 e5
      simp only [hs', e4, e5]
      refine .inr ⟨i + 1, by omega, ?_⟩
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
  | .decl .let _, _ | .decl .const _, _ | .funDecl _ _, _ => by simp [varNames.stmt]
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
  | .doWhile b _, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.1
  | .labeled _ b, h => by
    simp only [varNames.stmt]
    exact varNames_stmt_nil (by simpa [Stmt.inFragment] using h)
  | .for none _ _ b, h | .for (some (.expr _)) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, List.nil_append]
    exact varNames_stmt_nil h.2
  | .try block handler fin, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, varNames_nil h.1.1, List.nil_append]
    rcases handler with _ | ⟨_ | _, hb⟩ <;> rcases fin with _ | fb <;>
      simp_all [varNames.handler, varNames.finalizer, Stmt.handlerInFragment, Stmt.finInFragment, varNames_nil]
  | .for (some (.decl .let _)) _ _ b, h | .for (some (.decl .const _)) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, List.nil_append]
    exact varNames_stmt_nil h.2
  | .forOf (some .let) _ _ b, h | .forOf (some .const) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.2
  | .switch _ cases, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_cases_nil h.2
  | .decl .var _, h | .classDecl _ _, h | .for (some (.decl .var _)) _ _ _, h
  | .forOf none _ _ _, h | .forOf (some .var) _ _ _, h => by simp [Stmt.inFragment] at h

theorem varNames_cases_nil : ∀ {cases : List (Option Expr × List Stmt)}, Stmt.casesInFragment cases = true →
    varNames.cases cases = []
  | [], _ => rfl
  | (_, body) :: cases, h => by
    simp only [Stmt.casesInFragment, Bool.and_eq_true] at h
    simp only [varNames.cases, varNames_nil h.1.1.2, varNames_cases_nil h.2, List.append_nil]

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

section subst

variable {σ σc : List (String × Ty)} {tps : List String} {Γc : Ctx}

/-- A type of the closure's context means the same under the call's substitution. -/
theorem subst_call_outer (hσ : σ.map (·.1) = tps)
    (htps : tps.all (!Γc.tvars.contains ·) = true) {t : Ty} (ht : Γc.wf t = true) :
    t.subst (σ ++ σc) = t.subst σc := by
  apply Ty.subst_congr
  intro a ha
  have hin : a ∈ Γc.tvars := by
    simpa using List.all_eq_true.mp ht a ha
  have hnot : a ∉ tps := by
    intro h
    have := List.all_eq_true.mp htps a h
    simp [hin] at this
  rw [List.lookup_append, lookup_none_of_keys hσ hnot, Option.none_or]

/-- A component of the function type under its own binders, instantiated by the call, is the
component under the call's substitution. -/
theorem subst_call_inner (hσ : σ.map (·.1) = tps) (hcl : Closed σc) (t : Ty) :
    (t.subst (Ty.under σc tps)).subst σ = t.subst (σ ++ σc) := by
  rw [Ty.subst_subst (hcl.under tps)]
  apply Ty.subst_congr
  intro a _
  rw [List.lookup_append, List.lookup_append, Ty.lookup_under]
  by_cases ha : a ∈ tps
  · simp only [ha, ↓reduceIte, Option.none_or]
    have hs := lookup_isSome_of_mem (l := σ) (x := a) (by rw [hσ]; exact ha)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    simp [hu]
  · simp [ha, lookup_none_of_keys hσ ha]

end subst

section entry

/-- The function environment record of a call once instantiated: maybe `arguments`, the
parameters bound to the arguments, and the body's declarations uninitialized. -/
def entryRec (c : Closure) (A : List (String × Binding)) (names : List String) (args : List Value)
    (lex : List (String × Bool)) (tb : Option ThisBinding) : EnvRec :=
  { vars := A ++ paramBindings names args ++ declared lex, outer := some c.env, thisBinding := tb }

/-- The store typing of a call's record: the declared types of the parameters and body
declarations. -/
def entryTy (σ : List (String × Ty)) (ds : List (String × VarTy)) : List (String × Ty) :=
  ds.map fun d => (d.1, d.2.ty.subst σ)

/-- The bindings of a call's record that closures created in the body assign. -/
def entryShared (ia : List String) (ds : List (String × VarTy)) : List String :=
  (ds.filter fun d => d.2.mutable && ia.contains d.1).map (·.1)

theorem paramBindings_lookup {names : List String} {args : List Value} {x : String} (hx : x ∈ names) :
    ∃ v, (paramBindings names args).lookup x = some ⟨some v, true⟩ := by
  induction names generalizing args with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; cases args <;> simp [paramBindings]
    · have hx' : x ∈ ys := by simpa [hxy] using hx
      have : (x == y) = false := by simpa using hxy
      cases args with
      | nil => simpa [paramBindings, List.lookup_cons, this] using ih (args := []) hx'
      | cons a as => simpa [paramBindings, List.lookup_cons, this] using ih (args := as) hx'

theorem paramBindings_lookup_none {names : List String} {args : List Value} {x : String}
    (hx : x ∉ names) : (paramBindings names args).lookup x = none :=
  Logic.lookup_none_of_not_mem (by rw [Logic.paramBindings_keys]; exact hx)

theorem lookup_decls_map {decls : List (String × VarTy)} {x : String} :
    (decls.map (fun d => (d.1, (⟨none, d.2.mutable⟩ : Binding)))).lookup x =
      (decls.lookup x).map fun vt => ⟨none, vt.mutable⟩ := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨y, vt⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp only [this]
      exact ih

theorem lookup_entryTy_mem {σ : List (String × Ty)} {ds : List (String × VarTy)} {x : String} {vt : VarTy}
    (h : ds.lookup x = some vt) : (x, vt.ty.subst σ) ∈ entryTy σ ds := by
  have := lookup_mem h
  exact List.mem_map.mpr ⟨(x, vt), this, rfl⟩

end entry

section callflow

variable {W : StoreTy} {s : State} {c : Closure} {Γc : Ctx} {σc σ : List (String × Ty)}
  {tps : List String} {pdecls decls : List (String × VarTy)} {names : List String}
  {args : List Value} {A : List (String × Binding)} {tb : Option ThisBinding} {recvT res₀ : Ty}
  {ia : List String}

theorem or_eq_none_left {α : Type} {a b : Option α} (h : a.or b = none) : a = none := by
  cases a with
  | none => rfl
  | some _ => simp at h

theorem enter_lookup (x : String) :
    (Γc.enter pdecls tps recvT res₀ ia).lookup x = (pdecls.lookup x).or (Γc.lookup x) := by
  simp only [Ctx.enter, Ctx.lookup, List.lookup_append]

theorem fresh_lookup_none {Γ : Ctx} {xs : List String} (h : Γ.fresh xs = true) {x : String}
    (hx : x ∈ xs) : Γ.lookup x = none ∧ x ≠ "arguments" := by
  unfold Ctx.fresh at h
  have := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 x hx
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at this
  exact this

theorem fresh_lookup_none_of_mem {Γ : Ctx} {ds : List (String × VarTy)}
    (h : Γ.fresh (ds.map (·.1)) = true) : ds.lookup "arguments" = none := fresh_arguments h

theorem lookup_none_of_not_mem_keys {β : Type} {l : List (String × β)} {x : String}
    (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact h (List.mem_map_of_mem hp)

theorem entryShared_iff {ia : List String} {ds : List (String × VarTy)} (hnd : (ds.map (·.1)).Nodup)
    {x : String} {vt : VarTy} (h : ds.lookup x = some vt) :
    x ∈ entryShared ia ds ↔ vt.mutable = true ∧ x ∈ ia := by
  simp only [entryShared, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨y, vt'⟩, ⟨hm, hmut, hcw⟩, rfl⟩
    have := nodup_mem_eq_vt hnd (lookup_mem h) hm
    subst this
    exact ⟨hmut, hcw⟩
  · rintro ⟨hmut, hcw⟩
    exact ⟨(x, vt), ⟨lookup_mem h, hmut, hcw⟩, rfl⟩

theorem FlowOK.call {W' : StoreTy} {s' : State} {R : EnvRec}
    (hclo : FlowOK W s c.env Γc σc (entryFlow []))
    (hsh : ∀ y ∈ ia, ∀ l bs t, Resolves s c.env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l)
    (hwf : Γc.WF) (hσ : σ.map (·.1) = tps) (htps : tps.all (!Γc.tvars.contains ·) = true)
    (hpn : pdecls.map (·.1) = names) (hpm : pdecls.all (·.2.mutable) = true)
    (hfp : Γc.fresh names = true)
    (hfd : (Γc.enter pdecls tps recvT res₀ ia).fresh (decls.map (·.1)) = true)
    (hgrow : Grows (s.pushEnv R) s') (hRo : R.outer = some c.env) (hRu : R.unmodelled = [])
    (hw : W ≼ W') (hwl : W'.envs s.envs.size = some (entryTy (σ ++ σc) (decls ++ pdecls)))
    (hshl : W'.shared s.envs.size = entryShared ia (decls ++ pdecls))
    (hscope : ∀ y l bs t, Resolves s' c.env y l → W'.envs l = some bs → (y, t) ∈ bs →
      (Γc.lookup y).isSome = true)
    (hRp : ∀ x ∈ names, R.vars.lookup x = (paramBindings names args).lookup x)
    (hRd : ∀ x vt, decls.lookup x = some vt → ∃ b, R.vars.lookup x = some b ∧
      (vt.mutable = true → b.mutable = true) ∧ ∀ v, b.value = some v → ValueHasType W' v (vt.ty.subst (σ ++ σc)))
    (hRn : ∀ x, x ∉ names → decls.lookup x = none → x ≠ "arguments" → R.vars.lookup x = none)
    {Ψ Ψp : Flow}
    (hcur : ∀ y t b, (paramBindings names args).lookup y = some b →
      Ψp.typeOf (Γc.enter pdecls tps recvT res₀ ia) y = some t →
      ∀ v, b.value = some v → ValueHasType W v (t.subst (σ ++ σc)))
    (htys : ∀ p ∈ Ψp.types, p.1 ∈ names) (hbds : Ψp.bounds = [])
    (hty : Ψ.types = Ψp.types) (hbd : Ψ.bounds = Ψp.bounds)
    (hthis : ∃ v, ThisIs s' s.envs.size v ∧
      ValueHasType W' v ((Γc.enter pdecls tps recvT res₀ ia).this.subst (σ ++ σc))) :
    FlowOK W' s' s.envs.size ((Γc.enter pdecls tps recvT res₀ ia).extend decls) (σ ++ σc) Ψ := by
  let Γ' := Γc.enter pdecls tps recvT res₀ ia
  have hn₀ : (s.pushEnv R).env? s.envs.size = some R := pushEnv_env?_new
  have hn : s'.env? s.envs.size = some R := (hgrow.envs _).trans hn₀
  -- names of the parameters and of the body's declarations
  have hpar : ∀ x, x ∈ names → Γc.lookup x = none ∧ x ≠ "arguments" := fun x hx => fresh_lookup_none hfp hx
  have hdec : ∀ x, x ∈ decls.map (·.1) → Γ'.lookup x = none ∧ x ≠ "arguments" :=
    fun x hx => fresh_lookup_none hfd hx
  have hlook : ∀ x, ((Γc.enter pdecls tps recvT res₀ ia).extend decls).lookup x =
      (decls.lookup x).or ((pdecls.lookup x).or (Γc.lookup x)) := by
    intro x; rw [Ctx.extend_lookup, enter_lookup]
  have hpnd : names.Nodup := hpn ▸ fresh_nodup (decls := pdecls) (hpn ▸ hfp)
  have hdnd : (decls.map (·.1)).Nodup := fresh_nodup hfd
  have hdsnd : ((decls ++ pdecls).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append, hpn]
    refine ⟨hdnd, hpnd, fun a ha b hb hab => ?_⟩
    subst hab
    have := (hdec a ha).1
    rw [enter_lookup] at this
    have hp : (pdecls.lookup a).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hb)
    rw [or_eq_none_left this] at hp; cases hp
  have hparam_none : ∀ x, pdecls.lookup x = none → x ∉ names := by
    intro x hx hm
    have : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hm)
    rw [hx] at this; cases this
  have hdecl_none : ∀ x, decls.lookup x = none → x ∉ decls.map (·.1) := by
    intro x hx hm
    have : (decls.lookup x).isSome = true := lookup_isSome_of_mem hm
    rw [hx] at this; cases this
  have hlocals : ((Γc.enter pdecls tps recvT res₀ ia).extend decls).locals =
      decls.map (·.1) ++ pdecls.map (·.1) := rfl
  have hcw : ((Γc.enter pdecls tps recvT res₀ ia).extend decls).closureWritten = ia := rfl
  refine FlowOK.congr (Φ := Ψp) ?_ hty hbd
  refine ⟨fun x vt hx => ?_, fun y l bs' t hr hwl' hm => ?_, fun x t hx => ?_, fun i a hi => ?_, ?_⟩
  · rw [hlook] at hx
    cases hd : decls.lookup x with
    | some vt' =>
      rw [hd, Option.some_or] at hx
      cases hx
      have hxd : x ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hd)
      obtain ⟨hΓ', harg⟩ := hdec x hxd
      have hxn : x ∉ names := by
        intro hm
        rw [enter_lookup] at hΓ'
        have : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hm)
        rw [or_eq_none_left hΓ'] at this; cases this
      obtain ⟨b, hRx, hbm, hbv⟩ := hRd x vt hd
      have hds : (decls ++ pdecls).lookup x = some vt := by rw [List.lookup_append, hd]; rfl
      refine ⟨s.envs.size, b, _, ⟨.here hn (by rw [hRx]; rfl), R, hn, hRx⟩, hwl,
        lookup_entryTy_mem hds, hbm, fun v hv t ht => ?_, fun hst hsh => ?_, fun hm hc => ?_⟩
      · have hnt : Ψp.types.lookup x = none := by
          apply lookup_none_of_not_mem_keys
          intro hmem
          obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
          exact hxn (htys p hp')
        simp only [Flow.typeOf, hnt, hlook, hd, Option.some_or, Option.map_some, Option.some.injEq] at ht
        subst ht
        exact hbv v hv
      · rw [hshl, entryShared_iff hdsnd hds] at hsh
        unfold Ctx.stable at hst
        rw [hlook, hd, Option.some_or, hlocals, hcw] at hst
        simp [hsh.1, hsh.2, hxd] at hst
      · rw [hshl, entryShared_iff hdsnd hds]; exact ⟨hm, hcw ▸ hc⟩
    | none =>
      rw [hd, Option.none_or] at hx
      cases hp : pdecls.lookup x with
      | some vt' =>
        rw [hp, Option.some_or] at hx
        cases hx
        have hxn : x ∈ names := hpn ▸ List.mem_map_of_mem (f := (·.1)) (lookup_mem hp)
        obtain ⟨_, harg⟩ := hpar x hxn
        obtain ⟨v₀, hv₀⟩ := paramBindings_lookup (args := args) hxn
        have hRx : R.vars.lookup x = some ⟨some v₀, true⟩ := by rw [hRp x hxn, hv₀]
        have hds : (decls ++ pdecls).lookup x = some vt := by
          rw [List.lookup_append, hd, Option.none_or, hp]
        have hmut : vt.mutable = true := by
          have := List.all_eq_true.mp hpm _ (lookup_mem hp)
          simpa using this
        have hΓ' : (Γc.enter pdecls tps recvT res₀ ia).lookup x = some vt := by
          rw [enter_lookup, hp, Option.some_or]
        refine ⟨s.envs.size, ⟨some v₀, true⟩, _, ⟨.here hn (by rw [hRx]; rfl), R, hn, hRx⟩, hwl,
          lookup_entryTy_mem hds, fun _ => rfl, fun v hv t ht => ?_, fun hst hsh => ?_, fun hm hc => ?_⟩
        · have ht' : Ψp.typeOf (Γc.enter pdecls tps recvT res₀ ia) x = some t := by
            unfold Flow.typeOf at ht ⊢
            split at ht
            · exact ht
            · rw [hlook, hd, Option.none_or] at ht; rw [enter_lookup]; exact ht
          exact ValueHasType.mono hw _ (hcur x t _ hv₀ ht' v hv)
        · rw [hshl, entryShared_iff hdsnd hds] at hsh
          unfold Ctx.stable at hst
          rw [hlook, hd, Option.none_or, hp, Option.some_or, hlocals, hcw] at hst
          have : x ∈ pdecls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hp)
          simp [hsh.1, hsh.2, this] at hst
        · rw [hshl, entryShared_iff hdsnd hds]; exact ⟨hm, hcw ▸ hc⟩
      | none =>
        rw [hp, Option.none_or] at hx
        have harg : x ≠ "arguments" := by
          rintro rfl; rw [hwf.2.2] at hx; cases hx
        have hxn := hparam_none x hp
        have hRx : R.vars.lookup x = none := hRn x hxn hd harg
        obtain ⟨l, b, bs, hb, hwlo, hm, hmut, hval, hst, hsh'⟩ := hclo.vars x vt hx
        have hty₀ : vt.ty.subst (σ ++ σc) = vt.ty.subst σc :=
          subst_call_outer hσ htps (hwf.1 x vt hx)
        obtain ⟨hwl₁, hsh₁⟩ := hw.2 l bs hwlo
        refine ⟨l, b, bs, hgrow.binding (hb.pushEnv.outer_rec hn₀ hRx hRu hRo), hwl₁, hty₀ ▸ hm, hmut,
          fun v hv t ht => ?_, fun hstab => ?_, fun hmu hc => ?_⟩
        · have hnt : Ψp.types.lookup x = none := by
            apply lookup_none_of_not_mem_keys
            intro hmem
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
            exact hxn (htys p hp')
          simp only [Flow.typeOf, hnt, hlook, hd, hp, hx, Option.none_or, Option.map_some,
            Option.some.injEq] at ht
          subst ht
          have := hval v hv vt.ty (by simp [entryFlow, Flow.typeOf, hx])
          rw [hty₀]
          exact ValueHasType.mono hw _ this
        · rw [hsh₁]
          apply hst
          unfold Ctx.stable at hstab ⊢
          rw [hlook, hd, hp, Option.none_or, Option.none_or, hx] at hstab
          rw [hx]
          have hloc : x ∉ decls.map (·.1) ++ pdecls.map (·.1) := by
            rw [List.mem_append, not_or]; exact ⟨hdecl_none x hd, hpn ▸ hxn⟩
          rw [hlocals] at hstab
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.contains_iff_mem] at hstab ⊢
          rcases hstab with h | ⟨h, _⟩
          · exact .inl h
          · exact absurd h hloc
        · rw [hsh₁]
          exact hsh x (hcw ▸ hc) l bs _ hb.1 hwlo hm
  · cases hr with
    | here he hx' =>
      cases Option.some.inj (he.symm.trans hn)
      rw [hwl] at hwl'
      cases hwl'
      obtain ⟨⟨y', vt⟩, hmem, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hlook]
      rcases List.mem_append.mp hmem with h | h
      · have := lookup_isSome_of_mem (List.mem_map_of_mem (f := (·.1)) h)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
        simp [hu]
      · have := lookup_isSome_of_mem (List.mem_map_of_mem (f := (·.1)) h)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
        cases decls.lookup y' <;> simp [hu]
    | outer he hx' hu ho hr' =>
      cases Option.some.inj (he.symm.trans hn)
      rw [hRo] at ho
      cases ho
      have := hscope y l bs' t hr' hwl' hm
      rw [hlook]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
      cases decls.lookup y <;> cases pdecls.lookup y <;> simp [hu]
  · have hxn := htys (x, t) hx
    rw [hlook]
    have := lookup_isSome_of_mem (l := pdecls) (x := x) (by rw [hpn]; exact hxn)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
    cases decls.lookup x <;> simp [hu]
  · rw [hbds] at hi; cases hi
  · exact hthis

end callflow

/-- Entering a call: new objects other than closures and a new record, typed by the record's
declared types; nothing typed changes. -/
theorem Step.call_entry {W : StoreTy} {s sa : State} {r : EnvRec} {bs : List (String × Ty)}
    {sh : List String} {env : EnvLoc} (hs : StoreOK W s) (hg : Grows s sa) (hcl : ClosuresFrom s sa)
    (hok : StoreOK (W.withEnv s.envs.size bs sh) (sa.pushEnv r)) :
    Step W s (W.withEnv s.envs.size bs sh) (sa.pushEnv r) env {} [] where
  ext := hs.withEnv_ext bs sh
  ok := hok
  preserves := by
    have hpa : Preserves W s sa := hg.preserves W
    have hpb : Preserves W sa (sa.pushEnv r) := Preserves.pushEnv
    exact hpa.trans (WorldExtends.refl W) (fun _ _ h h' => by rw [h] at h'; cases h') hpb
  assigns := by
    intro l bs' x t e e' _ _ he he'
    have hlt := Logic.lt_of_env? he
    have : (sa.pushEnv r).env? l = s.env? l := by
      rw [pushEnv_env?_old (by rw [hg.envs_size]; exact hlt), hg.envs]
    rw [this, he] at he'
    cases he'
    exact .inl rfl
  newObjs := fun _ _ h h' => by simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
  newEnvs := fun l bs' h h' => by
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl; exact Nat.le_of_eq hl.symm
    · rw [h] at h'; cases h'
  closures := fun hf => hcl.fragment hf

theorem paramBindings_valid {s : State} {names : List String} {args : List Value}
    (hav : ∀ a ∈ args, a.Valid s) :
    ∀ xb ∈ paramBindings names args, ∀ v, xb.2.value = some v → v.Valid s := by
  induction names generalizing args with
  | nil => intro xb hb; simp [paramBindings] at hb
  | cons x xs ih =>
    intro xb hb v hv
    cases args with
    | nil =>
      simp only [paramBindings, List.mem_cons] at hb
      rcases hb with rfl | hb
      · cases hv; trivial
      · exact ih hav xb hb v hv
    | cons a as =>
      simp only [paramBindings, List.mem_cons] at hb
      rcases hb with rfl | hb
      · cases hv; exact hav _ (by simp)
      · exact ih (fun a' ha' => hav a' (List.mem_cons_of_mem _ ha')) xb hb v hv

theorem Closed.append {σ σ' : List (String × Ty)} (h : Closed σ) (h' : Closed σ') : Closed (σ ++ σ') :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

/-- Calls of closures of the fragment are safe with fuel `k` where their bodies are with less. -/
theorem closure_call_safe {k : Nat} (ihe : ∀ j < k, ExprSafe FragmentExpr j)
    (ihs : ∀ j < k, StmtSafe FragmentStmt j) : ClosureCallSafe k := by
  intro W s l F tps recv ps rest res σ thisV args hs hl hfc hd hF hσ hcls ht htv ha hav
  obtain ⟨o, ho, hok⟩ := hs.objs l _ hd
  obtain ⟨-, hok⟩ := hok
  cases hk : o.kind with
  | closure c =>
    rw [hk] at hok
    obtain ⟨f, Γc, F₀, σc, hcode, hkind, hf, hwfc, hwF, hF₀, hσc, hclc, henv, hsh⟩ := hok
    obtain ⟨f', hcode', hfrag⟩ := hfc l o c ho hk
    rw [hcode] at hcode'
    cases hcode'
    rcases f with ⟨nm, params, restPat, body, fk⟩
    simp only [Function.inFragment, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at hfrag
    obtain ⟨⟨⟨hfk, hpar⟩, rfl⟩, hbody⟩ := hfrag
    obtain ⟨names, rfl⟩ := exists_idents hpar
    cases hf with
    | mk hlen hrs hk' htps hpn hpm hfp hpw hΓ' hbp hbr hsc hend hia =>
    rename_i Γ' ps₀ Φp rest₀ Φr Φend res₀ tps₀ recv₀ pdecls
    subst hΓ'
    have hr₀ : rest₀ = none := by cases rest₀ <;> simp_all
    subst hr₀
    cases hbr
    rw [Ty.subst_fn] at hF₀
    rw [← hF₀] at hF
    simp only [Ty.fn.injEq] at hF
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
    simp only [listNames_idents, Pattern.restNames, List.append_nil] at hpn
    have hpnd : names.Nodup := hpn ▸ fresh_nodup (decls := pdecls) hfp
    have ha' : ArgsHaveTypes W args (ps₀.map (·.subst (σ ++ σc))) none := by
      simp only [List.map_map, Option.map_none] at ha
      have : (ps₀.map ((fun x => x.subst σ) ∘ fun x => x.subst (Ty.under σc tps₀))) =
          ps₀.map (·.subst (σ ++ σc)) :=
        List.map_congr_left fun p _ => subst_call_inner hσ hclc p
      rw [this] at ha
      exact ha
    obtain ⟨Ψp, rfl, hoth, hcur, hdecl, htys, hbds⟩ :=
      bindsParams_idents (Γ := Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
        (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned)
        names args ps₀ _ _ (hpn ▸ hbp) hpnd ha'
    generalize hJ0 : ([] : Jumps) = J0 at hsc
    cases hsc with
    | @mk _ Φend' J' _ _ decls hd1 hd2 hfd hdw hfun hbs =>
    have hJ' : J' = [] := by
      cases J' with
      | nil => rfl
      | cons _ _ => simp [Jumps.mapFlows] at hJ0
    subst hJ'
    have hdnd : (decls.map (·.1)).Nodup := fresh_nodup hfd
    have hpairs := map_pair_eq _ _ decls _ hd1 hd2
    have hperm := scopeNames_perm hbody
    have hkeys : (scopeNames body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
    have hmem : ∀ x m, (x, m) ∈ scopeNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m := by
      intro x m h
      rw [← hpairs] at h
      obtain ⟨⟨y, vt⟩, hy, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨vt, nodup_mem_lookup hdnd hy, rfl⟩
    have hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup := by
      have h2 := (hperm.map (·.1)).nodup_iff.mp (hkeys ▸ hdnd)
      simpa [Function.comp_def] using h2
    have hlex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m :=
      fun x m h => hmem x m (hperm.mem_iff.mpr (List.mem_append_left _ h))
    have hindecl : ∀ x, x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1) →
        x ∈ decls.map (·.1) := by
      intro x hx
      rw [← hkeys]
      have : x ∈ (lexicalNames body ++ (functionDecls body).map fun p => (p.1, false)).map (·.1) := by
        simpa [Function.comp_def] using hx
      exact (hperm.map (·.1)).mem_iff.mpr this
    have hdcls : ∀ x vt, decls.lookup x = some vt →
        x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1) := by
      intro x vt hx
      have hsn : (x, vt.mutable) ∈ scopeNames body := by
        rw [← hpairs]; exact List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩
      rcases List.mem_append.mp (hperm.mem_iff.mp hsn) with h | h
      · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
      · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        exact .inr (List.mem_map.mpr ⟨p, hp, he.1⟩)
    have hnorm := fun p hp => functionDecls_fragment hbody (p := p) hp
    have hdisj : ∀ x ∈ names, x ∉ decls.map (·.1) := by
      intro x hx hxd
      have := (fresh_lookup_none hfd hxd).1
      rw [enter_lookup] at this
      have hp : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hx)
      rw [or_eq_none_left this] at hp; cases hp
    have hnodup : (names ++ (lexicalNames body).map Prod.fst ++ (functionDecls body).map Prod.fst).Nodup := by
      rw [List.append_assoc, List.nodup_append]
      exact ⟨hpnd, hnd, fun a ha b hb hab => hdisj a ha (hab ▸ hindecl b hb)⟩
    have harg : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst ++ (functionDecls body).map Prod.fst := by
      rw [List.append_assoc, List.mem_append, not_or]
      exact ⟨fun h => (fresh_lookup_none (hpn ▸ hfp) h).2 rfl,
        fun h => (fresh_lookup_none hfd (hindecl _ h)).2 rfl⟩
    have hck : c.kind = .normal ∨ c.kind = .arrow := by
      rw [hkind]; rcases hfk with rfl | rfl <;> simp [closureKindOf, Function.kind]
    rcases run_callFunction_closure (thisV := thisV) (args := args) ho hk hcode hck
      (varNames_nil hbody) hnodup harg (fun p hp => (hnorm p hp).1) k with ⟨s', hrun⟩ | ⟨j, hj, hrun⟩
    · rw [hrun]; trivial
    rw [hrun]
    have hcenv : c.env < s.envs.size := by
      have := (hs.cells.objs l o ho).kind
      rw [hk] at this
      exact this.1
    have hclo : FlowOK W s c.env Γc σc (entryFlow []) := henv
    have hpv := paramBindings_valid (names := names) hav
    obtain ⟨sa, A, tb, hstate, hg, hcl, hcells, hA, hthis, hEwf⟩ : ∃ (sa : State)
        (A : List (String × Binding)) (tb : Option ThisBinding),
        callState s c l thisV names args (lexicalNames body) (functionDecls body) =
          fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body) ∧
        Grows s sa ∧ ClosuresFrom s sa ∧ Logic.CellsWF sa ∧
        (∀ x, x ≠ "arguments" → A.lookup x = none) ∧
        (∃ v, ThisIs (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body))
          s.envs.size v ∧ ValueHasType W v ((if fk = .arrow then Γc.this else recv₀).subst (σ ++ σc))) ∧
        Logic.EnvWF sa s.envs.size (entryRec c A names args (lexicalNames body) tb) := by
      have hlv : l < s.objs.size := Logic.lt_of_obj? ho
      rcases hfk with rfl | rfl
      · have hck' : c.kind = .normal := by rw [hkind]; rfl
        let tb : ThisBinding := { value := some thisV, functionObject := some l, newTarget := .undefined }
        have hav' := hl.exist s.intrinsics.arrayValues (by simp)
        have htt := hl.exist s.intrinsics.throwTypeError (by simp)
        have hop := hl.objectPrototype_lt
        refine ⟨{ s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) },
          [("arguments", ⟨some (.object s.objs.size), false⟩)], some tb, ?_, Grows.push s _,
          ClosuresFrom.push s _ (fun _ h => by simp [Logic.argumentsObj] at h), ?_, ?_, ?_, ?_⟩
        · simp only [callState, hck', entryRec, Logic.callEnvRec, declared]
          rfl
        · refine hs.cells.pushObj ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
          · simp only [Logic.argumentsObj, Option.some.injEq] at hp; subst hp; lomega
          · simp only [Logic.argumentsObj, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hkp
            rcases hkp with (rfl | ⟨⟨v, n⟩, hvn, rfl⟩) | rfl | rfl
            · trivial
            · exact Value.Valid.mono (by simp)
                (hav v (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hvn)))
            · simp only [Property.Valid, Value.Valid, Array.size_push]; lomega
            · simp only [Property.Valid, Value.Valid, Array.size_push]; constructor <;> lomega
        · intro x hx
          have : (x == "arguments") = false := by simpa using hx
          simp [List.lookup_cons, this]
        · refine ⟨thisV, .here fnState_env?_new rfl rfl, ?_⟩
          simp only [show (FunctionKind.normal = FunctionKind.arrow) = False from by simp, ite_false]
          rw [← subst_call_inner hσ hclc recv₀]
          exact ht
        · refine ⟨fun o' ho' => ?_, fun xb hxb v hv => ?_, fun b hb => ?_⟩
          · simp only [entryRec, Option.some.injEq] at ho'; subst ho'; exact hcenv
          · simp only [entryRec, declared, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hxb
            rcases hxb with (rfl | hxb) | ⟨d, _, rfl⟩
            · cases hv; simp [Value.Valid]
            · exact Value.Valid.mono (by simp) (paramBindings_valid hav xb hxb v hv)
            · cases hv
          · simp only [entryRec, Option.some.injEq] at hb
            subst hb
            refine ⟨fun v hv => ?_, fun f hf => ?_, trivial⟩
            · cases hv; exact Value.Valid.mono (by simp) htv
            · cases hf; simp; lomega
      · have hck' : c.kind = .arrow := by rw [hkind]; rfl
        refine ⟨s, [], none, ?_, Grows.refl s, fun _ o _ h hk => ⟨o, h, hk⟩, hs.cells,
          fun _ _ => rfl, ?_, ?_⟩
        · simp only [callState, hck', entryRec, arrowCallRec, declared, List.nil_append]
          rfl
        · obtain ⟨v, hv, htv'⟩ := hclo.this
          refine ⟨v, .outer fnState_env?_new rfl rfl (fnState_grows.this ((Preserves.pushEnv (W := W)).this hv)), ?_⟩
          simp only [ite_true]
          rw [subst_call_outer hσ htps hwfc.2.1]
          exact htv'
        · refine ⟨fun o' ho' => ?_, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
          · simp only [entryRec, Option.some.injEq] at ho'; subst ho'; exact hcenv
          · simp only [entryRec, declared, List.nil_append, List.mem_append, List.mem_map] at hxb
            rcases hxb with hxb | ⟨d, _, rfl⟩
            · exact paramBindings_valid hav xb hxb v hv
            · cases hv
    have hsz : sa.envs.size = s.envs.size := hg.envs_size
    rw [hstate, ← hsz]
    rw [← hsz] at hthis hEwf
    have hsa : StoreOK W sa := hg.storeOK hs hcells
    have hpnd' : (pdecls.map (·.1)).Nodup := hpn ▸ hpnd
    have hdsnd : ((decls ++ pdecls).map (·.1)).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hdnd, hpnd', fun a ha b hb hab => hdisj b (hpn ▸ hb) (hab ▸ ha)⟩
    have hwfe : (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
        (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).WF := by
      have hsup : ∀ t, Γc.wf t = true → (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).wf t = true := by
        intro t ht
        simp only [Ctx.wf, Ctx.enter, List.all_eq_true, List.contains_iff_mem, List.mem_append] at ht ⊢
        exact fun a ha => .inr (ht a ha)
      refine ⟨fun x vt hx => ?_, ?_, ?_⟩
      · rw [enter_lookup] at hx
        cases hp : pdecls.lookup x with
        | some vt' =>
          rw [hp, Option.some_or] at hx; cases hx
          exact List.all_eq_true.mp hpw _ (lookup_mem hp)
        | none =>
          rw [hp, Option.none_or] at hx
          exact hsup _ (hwfc.1 x vt hx)
      · simp only [Ctx.enter]
        split
        · exact hsup _ hwfc.2.1
        · simp only [Ctx.wf, Ty.freeVars_fn, List.all_eq_true, List.mem_filter, List.mem_append,
            Bool.not_eq_true', List.contains_iff_mem] at hwF ⊢
          intro a ha
          by_cases hat : a ∈ tps₀
          · exact .inl hat
          · refine .inr (hwF a ⟨.inl (.inl (.inl ha)), ?_⟩)
            simpa using hat
      · rw [enter_lookup, (fresh_lookup_none_of_mem hfp)]
        exact hwfc.2.2
    have hclo' : FlowOK W sa c.env Γc σc (entryFlow []) := hg.flowOK hclo
    have hsh' : ∀ y ∈ (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned,
        ∀ l bs t, Resolves sa c.env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l := by
      intro y hy l' bs t hr hw hm
      exact hsh y (by simp only [Summary.closure, List.mem_append]; exact .inr hy) l' bs t
        (hg.resolves_back hr) hw hm
    have hcov : ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).extend decls).Covers
        (Stmt.summaries body) := by
      intro y hy
      show y ∈ (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned
      simp only [Function.summary, Summary.append_innerAssigned, List.mem_append]
      exact .inr hy
    have hlsa : LibraryOK W sa := hl.step (hg.step hs hcells hcl c.env {} [])
    have hfree := fnTy_free (bs := (entryTy (σ ++ σc) (decls ++ pdecls))) (sh := (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls))) hsa
    have hfdl : ∀ p ∈ functionDecls body, p.1 ∉ (lexicalNames body).map (·.1) := fun p hp hm =>
      (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map_of_mem hp) rfl
    -- the function declarations and their closures
    have hfd' : ∀ p ∈ functionDecls body, ∃ vt, decls.lookup p.1 = some vt ∧
        HasFunction ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).extend decls) p.2 vt.ty ∧ ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).extend decls).wf vt.ty = true ∧ ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).extend decls).Covers p.2.summary.closure := by
      intro p hp
      obtain ⟨vt, hvt, _⟩ := hmem p.1 false
        (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      refine ⟨vt, hvt, hfun p.1 p.2 vt (functionDecls_mem hp) (by rw [Ctx.extend_lookup, hvt]; rfl), ?_,
        covers_functionDecls hcov hp⟩
      have := List.all_eq_true.mp hdw _ (lookup_mem hvt)
      simpa [Ctx.wf, Ctx.extend] using this
    have hfnty : ∀ i (hi : i < (functionDecls body).length) vt,
        decls.lookup (functionDecls body)[i].1 = some vt →
        ValueHasType (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) (.object (sa.objs.size + 2 * i)) (vt.ty.subst (σ ++ σc)) := by
      intro i hi vt hvt
      obtain ⟨vt', hvt', hf, _⟩ := hfd' _ (List.getElem_mem hi)
      rw [hvt] at hvt'
      cases hvt'
      obtain ⟨a, r, ps, rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
        generalize hT : vt.ty = T at hf
        generalize hg' : (functionDecls body)[i].2 = g at hf
        cases hf; exact ⟨_, _, _, _, _, rfl⟩
      refine ValueHasType.of_fn (withFns_objs_fn _ sa.objs.size (functionDecls body) i hi) ?_
        ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
      simp only [ObjTy.view, declTy, hvt, Option.map_some, Option.getD_some]
      exact sub_refl _
    -- the bindings of the call's record
    have hRA : ∀ x, x ≠ "arguments" → ((entryRec c A names args (lexicalNames body) tb).vars ++ Logic.functionBindings sa.objs.size (functionDecls body)).lookup x =
        ((paramBindings names args).lookup x).or (((declared (lexicalNames body)).lookup x).or
          ((Logic.functionBindings sa.objs.size (functionDecls body)).lookup x)) := by
      intro x hx
      simp only [entryRec, List.lookup_append, hA x hx, Option.none_or, Option.or_assoc]
    have hRp : ∀ x ∈ names, ((entryRec c A names args (lexicalNames body) tb).vars ++ Logic.functionBindings sa.objs.size (functionDecls body)).lookup x = (paramBindings names args).lookup x := by
      intro x hx
      obtain ⟨v₀, hv₀⟩ := paramBindings_lookup (args := args) hx
      rw [hRA x (fresh_lookup_none (hpn ▸ hfp) hx).2, hv₀]; rfl
    have hRd : ∀ x vt, decls.lookup x = some vt → ∃ b, ((entryRec c A names args (lexicalNames body) tb).vars ++ Logic.functionBindings sa.objs.size (functionDecls body)).lookup x = some b ∧
        (vt.mutable = true → b.mutable = true) ∧
        ∀ v, b.value = some v → ValueHasType (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) v (vt.ty.subst (σ ++ σc)) := by
      intro x vt hx
      have hxd : x ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hx)
      have hxn : x ∉ names := fun h => hdisj x h hxd
      rw [hRA x (fresh_lookup_none hfd hxd).2, paramBindings_lookup_none hxn, Option.none_or]
      rcases hdcls x vt hx with hl' | hf'
      · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hl'
        obtain ⟨vt', hvt', hm⟩ := hlex x' m hxm
        rw [hx] at hvt'; cases hvt'
        rw [lookup_declared_mem (by simpa using (List.nodup_append.mp hnd).1) hxm, Option.some_or]
        exact ⟨_, rfl, fun h => by rw [← hm]; exact h, fun v hv => by cases hv⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        rw [lookup_declared_none (hfdl _ hp), Option.none_or,
          Logic.functionBindings_lookup _ _ (List.nodup_append.mp hnd).2.1 i hi]
        exact ⟨_, rfl, fun _ => rfl, fun v hv => by cases hv; exact hfnty i hi vt hx⟩
    have hRn : ∀ x, x ∉ names → decls.lookup x = none → x ≠ "arguments" → ((entryRec c A names args (lexicalNames body) tb).vars ++ Logic.functionBindings sa.objs.size (functionDecls body)).lookup x = none := by
      intro x hxn hxd hxa
      have hxk : x ∉ decls.map (·.1) := fun h => by
        have := lookup_isSome_of_mem h; rw [hxd] at this; cases this
      rw [hRA x hxa, paramBindings_lookup_none hxn, Option.none_or,
        lookup_declared_none (fun h => hxk (hindecl x (List.mem_append_left _ h))), Option.none_or]
      exact Logic.lookup_none_of_not_mem (by
        rw [Logic.functionBindings_keys]; exact fun h => hxk (hindecl x (List.mem_append_right _ h)))
    have hscope := (FlowOK.withFns (σ := σ ++ σc) (decls := decls) _ sa.objs.size (functionDecls body) hfree
      (fnState_grows.flowOK (FlowOK.pushEnv (r := { entryRec c A names args (lexicalNames body) tb with
        vars := ((entryRec c A names args (lexicalNames body) tb).vars ++ Logic.functionBindings sa.objs.size (functionDecls body)) }) (bs := (entryTy (σ ++ σc) (decls ++ pdecls))) (sh := (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls))) hsa hclo'))).scope
    have hflow := FlowOK.call (W' := (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body))) (s' := (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)))
      (Ψ := ((Ψp.declare ((lexicalNames body).map (·.1))).capture
        (Stmt.summaries (body.filter (· matches .funDecl ..))).inner))
      hclo' hsh' hwfc hσ htps hpn hpm (hpn ▸ hfp) hfd fnState_grows rfl rfl (fnTy_ext hsa)
      (by rw [(withFns_envs _ _ _).1]; simp [StoreTy.withEnv]) (by rw [(withFns_envs _ _ _).2]; simp [StoreTy.withEnv])
      hscope hRp hRd hRn hcur
      (fun p hp => (htys p hp).resolve_left (by simp [entryFlow]))
      (List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
        have := hbds p hp
        simp [entryFlow] at this)
      rfl rfl (hthis.elim fun v ⟨hv, ht⟩ => ⟨v, hv, ValueHasType.mono (fnTy_ext hsa) _ ht⟩)
    have hok₁ : StoreOK (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)) :=
      fnState_storeOK hsa hlsa hEwf (by simp only [entryTy, List.map_map]; exact hdsnd) (fun x t hm => ?_) hflow
        hfd' (fun p hp => (hnorm p hp).1) (hwfe.extend hdw (fresh_arguments hfd))
        (by simp [Ctx.extend, Ctx.enter, hσ, hσc]) (hcls.append hclc)
    rotate_left
    · obtain ⟨⟨y, vt⟩, hm', he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases List.mem_append.mp hm' with hd' | hp'
      · have hyd : y ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) hd'
        have hlk : decls.lookup y = some vt := by
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hyd)
          rw [hu, nodup_mem_eq_vt hdnd (lookup_mem hu) hd']
        obtain ⟨b, hb, _, hbv⟩ := hRd y vt hlk
        exact ⟨b, hb, hbv⟩
      · have hyn : y ∈ names := hpn ▸ List.mem_map_of_mem (f := (·.1)) hp'
        obtain ⟨v₀, hv₀⟩ := paramBindings_lookup (args := args) hyn
        have hlk : pdecls.lookup y = some vt := by
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem (hpn ▸ hyn : y ∈ pdecls.map (·.1)))
          rw [hu, nodup_mem_eq_vt hpnd' (lookup_mem hu) hp']
        refine ⟨⟨some v₀, true⟩, by rw [hRp y hyn, hv₀], fun v hv => ?_⟩
        exact ValueHasType.mono (fnTy_ext hsa) _
          (hdecl y vt _ (by rw [enter_lookup, hlk, Option.some_or]) hv₀ v hv)
    have hstep₀ := Step.fnState_entry (env := c.env) hsa hg hcl hok₁ (fun p hp => (hnorm p hp).2)
    have htyped : Typed (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)) sa.envs.size ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned).extend decls) (σ ++ σc)
        ((Ψp.declare ((lexicalNames body).map (·.1))).capture
          (Stmt.summaries (body.filter (· matches .funDecl ..))).inner) :=
      ⟨by simp [Ctx.extend, Ctx.enter, hσ, hσc], hok₁, hl.step hstep₀, hflow, hcls.append hclc,
        hstep₀.closures hfc, hwfe.extend hdw (fresh_arguments hfd)⟩
    have hdin : DeclaredIn (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)) sa.envs.size (lexNames body) := by
      refine ⟨_, fnState_env?_new, fun x hx => ?_⟩
      have hxd : x ∈ decls.map (·.1) := hindecl x (List.mem_append_left _ hx)
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hxd)
      obtain ⟨b, hb, _⟩ := hRd x vt hvt
      simp [hb]
    have ho := (safe_stmts (k := k - 1) (fun i _ => ihe i (by omega)) (fun i _ => ihs i (by omega))
      (n := j) (by omega) hbody hbs hcov hdin htyped).mono (fun _ h => h) (fun h => h) (fun _ h => h)
      (fun _ _ _ _ h => h.1)
    have h0 := hstep₀
    have hcex : ∃ e, sa.env? c.env = some e := hclo'.this.elim fun _ hv => hv.1.exists_env
    have mk : ∀ {W₃ s₃}, Step (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body))
        (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)) W₃ s₃ sa.envs.size (Stmt.summaries body)
        (lexNames body) → CallStep W s W₃ s₃ := by
      intro W₃ s₃ hst
      refine ⟨h0.ext.trans hst.ext, hst.ok,
        h0.preserves.trans h0.ext (fun l d h h' => (h0.newObjs l d h h').1) hst.preserves, ?_, ?_, ?_,
        fun hf => hst.closures (h0.closures hf)⟩
      · intro l bs x t e e' hwl hm hx he he'
        have hlt : l < sa.envs.size := hsz ▸ Logic.lt_of_env? he
        have he₂ : (fnState sa (entryRec c A names args (lexicalNames body) tb) (functionDecls body)).env? l = some e := by
          rw [fnState_env?_old hlt, hg.envs]; exact he
        rcases hst.assigns l bs x t e e' (by rw [(withFns_envs _ _ _).1, (withEnv_old hlt).1]; exact hwl)
          hm he₂ he' with h | ⟨hxa, hres⟩ | ⟨_, hsh₁⟩ | ⟨_, hl⟩
        · exact h
        · exfalso; apply hx
          cases hres with
          | here _ _ => exact absurd hlt (Nat.lt_irrefl _)
          | outer he₃ _ _ ho₃ hr₃ =>
            rw [fnState_env?_new] at he₃
            cases he₃
            cases ho₃
            have hr_s : Resolves s c.env x l :=
              hg.resolves_back ((Preserves.pushEnv (W := W)).resolves_back hsa
                (fnState_grows.resolves_back hr₃) hcex)
            refine hsh x ?_ l bs t hr_s hwl hm
            simp only [Summary.closure, Function.summary, Summary.append_assigned, List.mem_append]
            exact .inl (.inr hxa)
        · exact absurd (by rw [(withFns_envs _ _ _).2, (withEnv_old hlt).2] at hsh₁; exact hsh₁) hx
        · exact absurd hlt (by rw [hl]; exact Nat.lt_irrefl _)
      · intro l d h h'
        cases h₁ : (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)).objs l with
        | none =>
          obtain ⟨hge, hk⟩ := hst.newObjs l d h h₁
          refine ⟨Nat.le_trans hg.objs_size (Nat.le_trans ?_ hge), hk⟩
          rw [fnState_objs_size]; omega
        | some d₁ =>
          have := hst.ext.1 l d₁ h₁
          rw [this] at h; cases h
          exact h0.newObjs l _ h₁ h'
      · intro l bs h h'
        cases h₁ : (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared (Function.mk nm (names.map .ident) none body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)).envs l with
        | none =>
          refine Nat.le_trans ?_ (hst.newEnvs l bs h h₁)
          simp only [fnState, Array.size_push]; omega
        | some bs₁ =>
          have := (hst.ext.2 l bs₁ h₁).1
          rw [this] at h; cases h
          exact h0.newEnvs l _ h₁ h'
    rw [subst_call_inner hσ hclc res₀, run_bind]
    generalize run (evalStmts j sa.envs.size body) _ = r at ho ⊢
    rcases r with ⟨r, s₃⟩
    rcases r with e | cmp
    · cases e with
      | throw v => obtain ⟨W₃, hst, hthv⟩ := ho; exact ⟨W₃, mk hst, hthv⟩
      | outOfFuel => trivial
      | limit _ => trivial
      | unsupported => exact ho
    · obtain ⟨W₃, hst, hR⟩ := ho
      cases cmp with
      | ret v =>
        simp only [bodyResult, run_pure]
        exact ⟨W₃, mk hst, hR.2, hR.1⟩
      | normal =>
        simp only [bodyResult, run_pure]
        obtain ⟨Φ', hΦ', _⟩ := hR.some_of
        have hu := hend (by rw [hΦ']; rfl)
        refine ⟨W₃, mk hst, ?_, trivial⟩
        exact ValueHasType.of_subtype (s := .undefined) (by simp [ValueHasType])
          (by have := sub_subst (σ ++ σc) _ _ hu; simpa using this)
      | brk l => obtain ⟨Ψ, hm, _⟩ := hR; cases hm
      | cont l => obtain ⟨Ψ, hm, _⟩ := hR; cases hm
  | _ => rw [hk] at hok; exact hok.elim

end JS.Types
