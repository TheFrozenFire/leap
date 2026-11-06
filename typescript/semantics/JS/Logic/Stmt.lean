import JS.Logic.Expr

/-!
# Statements and calls

Total-correctness rules for statements, with a postcondition for each kind of completion
(`StmtPost`), and for calls: a closure of a simple function (identifier parameters, no `var`
or function declarations in its body) runs its body in a new function environment record whose
contents `callEnvRec` gives; a built-in runs its implementation.
-/

namespace JS.Logic

open JSString (ofString)

/-- A postcondition of a statement: one for each kind of completion and one for exceptions. -/
structure StmtPost where
  normal : State → Prop
  ret : Value → State → Prop
  brk : Option String → State → Prop
  cont : Option String → State → Prop
  throw : Value → State → Prop

/-- A statement postcondition as a postcondition of completions. -/
def StmtPost.post (Q : StmtPost) : Post Completion :=
  ⟨fun c s => match c with
    | .normal => Q.normal s
    | .ret v => Q.ret v s
    | .brk l => Q.brk l s
    | .cont l => Q.cont l s, Q.throw⟩

/-- The postcondition of a function body for a call with postcondition `Q`: a `return` gives its
value, any other completion `undefined`. -/
def StmtPost.ofCall (Q : Post Value) : StmtPost :=
  ⟨Q.ok .undefined, Q.ok, fun _ => Q.ok .undefined, fun _ => Q.ok .undefined, Q.throw⟩

/-- The postcondition of a loop body: completions that continue the loop go to `next`, the
others end the loop as `exitBreakable` says. -/
def StmtPost.loopBody (labels : List String) (Q : StmtPost) (next : State → Prop) : StmtPost :=
  ⟨next, Q.ret,
   fun l => match l with | none => Q.normal | some l => Q.brk (some l),
   fun l => if loopContinues (.cont l) labels then next else Q.cont l, Q.throw⟩

section stmts

variable {s : State} {env : EnvLoc} {Q : StmtPost}

theorem evalStmts_nil (h : Q.normal s) : Total (evalStmts · env []) Q.post s :=
  Total.of_succ (Total.of_forall (c := fun k => evalStmts (k + 1) env []) (fun _ => rfl) h)

theorem evalStmts_cons {st : Stmt} {rest : List Stmt}
    (h : Total (evalStmt · env st)
      { Q with normal := fun s' => Total (evalStmts · env rest) Q.post s' }.post s) :
    Total (evalStmts · env (st :: rest)) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  refine Total.mono h (fun c s1 hc => ?_) (fun _ _ h => h)
  cases c <;> first | exact hc | exact Total.pure hc

theorem evalStmt_labeled {st : Stmt} (h : Total (evalLabeled · env [] st) Q.post s) :
    Total (evalStmt · env st) Q.post s :=
  Total.of_succ (h.congr fun _ => rfl)

theorem evalLabeled_expr {labels : List String} {e : Expr}
    (h : Total (evalExpr · env e) ⟨fun _ => Q.normal, Q.throw⟩ s) :
    Total (evalLabeled · env labels (.expr e)) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  exact Total.mono h (fun _ _ hn => Total.pure hn) (fun _ _ h => h)

theorem evalLabeled_decl {labels : List String} {kind : DeclKind}
    {decls : List (Pattern × Option Expr)}
    (h : Total (evalDecls · env kind decls) ⟨fun _ => Q.normal, Q.throw⟩ s) :
    Total (evalLabeled · env labels (.decl kind decls)) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  exact Total.mono h (fun _ _ hn => Total.pure hn) (fun _ _ h => h)

theorem evalLabeled_return {labels : List String} {e : Expr}
    (h : Total (evalExpr · env e) ⟨Q.ret, Q.throw⟩ s) :
    Total (evalLabeled · env labels (.return (some e))) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  exact Total.mono h (fun _ _ hn => Total.pure hn) (fun _ _ h => h)

theorem evalLabeled_if {labels : List String} {test : Expr} {cons : Stmt} {alt : Option Stmt}
    (h : Total (evalExpr · env test) ⟨fun v s1 => if toBoolean v
        then Total (evalStmt · env cons) Q.post s1
        else match alt with
          | some a => Total (evalStmt · env a) Q.post s1
          | none => Q.normal s1, Q.throw⟩ s) :
    Total (evalLabeled · env labels (.if test cons alt)) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  refine Total.mono h (fun v s1 hv => ?_) (fun _ _ h => h)
  show Total (fun k => if toBoolean v then evalStmt k env cons else _) Q.post s1
  by_cases hb : toBoolean v
  · simp only [hb, ↓reduceIte] at hv ⊢; exact hv
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    cases alt with
    | some a => exact hv
    | none => exact Total.pure hv

/-- A block without declarations runs its statements in a new, empty environment record. -/
theorem evalLabeled_block {labels : List String} {body : List Stmt}
    (hl : lexicalNames body = []) (hf : functionDecls body = [])
    (h : Total (evalStmts · s.envs.size body) Q.post
      { s with envs := s.envs.push { outer := some env } }) :
    Total (evalLabeled · env labels (.block body)) Q.post s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalLabeled, instantiateLexical, hl, hf, List.forIn_nil, pure_bind]
  refine Total.bind ⟨_, Converges.of_forall fun _ => run_allocEnv _, ?_⟩
  exact h

/-- `while`, by an invariant indexed by a measure that each iteration decreases. -/
theorem evalWhile_rule {labels : List String} {test : Expr} {body : Stmt} (I : Nat → State → Prop)
    (hstep : ∀ n s, I n s → Total (evalExpr · env test) ⟨fun v s1 => if toBoolean v
        then Total (evalStmt · env body) (Q.loopBody labels (fun s2 => ∃ m < n, I m s2)).post s1
        else Q.normal s1, Q.throw⟩ s) :
    ∀ n s, I n s → Total (evalWhile · env labels test body) Q.post s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hI
    apply Total.of_succ
    apply Total.bind
    refine Total.mono (hstep n s hI) (fun v s1 hv => ?_) (fun _ _ h => h)
    show Total (fun k => if (!toBoolean v) = true then pure Completion.normal else _) Q.post s1
    by_cases hb : toBoolean v
    · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hv ⊢
      apply Total.bind
      refine Total.mono hv (fun c s2 hc => ?_) (fun _ _ h => h)
      show Total (fun k => if (!loopContinues c labels) = true then pure (exitBreakable c) else _)
        Q.post s2
      cases c with
      | normal =>
        obtain ⟨m, hm, hI'⟩ := hc
        simpa [loopContinues] using ih m hm s2 hI'
      | ret v => exact Total.pure hc
      | brk l => cases l <;> exact Total.pure hc
      | cont l =>
        simp only [StmtPost.loopBody, StmtPost.post] at hc
        split at hc
        · rename_i hcont
          obtain ⟨m, hm, hI'⟩ := hc
          simpa [hcont] using ih m hm s2 hI'
        · rename_i hcont
          simp only [hcont, Bool.not_false, ↓reduceIte]
          exact Total.pure (by cases l <;> exact hc)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hv ⊢
      exact Total.pure hv

theorem evalLabeled_while {labels : List String} {test : Expr} {body : Stmt}
    (h : Total (evalWhile · env labels test body) Q.post s) :
    Total (evalLabeled · env labels (.while test body)) Q.post s :=
  Total.of_succ (h.congr fun _ => rfl)

end stmts

/-! ## Declarations -/

section decls

variable {s : State} {env : EnvLoc}

/-- NamedEvaluation of an expression other than an anonymous function or class definition. -/
theorem evalNamed_expr {e : Expr} {name : JSString} {Q : Post Value}
    (hf : ∀ f, e ≠ .function f) (hc : ∀ n c, e ≠ .class n c)
    (h : Total (evalExpr · env e) Q s) : Total (evalNamed · env e name) Q s := by
  apply Total.of_succ
  refine h.congr fun k => ?_
  cases e <;> first | rfl | (exfalso; exact hf _ rfl) | (exfalso; exact hc _ _ rfl)

theorem evalDecls_nil {kind : DeclKind} {Q : Post Unit} (h : Q.ok ⟨⟩ s) :
    Total (evalDecls · env kind []) Q s :=
  Total.of_succ (Total.of_forall (c := fun k => evalDecls (k + 1) env kind []) (fun _ => rfl) h)

/-- A `let` or `const` declaration with an initializer. -/
theorem evalDecls_cons {kind : DeclKind} {p : Pattern} {e : Expr}
    {rest : List (Pattern × Option Expr)} {Q : Post Unit} (hk : kind ≠ .var)
    (h : Total (evalNamed · env e p.name) ⟨fun v s1 =>
      Total (bindPattern · env .init p v)
        ⟨fun _ s2 => Total (evalDecls · env kind rest) Q s2, Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalDecls · env kind ((p, some e) :: rest)) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalDecls, hk, ↓reduceIte, bind_assoc]
  apply Total.bind
  refine Total.mono h (fun v s1 hv => ?_) (fun _ _ h => h)
  apply Total.bind
  exact Total.mono hv (fun _ _ h => h) (fun _ _ h => h)

/-- Binding initialization of a name declared in the environment record itself. -/
theorem bindPattern_ident {x : String} {v : Value} {r : EnvRec} {b : Binding} {Q : Post Unit}
    (he : s.env? env = some r) (hb : r.vars.lookup x = some b)
    (h : Q.ok ⟨⟩ (writeBinding s env r x { b with value := some v })) :
    Total (bindPattern · env .init (.ident x) v) Q s :=
  Total.of_succ (Total.of_forall (c := fun k => bindPattern (k + 1) env .init (.ident x) v)
    (fun _ => run_initializeBinding he hb) h)

/-- The array `[...vals.slice(1)]` allocated in `s`. -/
def restArray (s : State) (vals : Array Value) : Obj :=
  { kind := .array (((vals.extract 1 vals.size).toList.map some).toArray),
    proto := some s.intrinsics.arrayPrototype }

/-- `const [h, ...t] = v` on an array with at least one element: `h` gets the first element and
`t` a new array with the others. -/
theorem bindPattern_head_rest {h t : String} {l : Loc} {vals : Array Value} {r : EnvRec}
    {bh bt : Binding} {Q : Post Unit}
    (hav : ArrayVals s l vals) (hne : 0 < vals.size) (he : s.env? env = some r)
    (hbh : r.vars.lookup h = some bh)
    (hbt : (updateVars r.vars h { bh with value := some vals[0] }).lookup t = some bt)
    (hq : Q.ok ⟨⟩ (writeBinding
      { (writeBinding s env r h { bh with value := some vals[0] }) with
        objs := s.objs.push (restArray s vals) }
      env { r with vars := updateVars r.vars h { bh with value := some vals[0] } }
      t { bt with value := some (.object s.objs.size) })) :
    Total (bindPattern · env .init (.array [some (.ident h)] (some (.ident t))) (.object l)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  refine Total.of_forall (o := (.ok ⟨⟩, _)) (fun k => ?_) hq
  have hl := lt_of_env? he
  have hav1 : ArrayVals (writeBinding s env r h { bh with value := some vals[0] }) l vals := by
    obtain ⟨o, ho, hk, hs⟩ := hav; exact ⟨o, by simpa using ho, hk, hs⟩
  simp only [bindPattern, List.forIn_cons, List.forIn_nil, run_bind, run_getIterator hav,
    Bool.false_eq_true, ↓reduceIte, run_iterNext_lt hav hne, run_pure, run_initializeBinding he hbh,
    run_iterRest_from hav1 hne, run_allocArray]
  rw [run_initializeBinding (r := { r with vars := updateVars r.vars h { bh with value := some vals[0] } })
    (by change (writeBinding s env r h _).env? env = _; simp [writeBinding_env?, hl]) hbt]
  rfl

end decls

/-! ## Calls of closures -/

/-- The bindings of the parameters `names` to the arguments, `undefined` for missing ones. -/
def paramBindings : List String → List Value → List (String × Binding)
  | [], _ => []
  | x :: xs, a :: as => (x, ⟨some a, true⟩) :: paramBindings xs as
  | x :: xs, [] => (x, ⟨some .undefined, true⟩) :: paramBindings xs []

/-- The function environment record of a call of the closure `c` at `l` with parameters `names`
and lexical declarations `lex` in its body, once FunctionDeclarationInstantiation is done. -/
def callEnvRec (c : Closure) (l : Loc) (thisV : Value) (names : List String) (args : List Value)
    (lex : List (String × Bool)) : EnvRec :=
  { vars := paramBindings names args ++ lex.map fun p => (p.1, ⟨none, p.2⟩),
    outer := some c.env,
    thisBinding := some { value := some thisV, functionObject := some l, newTarget := .undefined },
    unmodelled := ["arguments"] }

section calls

variable {s : State}

theorem push_setIfInBounds {α : Type} (a : Array α) (r r' : α) :
    (a.push r).setIfInBounds a.size r' = a.push r' := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  by_cases hj : a.size = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

theorem push_set {α : Type} (a : Array α) (r r' : α) : (a.push r).set! a.size r' = a.push r' := by
  rw [Array.set!_eq_setIfInBounds, push_setIfInBounds]

theorem env?_top {R : EnvRec} : ({ s with envs := s.envs.push R } : State).env? s.envs.size = some R := by
  simp

theorem lookup_append_none {xs ys : List (String × Binding)} {x : String} (h : xs.lookup x = none) :
    (xs ++ ys).lookup x = ys.lookup x := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, b⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup_cons] at h
    · have hne : (x == y) = false := by simpa using hxy
      simp only [List.lookup_cons, hne, List.cons_append] at h ⊢
      exact ih h

theorem lookup_none_of_not_mem {xs : List (String × Binding)} {x : String}
    (h : x ∉ xs.map Prod.fst) : xs.lookup x = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons]
    have : (x == y) = false := by simpa using h.1
    simp [this, ih h.2]

theorem updateVars_mid {pre post : List (String × Binding)} {x : String} {b b' : Binding}
    (hpre : x ∉ pre.map Prod.fst) (hpost : x ∉ post.map Prod.fst) :
    updateVars (pre ++ (x, b) :: post) x b' = pre ++ (x, b') :: post := by
  have hp : ∀ (l : List (String × Binding)), x ∉ l.map Prod.fst → updateVars l x b' = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨y, c⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at hl
      simp only [updateVars, List.map_cons] at ih ⊢
      rw [ih hl.2]
      simp [Ne.symm hl.1]
  simp only [updateVars, List.map_append, List.map_cons, ↓reduceIte]
  simp only [updateVars] at hp
  rw [hp pre hpre, hp post hpost]

/-- Declaring names that are not yet bound in the newest environment record appends them. -/
theorem run_forIn_declare (s0 : State) (m : Bool) :
    ∀ (xs : List String) (R : EnvRec), xs.Nodup → (∀ x ∈ xs, R.vars.lookup x = none) →
      run (forIn xs PUnit.unit fun x _ => do
          declare s0.envs.size x m none
          pure (ForInStep.yield PUnit.unit)) { s0 with envs := s0.envs.push R } =
        (.ok ⟨⟩, { s0 with envs := s0.envs.push { R with vars := R.vars ++ xs.map fun x => (x, ⟨none, m⟩) } }) := by
  intro xs
  induction xs with
  | nil => intro R _ _; simp
  | cons x xs ih =>
    intro R hnd hfresh
    rw [List.forIn_cons, run_bind, run_bind, run_declare env?_top (hfresh x (by simp))]
    simp only [run_pure, push_set]
    have := ih { R with vars := R.vars ++ [(x, { value := none, mutable := m })] } (List.nodup_cons.1 hnd).2
      (fun y hy => by
        rw [lookup_append_none (hfresh y (by simp [hy]))]
        have : (y == x) = false := by
          simpa using (fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy) : y ≠ x)
        simp [List.lookup_cons, this])
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

/-- Declaring the lexical names of a body that are not yet bound appends them. -/
theorem run_forIn_declare_lexical (s0 : State) :
    ∀ (xs : List (String × Bool)) (R : EnvRec), (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, R.vars.lookup p.1 = none) →
      run (forIn xs PUnit.unit fun p _ => do
          declare s0.envs.size p.1 p.2 none
          pure (ForInStep.yield PUnit.unit)) { s0 with envs := s0.envs.push R } =
        (.ok ⟨⟩, { s0 with envs := s0.envs.push { R with vars := R.vars ++ xs.map fun p => (p.1, ⟨none, p.2⟩) } }) := by
  intro xs
  induction xs with
  | nil => intro R _ _; simp
  | cons p xs ih =>
    obtain ⟨x, m⟩ := p
    intro R hnd hfresh
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.forIn_cons, run_bind, run_bind, run_declare env?_top (hfresh (x, m) (by simp))]
    simp only [run_pure, push_set]
    have := ih { R with vars := R.vars ++ [(x, { value := none, mutable := m })] } hnd.2
      (fun q hq => by
        rw [lookup_append_none (hfresh q (by simp [hq]))]
        have : (q.1 == x) = false := by
          simpa using (fun h => hnd.1 (h ▸ List.mem_map_of_mem hq) : q.1 ≠ x)
        simp [List.lookup_cons, this])
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

/-- Binding identifier parameters in the newest environment record, where they are declared and
uninitialized. -/
theorem converges_bindParams (s0 : State) :
    ∀ (names : List String) (args : List Value) (pre post : List (String × Binding)) (R : EnvRec),
      R.vars = pre ++ names.map (fun x => (x, ⟨none, true⟩)) ++ post → names.Nodup →
      (∀ x ∈ names, x ∉ pre.map Prod.fst ∧ x ∉ post.map Prod.fst) →
      Converges (bindParams · s0.envs.size (names.map .ident) none args)
        { s0 with envs := s0.envs.push R }
        (.ok ⟨⟩, { s0 with envs := s0.envs.push { R with vars := pre ++ paramBindings names args ++ post } }) := by
  intro names
  induction names with
  | nil =>
    intro args pre post R hv _ _
    refine Converges.of_succ (Converges.of_forall fun k => ?_)
    have : ({ R with vars := pre ++ paramBindings [] args ++ post } : EnvRec) = R := by
      cases R; simp_all [paramBindings]
    rw [this]; rfl
  | cons x xs ih =>
    intro args pre post R hv hnd hfresh
    have hx := hfresh x (by simp)
    have hxs : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hrest : x ∉ (xs.map (fun x => (x, ({ value := none, mutable := true } : Binding))) ++ post).map Prod.fst := by
      simp only [List.map_append, List.map_map, List.mem_append, not_or]
      exact ⟨by simpa [Function.comp_def] using hxs, hx.2⟩
    have hlook : R.vars.lookup x = some ⟨none, true⟩ := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append, lookup_append_none (lookup_none_of_not_mem hx.1)]
      simp [List.lookup_cons]
    let a := args.headD .undefined
    let R' : EnvRec :=
      { R with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ xs.map (fun x => (x, ⟨none, true⟩)) ++ post }
    have hR' : updateVars R.vars x { (⟨none, true⟩ : Binding) with value := some a } = R'.vars := by
      rw [hv, List.map_cons, List.append_assoc, List.cons_append, updateVars_mid hx.1 hrest]
      simp [R']
    have hstep : Converges (bindPattern · s0.envs.size .init (.ident x) a)
        { s0 with envs := s0.envs.push R } (.ok ⟨⟩, { s0 with envs := s0.envs.push R' }) := by
      refine Converges.of_succ (Converges.of_forall fun k => ?_)
      show run (initializeBinding _ x a) _ = _
      rw [run_initializeBinding env?_top hlook]
      simp only [writeBinding, push_set, hR']
      rfl
    have hih := ih args.tail (pre ++ [(x, ⟨some a, true⟩)]) post R' rfl (List.nodup_cons.1 hnd).2
      (fun y hy => by
        have := hfresh y (by simp [hy])
        refine ⟨?_, this.2⟩
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
          not_or]
        exact ⟨this.1, fun h => hxs (h ▸ hy)⟩)
    have heq : ({ R' with vars := (pre ++ [(x, ⟨some a, true⟩)]) ++ paramBindings xs args.tail ++ post } : EnvRec) =
        { R with vars := pre ++ paramBindings (x :: xs) args ++ post } := by
      cases args <;> simp [R', paramBindings, a]
    rw [heq] at hih
    refine Converges.of_succ (Converges.of_eq (hstep.bind_ok
      (d := fun k _ => bindParams k s0.envs.size (xs.map .ident) none args.tail) hih) fun k => ?_)
    cases args <;> rfl

theorem paramBindings_keys (names : List String) (args : List Value) :
    (paramBindings names args).map Prod.fst = names := by
  induction names generalizing args with
  | nil => rfl
  | cons x xs ih => cases args <;> simp [paramBindings, ih]

theorem flatMap_boundNames_idents (names : List String) :
    (names.map Pattern.ident ++ (none : Option Pattern).toList).flatMap (·.boundNames) = names := by
  induction names with
  | nil => rfl
  | cons x xs ih => simp_all [Pattern.boundNames]

theorem any_containsExpression_idents (names : List String) :
    (names.map Pattern.ident ++ (none : Option Pattern).toList).any (·.containsExpression) = false := by
  induction names with
  | nil => rfl
  | cons x xs ih => simp_all [Pattern.containsExpression]

/-- The function environment record of a call of a closure that is not an arrow function, before
FunctionDeclarationInstantiation. -/
def callEnv (c : Closure) (l : Loc) (thisV : Value) : EnvRec :=
  { outer := some c.env,
    thisBinding := some { value := some thisV, functionObject := some l, newTarget := .undefined } }

/-- The body of a simple function: identifier parameters, no `var` or function declarations, no
name `arguments`. -/
structure SimpleFunction (c : Closure) (names : List String) (body : List Stmt) : Prop where
  kind : c.kind = .normal
  code : ∃ name fk, c.code = .function (.mk name (names.map .ident) none body fk)
  vars : varNames body = []
  funs : functionDecls body = []
  nodup : (names ++ (lexicalNames body).map Prod.fst).Nodup
  arguments : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst

theorem evalBody_simple {c : Closure} {names : List String} {body : List Stmt} {l : Loc}
    {thisV : Value} {args : List Value} {Q : Post Value} (hc : SimpleFunction c names body)
    (h : Total (evalStmts · s.envs.size body) (StmtPost.ofCall Q).post
      { s with envs := s.envs.push (callEnvRec c l thisV names args (lexicalNames body)) }) :
    Total (evalBody · c s.envs.size args) Q { s with envs := s.envs.push (callEnv c l thisV) } := by
  obtain ⟨hkind, ⟨name, fk, hcode⟩, hvar, hfun, hnodup, harg⟩ := hc
  have hargs : ((names ++ ((lexicalNames body).map Prod.fst)).contains "arguments") = false := by
    simpa using harg
  have hnd := List.nodup_append.1 hnodup
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalBody, hcode, hkind, flatMap_boundNames_idents,
    any_containsExpression_idents, hvar, hfun, List.map_nil, List.append_nil, List.nil_append,
    hargs, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.forIn_nil, pure_bind, bind_assoc,
    instantiateLexical]
  have hR0 : ({ s with envs := s.envs.push (callEnv c l thisV) } : State).env? s.envs.size =
      some (callEnv c l thisV) := env?_top
  refine Total.bind_step (fun _ => run_getEnv hR0) ?_
  refine Total.bind_step (b := ⟨⟩)
    (s' := { s with envs := s.envs.push { callEnv c l thisV with unmodelled := ["arguments"] } })
    (fun _ => ?_) ?_
  · simp [setEnv, push_setIfInBounds]
  refine Total.bind_step (fun _ => run_forIn_declare s true names _ hnd.1 (fun _ _ => rfl)) ?_
  refine Total.bind_converges (converges_bindParams s names args [] []
    _ (by simp [callEnv]) hnd.1 (fun _ _ => by simp)) ?_
  refine Total.bind_step (fun _ => run_forIn_declare_lexical s (lexicalNames body) _ hnd.2.1
    (fun p hp => ?_)) ?_
  · apply lookup_none_of_not_mem
    simp only [List.append_nil, List.nil_append, paramBindings_keys]
    exact fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hp) rfl
  · refine Total.state_eq (s := { s with envs := s.envs.push (callEnvRec c l thisV names args
      (lexicalNames body)) }) ?_ (by simp [callEnvRec, callEnv])
    apply Total.bind
    refine Total.mono h (fun cpl s1 hc => ?_) (fun _ _ h => h)
    cases cpl <;> exact Total.pure hc

/-- A call of a simple function: its body runs in a new function environment record with the
parameters bound to the arguments; a `return` gives the call's value. -/
theorem callFunction_closure {l : Loc} {thisV : Value} {args : List Value} {Q : Post Value}
    {o : Obj} {c : Closure} {names : List String} {body : List Stmt}
    (ho : s.obj? l = some o) (hk : o.kind = .closure c) (hc : SimpleFunction c names body)
    (h : Total (evalStmts · s.envs.size body) (StmtPost.ofCall Q).post
      { s with envs := s.envs.push (callEnvRec c l thisV names args (lexicalNames body)) }) :
    Total (callFunction · (.object l) thisV args) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [callFunction, newFunctionEnv, hc.kind]
  refine Total.bind_run (fun _ => run_getObj ho) ?_
  simp only [hk, hc.kind, Bool.false_eq_true, ↓reduceIte]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  exact evalBody_simple (l := l) hc h

/-- A call of a built-in runs its implementation with the call operation. -/
theorem callFunction_builtin {l : Loc} {thisV : Value} {args : List Value} {Q : Post Value}
    {o : Obj} {name : String} {b : Builtin} (ho : s.obj? l = some o) (hk : o.kind = .builtin name)
    (hb : findBuiltin name = some b) (h : Total (fun k => b.call (callFunction k) thisV args) Q s) :
    Total (callFunction · (.object l) thisV args) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [callFunction]
  refine Total.bind_run (fun _ => run_getObj ho) ?_
  simpa [hk, hb] using h

end calls



end JS.Logic
