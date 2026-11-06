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

end JS.Logic
