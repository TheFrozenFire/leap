import JS.Shallow.Ctor
import JS.Shallow.Construct
import JS.Shallow.PairField

/-!
# Constructor links

`new C(args)` for a base class `C` whose fields have no initializers and whose constructor, with
scalar parameters, assigns each field once, in the order of the fields, the value of an
expression that reads only the parameters (`construct_assigns`). The construction allocates the
instance with its fields `undefined` (`construct_frame`), binds the parameters in the
constructor's function environment record, a frame like a call's (`ctorCtx`), and runs the
assignments: each right-hand side evaluates as its judgment says (`FieldInit`, from `SimPure` for
a primitive and `SimObj` for a new object), from a state the parameters represent, which the
writes of the instance's fields keep (`RepL.scalars`). The instance is then an instance of `C`
with the assigned values (`InstAt`), and the model of the body, a sequence of steps that each
set one field of the receiver's state (`ctorModel`), gives the same values.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section scalars

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

theorem Chain.envs_eq {L : ν → Loc} {s s' : σ} {st st' : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st Es scs) (he : ∀ e, st'.env? e = st.env? e)
    (hb : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl) : Chain Δ L s' st' Es scs := by
  induction h with
  | fn hr =>
    refine .fn ?_
    rw [he, hr]
    congr 2
    exact List.map_congr_left fun sl hsl => (hb sl (by simpa using hsl)).symm
  | blk hr hlt _ ih =>
    refine .blk ?_ hlt (ih fun sl hsl => hb sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))
    rw [he, hr]
    congr 2
    exact List.map_congr_left fun sl hsl => (hb sl (by simp only [List.flatten_cons, List.mem_append]; exact .inl hsl)).symm

/-- The representation of scopes of scalar variables without a receiver or temporaries holds in
every later world that keeps the environment records and the cells of the caller, for a shallow
state with the same variables. -/
theorem RepL.scalars {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (hsc : ∀ x, Live scs x → (Vars.val s x).isObj = false) (hrecv : Δ.recv = none)
    (htemps : Δ.temps = []) {s' : σ} (hval : ∀ x, Live scs x → Vars.val s' x = Vars.val s x)
    (hrand : Vars.rand s' = Vars.rand s) {st' : State} (hw : World st') (hrx : Extends Δ.realm st')
    (hk : KeepsBut Δ.s₀ st' Δ.owned) (he : ∀ e, st'.env? e = st.env? e) (hhost : st'.host = st.host) :
    RepL Δ L Es scs s' st' := by
  have hsc' : ∀ x, Live scs x → (Vars.val s' x).isObj = false := fun x hx => by rw [hval x hx]; exact hsc x hx
  have hlr : ∀ x, LiveR Δ scs x → Live scs x := by
    rintro x (hx | hx)
    · exact hx
    · rw [hrecv] at hx; cases hx
  have hb : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    simp only [bindingOf]
    by_cases hi : sl.init = true
    · rw [hval sl.var ⟨sl, hsl, rfl, hi⟩]
    · simp [hi]
  refine ⟨h.realmWorld, hw, hrx, hk, h.realm_s₀, h.fresh, h.menv, h.chain.envs_eq he hb, h.nodup,
    fun x hx => (hval x hx).symm ▸ h.oks x hx, ?_, ?_, h.pins, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx ho; rw [hsc' x hx] at ho; cases ho
  · intro x y hx _ ho; rw [hsc' x hx] at ho; cases ho
  · rw [htemps]; intro p hp; cases hp
  · intro x hx
    rw [SVal.inner_scalar (hsc' x hx)]
    exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩
  · intro r hr; rw [hrecv] at hr; cases hr
  · intro x hx m hm; rw [SVal.fieldLocs_nil (hsc' x (hlr x hx))] at hm; cases hm
  · intro p _ hp fs hfs; have := hsc' p.1 (hlr p.1 hp); rw [hfs] at this; cases this
  · intro x hx m hm
    rcases hm with ⟨-, ho, -⟩ | hm
    · rw [hsc' x (hlr x hx)] at ho; cases ho
    · rw [SVal.frozen_of_not_obj (hsc' x (hlr x hx))] at hm; cases hm
  · unfold HostRep; rw [hrand, hhost]; exact h.host

end scalars

/-- `obj.key = e` for an ordinary object with a writable own field `key`, with `obj` without
effects and `e` evaluated after it. -/
theorem total_assign_memberE {st : State} {E : EnvLoc} {obj rhs : Expr} {key : String} {l : Loc}
    {Q : Post Value} (hobj : evalP st E obj = some (.object l))
    (h : Total (evalExpr · E rhs) ⟨fun v st1 => ∃ o old, st1.obj? l = some o ∧ o.kind = .ordinary ∧
      o.extensible = true ∧ o.unmodelled = [] ∧ o.props.lookup (.string (ofString key)) = some (.data old) ∧
      Q.ok v { st1 with objs := st1.objs.set! l { o with props := replaceData o.props (.string (ofString key)) v } },
      Q.throw⟩ st) :
    Total (evalExpr · E (.assign none (.member obj key) rhs)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [bind_assoc, pure_bind]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  apply Total.bind
  refine Total.mono h.succ (fun v st1 ⟨o, old, ho, hk, he, hu, hp, hq⟩ => ?_) (fun _ _ h => h)
  refine Total.of_forall (o := (.ok _, _)) (fun _ => ?_) hq
  simp [putRef, putV, run_bind, run_toPropertyKey (v := .string (ofString key)) rfl,
    run_objSet_ordinary ho hk he hu hp]


/-- The instance `new` creates for a class with the fields `ks`, without initializers, and the
prototype `P`, before the constructor's body runs. -/
def newInst (P : Loc) (ks : List PropertyKey) : Obj :=
  { kind := .ordinary, proto := some P, props := ks.map fun k => (k, .data .undefined) }

/-- The `this` binding of the constructor `F` run by `new` from `s`: the instance at
`s.objs.size`. -/
def ctorThis (s : State) (F : Loc) : ThisBinding :=
  { value := some (.object s.objs.size), functionObject := some F, newTarget := .object F }

/-- What `new` makes of the completion of a constructor's body: a returned object, or else the
instance at `O`. -/
def ctorPost (Q : Post Value) (O : Loc) : Post Value :=
  Post.bind Q fun _ result => pure (if (match result with | .object _ => true | _ => false) = true then result else .object O)

/-- `new C(args)` for a base class `C` whose fields `ks` have no initializers: the construction
allocates the instance at `s.objs.size` with its fields `undefined` and runs the constructor's
body in a frame whose function environment record binds `this` to it and the parameters to
`args`. -/
theorem construct_frame {s realm : State} {F P : Loc} {cenv : EnvLoc} {ks : List PropertyKey} {fn : Function}
    {names : List String} {body : List Stmt} {args : List Value} {Q : Post Value}
    (hw : World s) (hx : Extends realm s)
    (hctor : CtorAt realm F P (plainFields ks) (.function fn) cenv)
    (hfn : fn = .mk none (names.map .ident) none body .classConstructor)
    (hvar : varNames body = []) (hfun : functionDecls body = [])
    (hnodup : (names ++ (lexicalNames body).map Prod.fst).Nodup)
    (harg : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst)
    (hks : ks.Nodup) (hargs : ∀ a ∈ args, a.Valid s)
    (h : ∀ σ', JS.Logic.Frame ⟨s, s.envs.size, cenv, ctorThis s F⟩ (bodyVars (s.objs.size + 1) names args (lexicalNames body))
      s.envs.size σ' → σ'.host = s.host → σ'.obj? s.objs.size = some (newInst P ks) →
      Total (evalStmts · s.envs.size body) (StmtPost.ofCall (ctorPost Q s.objs.size)).post σ') :
    Total (construct · (.object F) args (.object F)) Q s := by
  obtain ⟨fo, c, hfo, hk, hck, hcode, hcenv, -, hprot, po, hpo, hpk⟩ := hctor
  subst hcenv
  have hF : s.obj? F = some fo := (hx.obj F (lt_of_obj? hfo)).trans hfo
  have hP : s.obj? P = some po := (hx.obj P (lt_of_obj? hpo)).trans hpo
  have hFlt : F < s.objs.size := lt_of_obj? hF
  have hPlt : P < s.objs.size := lt_of_obj? hP
  have hcenvlt : c.env < s.envs.size := hw.closure_env hF hk
  let O : Loc := s.objs.size
  let oO : Obj := { kind := .ordinary, proto := some P }
  let R0 : EnvRec := { outer := some c.env, thisBinding := some (ctorThis s F) }
  let X : State := { s with objs := (s.objs.push oO).set! O (newInst P ks) }
  apply Total.of_succ; apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; rw [construct]
  simp only
  refine Total.bind_run (b := fo) (fun _ => run_getObj hF) ?_
  simp only [hk, hck, hcode]
  refine Total.bind_step (b := O) (s' := { s with objs := s.objs.push oO })
    (fun _ => run_ordinaryCreateFromConstructor hF hprot hP hpk) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine Total.bind_step (b := s.envs.size) (s' := { s with objs := s.objs.push oO, envs := s.envs.push R0 })
    (fun _ => by simp [newFunctionEnv, hck, run_allocEnv, R0, O, ctorThis]) ?_
  have hO1 : ({ s with objs := s.objs.push oO, envs := s.envs.push R0 } : State).obj? O = some oO := by
    simp [State.obj?, O]
  have hF1 : ({ s with objs := s.objs.push oO, envs := s.envs.push R0 } : State).obj? F = some fo := by
    simp only [State.obj?, Array.getElem?_push, show F ≠ s.objs.size by lomega, ite_false]; exact hF
  refine Total.bind_step (b := PUnit.unit) (s' := { X with envs := X.envs.push R0 }) (fun k => ?_) ?_
  · rw [initializeInstanceElements]
    simp only [run_bind, run_getObj hF1, hk, hck]
    rw [run_defineFields hO1 rfl rfl rfl (by simp [oO]) hks]
    simp [X, oO, newInst]
  apply Total.bind
  -- The worlds along the construction.
  have hOWF : ObjWF { s with objs := s.objs.push oO } O oO :=
    ⟨fun p hp => by cases hp; exact hPlt, by simp [oO], trivial⟩
  have w1 := hw.pushObj hOWF
  have hNWF : ObjWF { s with objs := s.objs.push oO } O (newInst P ks) :=
    ⟨fun p hp => by cases hp; exact hPlt, fun kp hkp => by
      simp only [newInst, List.mem_map] at hkp; obtain ⟨k, -, rfl⟩ := hkp; simp [Property.Valid, Value.Valid], trivial⟩
  obtain ⟨wX, xX⟩ := World.setObj hw (Extends.pushObj oO) w1.cells (Nat.le_refl _) hNWF
  have hXsize : X.objs.size = s.objs.size + 1 := by simp [X]
  have hAWF := ObjWF.argumentsObj (s := { X with objs := X.objs.push (argumentsObj X.intrinsics args) }) (args := args)
    (i := X.intrinsics) (l := X.objs.size) (wX.realm.objectPrototype.elim fun _ h => lt_of_obj? h.1)
    (by simpa [X] using Nat.lt_succ_of_lt wX.realm.arrayValues)
    (by simpa [X] using Nat.lt_succ_of_lt wX.realm.throwTypeError)
    (fun a ha => (hargs a ha).mono (by simp [X]; omega))
  have w2 := wX.pushObj hAWF
  let R1 : EnvRec := { R0 with vars := bodyVarsOf X.objs.size names args (lexicalNames body) }
  have hR1 : EnvWF { X with objs := X.objs.push (argumentsObj X.intrinsics args) } X.envs.size R1 := by
    refine ⟨fun o ho => by simp only [R1, R0, Option.some.injEq] at ho; subst ho; simpa [X] using hcenvlt,
      fun xb hxb v hv => ?_, fun b hb => ?_⟩
    · simp only [R1, bodyVarsOf, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hxb
      rcases hxb with (rfl | hxb) | ⟨p, _, rfl⟩
      · cases hv; simp [Value.Valid]
      · rcases paramBindings_values hxb hv with h' | rfl
        · exact (hargs v h').mono (by simp [X]; omega)
        · trivial
      · cases hv
    · simp only [R1, R0, ctorThis, Option.some.injEq] at hb; subst hb
      refine ⟨fun v hv => ?_, fun f hf => ?_, ?_⟩
      · cases hv; simp only [Value.Valid, Array.size_push]; rw [hXsize]; lomega
      · cases hf; simp only [Array.size_push]; rw [hXsize]; lomega
      · simp only [Value.Valid, Array.size_push]; rw [hXsize]; lomega
  have w4 := w2.pushEnv hR1
  have hS : JS.Logic.Frame ⟨s, s.envs.size, c.env, ctorThis s F⟩ (bodyVars (s.objs.size + 1) names args (lexicalNames body))
      s.envs.size { X with objs := X.objs.push (argumentsObj X.intrinsics args), envs := X.envs.push R1 } :=
    ⟨hw, w4, (xX.trans (Extends.pushObj _)).trans (Extends.pushEnv _), Nat.le_refl _, hcenvlt,
      by simp [State.env?, X, R1, R0, Ctx.record, bodyVars, bodyVarsOf], .refl _⟩
  have hOS : ({ X with objs := X.objs.push (argumentsObj X.intrinsics args), envs := X.envs.push R1 } : State).obj?
      s.objs.size = some (newInst P ks) := by
    simp only [State.obj?, Array.getElem?_push]
    simp [X, O]
  have := evalBody_simpleR (s := X) (R0 := R0) (args := args) (names := names) (.inr (.inr ⟨_, _, hck⟩))
    ⟨none, .classConstructor, by rw [hcode, hfn]⟩ hvar hfun hnodup harg rfl (h _ hS rfl hOS)
  exact this.succ.succ

end JS.Shallow
