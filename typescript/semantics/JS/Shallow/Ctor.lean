import JS.Shallow.Class

/-!
# Constructors

`new C()` for a base class `C` with one field without an initializer whose constructor, without
parameters, assigns the field a new empty array (`construct_newArray`): the construction allocates
an ordinary object with the class prototype, defines the field as `undefined`, runs the body, which
assigns it, and returns the object, an instance of `C` (`InstAt`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- The constructor of a base class in the realm: the class constructor closure at `F` with the
instance fields `fields` and the code `code` over the class environment `cenv`, whose `prototype`
property holds the ordinary object `P`. -/
def CtorAt (realm : State) (F P : Loc) (fields : List ClassField) (code : Code) (cenv : EnvLoc) : Prop :=
  ∃ fo c, realm.obj? F = some fo ∧ fo.kind = .closure c ∧ c.kind = .classConstructor .base fields ∧
    c.code = code ∧ c.env = cenv ∧ fo.unmodelled = [] ∧
    fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false) ∧
    ∃ po, realm.obj? P = some po ∧ po.kind = .ordinary

section run

variable {s : State} {call : CallFn}

theorem run_ordinaryCreateFromConstructor {F P : Loc} {fo po : Obj} (hF : s.obj? F = some fo)
    (hp : fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false))
    (hpo : s.obj? P = some po) (hpk : po.kind = .ordinary) :
    run (ordinaryCreateFromConstructor call (.object F)) s =
      (.ok s.objs.size, { s with objs := s.objs.push { kind := .ordinary, proto := some P } }) := by
  have hg : getPropP s F (.string (ofString "prototype")) = some (.object P) := getPropP_own hF hp
  simp [ordinaryCreateFromConstructor, getPrototypeFromConstructor, run_bind, run_getProp hg, checkPrototype,
    run_getObj hpo, hpk, ordinaryObjectCreate, run_allocObj, intrinsics]

end run

/-- The fields of a class without initializers, by their keys. -/
def plainFields (ks : List PropertyKey) : List ClassField := ks.map fun k => ⟨k, none⟩

theorem run_defineFields {s : State} {k : Nat} {O : Loc} {o : Obj} (ho : s.obj? O = some o) (hk : o.kind = .ordinary)
    (he : o.extensible = true) (hu : o.unmodelled = []) {ks : List PropertyKey}
    (hnone : ∀ x ∈ ks, o.props.lookup x = none) (hnd : ks.Nodup) :
    run (forIn (plainFields ks) PUnit.unit fun field _ => do
        defineField (k + 1) O field
        pure (ForInStep.yield PUnit.unit)) s =
      (.ok PUnit.unit, { s with objs := s.objs.set! O { o with props := o.props ++ ks.map fun x => (x, .data .undefined) } }) := by
  induction ks generalizing s o with
  | nil =>
    have : s.objs.set! O o = s.objs := by
      simp only [Array.set!_eq_setIfInBounds]; exact setIfInBounds_self ho
    simp only [plainFields, List.map_nil, List.forIn_nil, List.append_nil, run_pure]
    rw [this]
  | cons x ks ih =>
    simp only [plainFields, List.map_cons, List.forIn_cons] at ih ⊢
    have h1 := run_createDataProperty_ordinary (call := callFunction k) (v := .undefined) ho hk he hu
      (hnone x (by simp))
    have hnd' := List.nodup_cons.1 hnd
    have ho' : ({ s with objs := s.objs.set! O { o with props := o.props ++ [(x, .data .undefined)] } } : State).obj? O =
        some { o with props := o.props ++ [(x, .data .undefined)] } := by
      simp [State.obj?, lt_of_obj? ho]
    have h2 : run (defineField (k + 1) O ⟨x, none⟩) s =
        (.ok (), { s with objs := s.objs.set! O { o with props := o.props ++ [(x, .data .undefined)] } }) := by
      simp only [defineField, run_bind, run_pure]; exact h1
    simp only [run_bind, h2, run_pure]
    have ih' := ih ho' hk he hu (fun y hy => by
      have hxy : (y == x) = false := beq_false_of_ne fun e => hnd'.1 (e ▸ hy)
      simp [List.lookup_append, hnone y (by simp [hy]), List.lookup, hxy]) hnd'.2
    rw [ih']
    simp [List.append_assoc]

/-- `obj.key = []` for an ordinary object with a writable own field `key`. -/
theorem total_assign_member_newArray {st : State} {E : EnvLoc} {obj : Expr} {key : String} {O : Loc} {o : Obj}
    {old : Value} {Q : Post Value} (hobj : evalP st E obj = some (.object O)) (ho : st.obj? O = some o)
    (hk : o.kind = .ordinary) (he : o.extensible = true) (hu : o.unmodelled = [])
    (hp : o.props.lookup (.string (ofString key)) = some (.data old))
    (hq : Q.ok (.object st.objs.size) { st with objs := (st.objs.push (literalArray st.intrinsics.arrayPrototype [])).set! O { o with props := replaceData o.props (.string (ofString key)) (.object st.objs.size) } }) :
    Total (evalExpr · E (.assign none (.member obj key) (.array []))) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [bind_assoc, pure_bind]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  apply Total.bind
  have ho' : ({ st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } : State).obj? O = some o := by
    have hlt : O < st.objs.size := lt_of_obj? ho
    have hne : O ≠ st.objs.size := by lomega
    simp only [State.obj?, Array.getElem?_push, hne, ite_false]
    exact ho
  refine (evalExpr_array (evalElems_nil ⟨by simp, ?_⟩)).succ
  refine Total.of_forall (o := (.ok _, _)) (fun _ => ?_) hq
  simp [putRef, putV, run_bind, run_toPropertyKey (v := .string (ofString key)) rfl,
    run_objSet_ordinary ho' hk he hu hp]




/-- `new C()` for a base class `C` with one field `key` without an initializer, whose constructor
takes no parameters and assigns the field a new empty array: the construction returns a new
instance whose field holds an empty array. -/
theorem construct_newArray {s realm : State} {F P : Loc} {cenv : EnvLoc} {key : String} {fn : Function}
    (hw : World s) (hx : Extends realm s)
    (hctor : CtorAt realm F P (plainFields [.string (ofString key)]) (.function fn) cenv)
    (hfn : fn = .mk none [] none [.expr (.assign none (.member .this key) (.array []))] .classConstructor) :
    Total (construct · (.object F) [] (.object F))
      ⟨fun v st' => ∃ O, v = .object O ∧ InstAt st' realm O P [(.string (ofString key), .arr [])] ∧ World st' ∧
        Extends s st', fun _ _ => False⟩ s := by
  obtain ⟨fo, c, hfo, hk, hck, hcode, hcenv, -, hprot, po, hpo, hpk⟩ := hctor
  have hF : s.obj? F = some fo := (hx.obj F (lt_of_obj? hfo)).trans hfo
  have hP : s.obj? P = some po := (hx.obj P (lt_of_obj? hpo)).trans hpo
  have hFlt : F < s.objs.size := lt_of_obj? hF
  have hPlt : P < s.objs.size := lt_of_obj? hP
  have hcenvlt : c.env < s.envs.size := hw.closure_env hF hk
  let O : Loc := s.objs.size
  let oO : Obj := { kind := .ordinary, proto := some P }
  let k0 : PropertyKey := .string (ofString key)
  let oO1 : Obj := { oO with props := [(k0, .data .undefined)] }
  let R0 : EnvRec := { outer := some c.env, thisBinding := some { value := some (.object O), functionObject := some F, newTarget := .object F } }
  let X : State := { s with objs := (s.objs.push oO).set! O oO1 }
  apply Total.of_succ; apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; rw [construct]
  simp only
  refine Total.bind_run (b := fo) (fun _ => run_getObj hF) ?_
  simp only [hk, hck, hcode]
  refine Total.bind_step (b := O) (s' := { s with objs := s.objs.push oO })
    (fun _ => run_ordinaryCreateFromConstructor hF hprot hP hpk) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine Total.bind_step (b := s.envs.size) (s' := { s with objs := s.objs.push oO, envs := s.envs.push R0 })
    (fun _ => by simp [newFunctionEnv, hck, run_allocEnv, R0, O]) ?_
  have hO1 : ({ s with objs := s.objs.push oO, envs := s.envs.push R0 } : State).obj? O = some oO := by
    simp [State.obj?, O]
  have hF1 : ({ s with objs := s.objs.push oO, envs := s.envs.push R0 } : State).obj? F = some fo := by
    simp only [State.obj?, Array.getElem?_push, show F ≠ s.objs.size by lomega, ite_false]; exact hF
  refine Total.bind_step (b := PUnit.unit) (s' := { X with envs := X.envs.push R0 }) (fun k => ?_) ?_
  · rw [initializeInstanceElements]
    simp only [run_bind, run_getObj hF1, hk, hck]
    rw [run_defineFields hO1 rfl rfl rfl (by simp [oO]) (by simp)]
    simp [X, oO1, oO, k0]
  apply Total.bind
  let argsO := argumentsObj X.intrinsics []
  let R1 : EnvRec := { R0 with vars := bodyVarsOf X.objs.size [] [] [] }
  let S4 : State := { X with objs := X.objs.push argsO, envs := X.envs.push R1 }
  let A : Loc := S4.objs.size
  let oO2 : Obj := { oO1 with props := replaceData oO1.props k0 (.object A) }
  let S5 : State := { S4 with objs := (S4.objs.push (literalArray S4.intrinsics.arrayPrototype [])).set! O oO2 }
  have hXsize : X.objs.size = s.objs.size + 1 := by simp [X]
  have hthis : evalP S4 s.envs.size .this = some (.object O) := by
    have he : S4.env? s.envs.size = some R1 := by simp [S4, X, State.env?]
    simp [evalP, thisValueP, thisBindingP_here he (b := { value := some (.object O), functionObject := some F, newTarget := .object F }) rfl]
  have ho4 : S4.obj? O = some oO1 := by
    have hlt : O < X.objs.size := by rw [hXsize]; exact Nat.lt_succ_self _
    simp only [S4, State.obj?, Array.getElem?_push, show O ≠ X.objs.size by lomega, ite_false]
    simp [X, O]
  have hbody : Total (evalStmts · s.envs.size [.expr (.assign none (.member .this key) (.array []))])
      (StmtPost.ofCall (Post.bind ⟨fun v st' => ∃ O, v = .object O ∧ InstAt st' realm O P [(.string (ofString key), .arr [])] ∧ World st' ∧ Extends s st', fun _ _ => False⟩ fun k result => pure (if (match result with | .object _ => true | _ => false) = true then result else .object O))).post S4 := by
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr
      (total_assign_member_newArray (old := .undefined) hthis ho4 rfl rfl rfl (by simp [oO1, k0]) ?_)))
    refine evalStmts_nil ?_
    -- The worlds along the construction.
    have hOWF : ObjWF { s with objs := s.objs.push oO } O oO :=
      ⟨fun p hp => by cases hp; exact hPlt, by simp [oO], trivial⟩
    have w1 := hw.pushObj hOWF
    have hO1WF : ObjWF { s with objs := s.objs.push oO } O oO1 :=
      ⟨fun p hp => by cases hp; exact hPlt, by simp [oO1, Property.Valid, Value.Valid], trivial⟩
    obtain ⟨wX, xX⟩ := World.setObj hw (Extends.pushObj oO) w1.cells (Nat.le_refl _) hO1WF
    have hAWF := ObjWF.argumentsObj (s := { X with objs := X.objs.push argsO }) (args := []) (i := X.intrinsics)
      (l := X.objs.size) (wX.realm.objectPrototype.elim fun _ h => lt_of_obj? h.1)
      (by simpa [X] using Nat.lt_succ_of_lt wX.realm.arrayValues)
      (by simpa [X] using Nat.lt_succ_of_lt wX.realm.throwTypeError) (by simp)
    have w2 := wX.pushObj hAWF
    have hR1 : EnvWF { X with objs := X.objs.push argsO } X.envs.size R1 := by
      refine ⟨fun o ho => by simp only [R1, R0, Option.some.injEq] at ho; subst ho; simpa [X] using hcenvlt,
        fun xb hxb v hv => ?_, fun b hb => ?_⟩
      · simp only [R1, bodyVarsOf, paramBindings, List.map_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hxb
        subst hxb; cases hv; simp [Value.Valid]
      · simp only [R1, R0, Option.some.injEq] at hb; subst hb
        refine ⟨fun v hv => ?_, fun f hf => ?_, ?_⟩
        · cases hv; simp only [Value.Valid, Array.size_push]; rw [hXsize]; lomega
        · cases hf; simp only [Array.size_push]; rw [hXsize]; lomega
        · simp only [Value.Valid, Array.size_push]; rw [hXsize]; lomega
    have w4 : World S4 := w2.pushEnv hR1
    let lit := literalArray S4.intrinsics.arrayPrototype []
    have hlitWF : ObjWF { S4 with objs := S4.objs.push lit } S4.objs.size lit :=
      ⟨fun p hp => by
        simp only [lit, literalArray, Option.some.injEq] at hp; subst hp
        exact Nat.lt_of_lt_of_le w4.arrayPrototype_lt (Nat.le_refl _), by simp [lit, literalArray], by
        simp [lit, literalArray, KindWF]⟩
    have w5 := w4.pushObj hlitWF
    have hS4size : S4.objs.size = s.objs.size + 2 := by simp [S4, hXsize]
    have hO2WF : ObjWF { S4 with objs := S4.objs.push lit } O
        { oO1 with props := replaceData oO1.props (.string (ofString key)) (.object S4.objs.size) } :=
      ⟨fun p hp => by cases hp; exact hPlt, by
        simp [oO1, replaceData, k0, Property.Valid, Value.Valid], trivial⟩
    have hx5 : Extends s { S4 with objs := S4.objs.push lit } :=
      ((xX.trans (Extends.pushObj argsO)).trans (Extends.pushEnv R1)).trans (Extends.pushObj lit)
    obtain ⟨w6, x6⟩ := World.setObj hw hx5 w5.cells (Nat.le_refl _) hO2WF
    refine Total.pure ⟨O, rfl, ?_, w6, x6⟩
    have hOlt : O < S4.objs.size + 1 := by rw [hS4size]; lomega
    have hAO : S4.objs.size ≠ O := by rw [hS4size]; lomega
    have hobjO : ({ S4 with objs := (S4.objs.push lit).set! O { oO1 with props := replaceData oO1.props (.string (ofString key)) (.object S4.objs.size) } } : State).obj? O =
        some (recordObject P (instProps [(.string (ofString key), .arr [])] [S4.objs.size])) := by
      simp [State.obj?, hOlt, oO1, oO, k0, replaceData, recordObject, instProps, SVal.enc]
    have hobjA : ({ S4 with objs := (S4.objs.push lit).set! O { oO1 with props := replaceData oO1.props (.string (ofString key)) (.object S4.objs.size) } } : State).obj? S4.objs.size =
        some (denseArray S4.intrinsics.arrayPrototype []) := by
      simp only [State.obj?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm hAO, ite_false,
        Array.getElem?_push_size]
      simp [lit, literalArray, denseArray, arrayPrefix, denseProps]
    refine ⟨⟨P, [S4.objs.size], rfl, hobjO, fun p hp hpo => ?_, by simp [objLocs, SVal.isObj], by simp⟩,
      fun p hp k hk => ?_, ?_, ?_, fun m hm => ?_, fun m hm => ?_⟩
    rotate_left 5
    · rw [SVal.frozen_inst hobjO] at hm
      simp [SVal.fieldFrozen] at hm
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hobjA, hAO⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; cases hk
    · rw [protoOf, hobjO]; rfl
    · exact Nat.le_trans hx.objs_size (Nat.le_refl _)
    · have hm' : m = S4.objs.size := by
        rw [SVal.fieldLocs, hobjO] at hm
        simpa [recordObject, instProps, propLocs, SVal.enc] using hm
      subst hm'
      rw [hS4size]; exact Nat.le_trans hx.objs_size (by lomega)
  have := evalBody_simpleR (s := X) (R0 := R0) (args := []) (names := []) (.inr (.inr ⟨_, _, hck⟩))
    ⟨none, .classConstructor, by rw [hcode, hfn]; rfl⟩ rfl rfl (by simp [lexicalNames]) (by simp [lexicalNames]) rfl hbody
  exact this.succ.succ

end JS.Shallow
