import JS.Logic.World

/-!
# Link vocabulary

The predicates and lemmas the link theorems of programs are stated with: closures of known
functions, the postcondition of a call that returns an array of Numbers, and the facts that
evaluating names and `length` reads in such proofs comes down to.
-/

namespace JS.Logic

open JSString (ofString)

/-- The object at `l` is a closure of the function `f`, of kind `normal`, over the environment
record `env`. -/
def ClosureAt (s : State) (l : Loc) (f : Function) (env : EnvLoc) : Prop :=
  ∃ o c, s.obj? l = some o ∧ o.kind = .closure c ∧ c.code = .function f ∧ c.env = env ∧
    c.kind = .normal

theorem ClosureAt.extends {s s' : State} {l : Loc} {f : Function} {env : EnvLoc}
    (hx : Extends s s') (h : ClosureAt s l f env) : ClosureAt s' l f env := by
  obtain ⟨o, c, ho, hk, hc, he, hkind⟩ := h
  exact ⟨o, c, (hx.obj l (lt_of_obj? ho)).trans ho, hk, hc, he, hkind⟩

theorem ClosureAt.callable {s : State} {l : Loc} {f : Function} {env : EnvLoc}
    (h : ClosureAt s l f env) : Callable s (.object l) := by
  obtain ⟨o, c, ho, hk, _⟩ := h
  exact ⟨l, o, rfl, ho, Or.inl ⟨c, hk⟩⟩

/-- The postcondition of a call that returns an array of the Numbers `ys` and throws nothing:
the final state is a world that keeps every cell of `s`, and the returned array satisfies
`fresh`. -/
def ReturnsNumbers (s : State) (ys : Array Number) (fresh : Loc → Prop) : Post Value :=
  ⟨fun v s' => ∃ out, v = .object out ∧ DenseNumbers s' out ys ∧ fresh out ∧ World s' ∧
    Extends s s', fun _ _ => False⟩

/-- A total call with `ReturnsNumbers` has, for all fuel above some bound, exactly this outcome. -/
theorem Total.returnsNumbers {c : Nat → M Value} {s : State} {ys : Array Number}
    {fresh : Loc → Prop} (h : Total c (ReturnsNumbers s ys fresh) s) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (c k) s = (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ fresh out ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, ⟨r, s'⟩, hk, hq⟩ := h.converges
  rcases r with e | v
  · cases e <;> cases hq
  · obtain ⟨out, rfl, hd, hf, hw, hx⟩ := hq
    exact ⟨k₀, out, s', hk, hd, hf, hw, hx⟩

/-- An array literal of the Numbers `ys`, allocated in a world that keeps the cells of `s`,
returned. -/
theorem ReturnsNumbers.ofLiteral {s s₁ : State} {ys : Array Number} {fresh : Loc → Prop}
    {vals : List (Option Value)} (hw : World s₁) (hx : Extends s s₁)
    (hv : vals.toArray = ys.map fun y => some (.number y)) (hs : ys.size ≤ 2^32 - 1)
    (hf : fresh s₁.objs.size) :
    (ReturnsNumbers s ys fresh).ok (.object s₁.objs.size)
      { s₁ with objs := s₁.objs.push (literalArray s₁.intrinsics.arrayPrototype vals) } := by
  have ho : literalArray s₁.intrinsics.arrayPrototype vals = numberArray s₁.intrinsics.arrayPrototype ys := by
    simp only [literalArray, hv]; rfl
  rw [ho]
  refine ⟨_, rfl, by simp [DenseNumbers], hf, hw.pushObj (ObjWF.numberArray hw.arrayPrototype_lt hs),
    hx.trans (Extends.pushObj _)⟩

theorem World.closure_env {s : State} (hw : World s) {l : Loc} {o : Obj} {c : Closure}
    (ho : s.obj? l = some o) (hk : o.kind = .closure c) : c.env < s.envs.size := by
  have := (hw.cells.objs l o ho).kind
  rw [hk] at this
  exact this.1

/-! ## Evaluation facts -/

section facts

variable {s : State}

theorem lookupVar_here {env : EnvLoc} {x : String} {r : EnvRec} {b : Binding}
    (he : s.env? env = some r) (hb : r.vars.lookup x = some b) :
    lookupVar s env x = b.value := by
  simp [lookupVar, lookupBinding_here he hb]

theorem lookupVar_of_env {env : EnvLoc} {x : String} {r : EnvRec} (he : s.env? env = some r)
    (hb : (r.vars.lookup x).isSome) : lookupVar s env x = (r.vars.lookup x).bind (·.value) := by
  cases h : r.vars.lookup x with
  | none => simp [h] at hb
  | some b => rw [lookupVar_here he h]; rfl

theorem lookupVar_outer {env o : EnvLoc} {x : String} {r : EnvRec} (he : s.env? env = some r)
    (hb : r.vars.lookup x = none) (hu : r.unmodelled.contains x = false) (ho : r.outer = some o)
    (hlt : o < env) : lookupVar s env x = lookupVar s o x := by
  simp [lookupVar, lookupBinding_outer he hb hu ho hlt]

theorem getMemberP_length {l : Loc} {xs : Array Number} (h : DenseNumbers s l xs) :
    getMemberP s (.object l) (.string (ofString "length")) = some (.number (.ofNat xs.size)) := by
  have hown := ownProperty?_array_length (o := numberArray s.intrinsics.arrayPrototype xs)
    (numberArray_kind _ _)
  simp only [getMemberP, propertyKeyP, primitiveToString, Option.bind_some]
  rw [getPropP, findPropertyP_eq, h]
  simp [show ofString "length" = lengthKey from rfl, hown]

theorem getMemberP_index {l : Loc} {xs : Array Number} (h : DenseNumbers s l xs)
    (hs : xs.size ≤ 2^32 - 1) {i : Nat} (hi : i < xs.size) :
    getMemberP s (.object l) (.number (.ofNat i)) = some (.number xs[i]) := by
  have hav := h.arrayVals hs
  simp only [getMemberP, propertyKeyP, primitiveToString, Option.bind_some,
    Number.toJSString_ofNat (show i < 2^52 by omega)]
  rw [getPropP_index hav (by simpa using hi)]
  simp

theorem number_zero : (⟨0⟩ : Number) = .ofNat 0 := by
  rw [Number.ofNat_eq_ofInt]; exact Number.ofInt_zero.symm

end facts

/-! ## Destructuring an array of Numbers -/

/-- `const [h, ...t] = a` in the record `env` allocated after the world `s₀`, with `a` a nonempty
array of Numbers: afterwards `h` is the first element, `t` a new array of the others, and the state
is a world that keeps the cells of `s₀`. -/
theorem bindHeadRest_numbers {s₀ s : State} {env : EnvLoc} {R : EnvRec} {h t : String}
    {bh bt : Binding} {l : Loc} {xs : Array Number} {Q : Post Unit}
    (hw₀ : World s₀) (hx : Extends s₀ s) (hw : World s) (henv : s₀.envs.size ≤ env)
    (he : s.env? env = some R) (hbh : R.vars.lookup h = some bh)
    (hbt : (updateVars R.vars h { bh with value := some (.number xs[0]!) }).lookup t = some bt)
    (ha : DenseNumbers s l xs) (hne : 0 < xs.size)
    (hq : ∀ s', World s' → Extends s₀ s' → s.objs.size < s'.objs.size →
      DenseNumbers s' s.objs.size (xs.extract 1 xs.size) →
      s'.env? env = some { R with vars := updateVars (updateVars R.vars h
        { bh with value := some (.number xs[0]!) }) t { bt with value := some (.object s.objs.size) } } →
      Q.ok ⟨⟩ s') :
    Total (bindPattern · env .init (.array [some (.ident h)] (some (.ident t))) (.object l)) Q s := by
  have hs := ha.size_le hw
  have hav := ha.arrayVals hs
  have h0 : (xs.map Value.number)[0]'(by simpa using hne) = .number xs[0]! := by simp [hne]
  refine bindPattern_head_rest hav (by simpa using hne) he hbh (by rw [h0]; exact hbt) ?_
  rw [h0]
  have hl : env < s.envs.size := lt_of_env? he
  obtain ⟨hwa, hxa⟩ := World.write hw₀ hx hw.cells henv he (b := { bh with value := some (.number xs[0]!) })
    (x := h) (fun v hv => by cases hv; trivial)
  have hrest : restArray s (xs.map Value.number) =
      numberArray s.intrinsics.arrayPrototype (xs.extract 1 xs.size) := by
    simp only [restArray, numberArray, Obj.mk.injEq, and_true, ObjKind.array.injEq]
    apply Array.toList_inj.mp
    simp [Array.toList_extract, List.extract_eq_take_drop, List.drop_one]
    rfl
  generalize hσa : writeBinding s env R h { bh with value := some (.number xs[0]!) } = σa at hwa hxa
  have hσa_objs : σa.objs = s.objs := by rw [← hσa]; rfl
  have hσa_int : σa.intrinsics = s.intrinsics := by rw [← hσa]; rfl
  have hσa_env : σa.env? env = some { R with vars := updateVars R.vars h { bh with value := some (.number xs[0]!) } } := by
    rw [← hσa, writeBinding_env?]; simp [hl]
  rw [hrest, ← hσa_objs]
  have hwb : World { σa with objs := σa.objs.push (numberArray s.intrinsics.arrayPrototype (xs.extract 1 xs.size)) } :=
    hwa.pushObj (ObjWF.numberArray (by rw [hσa_objs]; exact hw.arrayPrototype_lt) (by simp; omega))
  have hxb := hxa.trans (Extends.pushObj (s := σa) (numberArray s.intrinsics.arrayPrototype (xs.extract 1 xs.size)))
  obtain ⟨hwc, hxc⟩ := World.write hw₀ hxb hwb.cells henv (by exact hσa_env)
    (b := { bt with value := some (.object σa.objs.size) }) (x := t)
    (fun v hv => by cases hv; simp [Value.Valid])
  refine hq _ hwc hxc (by simp [hσa_objs]) ?_ ?_
  · simp [DenseNumbers, State.obj?, hσa_objs, hσa_int]
  · have : env < σa.envs.size := by rw [← hσa]; simpa using hl
    rw [writeBinding_env?]; simp [this, hσa_objs]

/-! ## Blocks -/

/-- The environment record of a block without declarations. -/
def blockEnv (outer : EnvLoc) : EnvRec := { outer := some outer }

theorem World.pushBlock {s : State} (hw : World s) {e : EnvLoc} (he : e < s.envs.size) :
    World { s with envs := s.envs.push (blockEnv e) } :=
  hw.pushEnv ⟨fun o ho => by cases ho; exact he, fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem lookupBinding_block {s : State} {benv e : EnvLoc} {x : String}
    (hb : s.env? benv = some (blockEnv e)) (he : e < benv) :
    lookupBinding s benv x = lookupBinding s e x :=
  lookupBinding_outer hb rfl rfl rfl he

theorem lookupVar_block {s : State} {benv e : EnvLoc} {x : String}
    (hb : s.env? benv = some (blockEnv e)) (he : e < benv) :
    lookupVar s benv x = lookupVar s e x := by
  simp [lookupVar, lookupBinding_block hb he]

/-- A block without declarations, as `evalLabeled_block` states it with `blockEnv`. -/
theorem evalLabeled_block' {s : State} {env : EnvLoc} {Q : StmtPost} {labels : List String}
    {body : List Stmt} (hl : lexicalNames body = []) (hf : functionDecls body = [])
    (h : Total (evalStmts · s.envs.size body) Q.post { s with envs := s.envs.push (blockEnv env) }) :
    Total (evalLabeled · env labels (.block body)) Q.post s :=
  evalLabeled_block hl hf h

/-! ## Bindings -/

/-- Initializing the binding `x` of the record `env` allocated after the world `s₀`: afterwards the
state is a world that keeps the cells of `s₀` and has the same objects. -/
theorem bindIdent_world {s₀ s : State} {env : EnvLoc} {R : EnvRec} {x : String} {b : Binding}
    {v : Value} {Q : Post Unit} (hw₀ : World s₀) (hx : Extends s₀ s) (hw : World s)
    (henv : s₀.envs.size ≤ env) (he : s.env? env = some R) (hb : R.vars.lookup x = some b)
    (hv : v.Valid s)
    (hq : ∀ s', World s' → Extends s₀ s' → s'.objs = s.objs → s'.intrinsics = s.intrinsics →
      s'.env? env = some { R with vars := updateVars R.vars x { b with value := some v } } →
      (∀ e, e ≠ env → s'.env? e = s.env? e) → Q.ok ⟨⟩ s') :
    Total (bindPattern · env .init (.ident x) v) Q s := by
  refine bindPattern_ident he hb ?_
  obtain ⟨hw', hx'⟩ := World.write hw₀ hx hw.cells henv he (b := { b with value := some v }) (x := x)
    (fun v' hv' => by cases hv'; exact hv)
  have hl := lt_of_env? he
  refine hq _ hw' hx' rfl rfl (by rw [writeBinding_env?]; simp [hl]) (fun e he' => ?_)
  rw [writeBinding_env?]; simp [Ne.symm he']

end JS.Logic
