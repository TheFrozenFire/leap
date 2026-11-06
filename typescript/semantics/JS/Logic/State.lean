import JS.Logic.Basic

/-!
# Well-formed states

`Extends s s'`: `s'` keeps every object and environment record of `s`, its intrinsics and its
global environment; evaluation only adds cells and writes cells it added. `World s`: every
reference in `s` is valid, prototype and outer-environment chains point to older cells (so they are
acyclic), every array length is at most 2^32 − 1, and the realm has the built-ins whose
specifications the logic proves (`Realm`).
-/

namespace JS

/-- A value refers only to existing objects. -/
def Value.Valid (s : State) : Value → Prop
  | .object l => l < s.objs.size
  | _ => True

theorem Value.Valid.mono {s s' : State} {v : Value} (h : s.objs.size ≤ s'.objs.size)
    (hv : v.Valid s) : v.Valid s' := by
  cases v with
  | object l => exact Nat.lt_of_lt_of_le hv h
  | _ => trivial

/-- A property refers only to existing objects. -/
def Property.Valid (s : State) : Property → Prop
  | .data v .. => v.Valid s
  | .accessor g st .. => g.Valid s ∧ st.Valid s

theorem Property.Valid.mono {s s' : State} {p : Property} (h : s.objs.size ≤ s'.objs.size)
    (hp : p.Valid s) : p.Valid s' := by
  cases p with
  | data v => exact Value.Valid.mono (v := v) h hp
  | accessor g st => exact ⟨Value.Valid.mono (v := g) h hp.1, Value.Valid.mono (v := st) h hp.2⟩

end JS

namespace JS.Logic

open JSString (ofString)

/-- `s'` keeps every object and environment record of `s`, the intrinsics and the global
environment. -/
structure Extends (s s' : State) : Prop where
  objs_size : s.objs.size ≤ s'.objs.size
  envs_size : s.envs.size ≤ s'.envs.size
  obj : ∀ l, l < s.objs.size → s'.obj? l = s.obj? l
  env : ∀ e, e < s.envs.size → s'.env? e = s.env? e
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv

/-- A closure's environment, home object and field initializers exist. -/
def ClosureWF (s : State) (c : Closure) : Prop :=
  c.env < s.envs.size ∧ (∀ h, c.homeObject = some h → h < s.objs.size) ∧
    ∀ k fields, c.kind = .classConstructor k fields →
      ∀ f ∈ fields, ∀ i, f.initializer = some i → i < s.objs.size

/-- The well-formedness of an object kind: an array's length is at most 2^32 − 1; a closure is
well-formed. -/
def KindWF (s : State) : ObjKind → Prop
  | .array length _ => length ≤ 2^32 - 1
  | .closure c => ClosureWF s c
  | _ => True

/-- The object at `l` is well-formed: its prototype is older and its values are valid. -/
structure ObjWF (s : State) (l : Loc) (o : Obj) : Prop where
  proto : ∀ p, o.proto = some p → p < l
  props : ∀ kp ∈ o.props, kp.2.Valid s
  kind : KindWF s o.kind

/-- The environment record at `e` is well-formed: its outer environment is older and its values
are valid. -/
structure EnvWF (s : State) (e : EnvLoc) (r : EnvRec) : Prop where
  outer : ∀ o, r.outer = some o → o < e
  vars : ∀ xb ∈ r.vars, ∀ v, xb.2.value = some v → v.Valid s
  this : ∀ b, r.thisBinding = some b → (∀ v, b.value = some v → v.Valid s) ∧
    (∀ f, b.functionObject = some f → f < s.objs.size) ∧ b.newTarget.Valid s

/-- Every cell of the state is well-formed. -/
structure CellsWF (s : State) : Prop where
  objs : ∀ l o, s.obj? l = some o → ObjWF s l o
  envs : ∀ e r, s.env? e = some r → EnvWF s e r

/-- An object's own property `key` holds the built-in function object of the given name. -/
def HasBuiltinMethod (s : State) (o : Obj) (key : PropertyKey) (name : String) : Prop :=
  ∃ f w e c fo, o.ownProperty? key = some (.data (.object f) w e c) ∧
    s.obj? f = some fo ∧ fo.kind = .builtin name

/-- No array-index key is an own property of the object or unmodelled on it. -/
def NoIndexProps (o : Obj) : Prop :=
  ∀ i, i < 2^32 - 1 → o.ownProperty? (JSString.ofNat i) = none ∧
    o.unmodelled.contains (JSString.ofNat i) = false

/-- The realm has the built-ins whose specifications the logic proves: `Object.prototype` ends
prototype chains, `Array.prototype` inherits from it and has `push`, `slice`, `constructor` and
`@@iterator` (`Array.prototype.values`), neither has array-index properties,
`%ArrayIteratorPrototype%` has `next`, and the global `Math` has `floor`. -/
structure Realm (s : State) : Prop where
  objectPrototype : ∃ o, s.obj? s.intrinsics.objectPrototype = some o ∧ o.proto = none ∧
    NoIndexProps o
  arrayPrototype : ∃ o, s.obj? s.intrinsics.arrayPrototype = some o ∧
    o.proto = some s.intrinsics.objectPrototype ∧ NoIndexProps o ∧
    HasBuiltinMethod s o (ofString "push") "Array.prototype.push" ∧
    HasBuiltinMethod s o (ofString "slice") "Array.prototype.slice" ∧
    HasBuiltinMethod s o (ofString "constructor") "Array" ∧
    HasBuiltinMethod s o (.ofWellKnown .iterator) "Array.prototype.values"
  arrayIteratorPrototype : ∃ o, s.obj? s.intrinsics.arrayIteratorPrototype = some o ∧
    HasBuiltinMethod s o (ofString "next") "%ArrayIteratorPrototype%.next"
  functionPrototype : s.intrinsics.functionPrototype < s.objs.size
  math : ∃ g b m mo, s.env? s.globalEnv = some g ∧ g.vars.lookup "Math" = some b ∧
    b.value = some (.object m) ∧ s.obj? m = some mo ∧
    HasBuiltinMethod s mo (ofString "floor") "Math.floor"

/-- A well-formed state whose realm has the certified built-ins. -/
structure World (s : State) : Prop where
  cells : CellsWF s
  realm : Realm s

/-! ## Store lemmas -/

section store

variable {s : State}

@[simp] theorem obj?_pushObj {o : Obj} {l : Loc} :
    ({ s with objs := s.objs.push o } : State).obj? l =
      if l = s.objs.size then some o else s.obj? l := by
  simp [State.obj?, Array.getElem?_push]

@[simp] theorem env?_pushEnv {r : EnvRec} {e : EnvLoc} :
    ({ s with envs := s.envs.push r } : State).env? e =
      if e = s.envs.size then some r else s.env? e := by
  simp [State.env?, Array.getElem?_push]

@[simp] theorem obj?_setObj {o : Obj} {l l' : Loc} :
    ({ s with objs := s.objs.set! l o } : State).obj? l' =
      if l = l' then (if l < s.objs.size then some o else none) else s.obj? l' := by
  simp [State.obj?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]

@[simp] theorem env?_setEnv {r : EnvRec} {e e' : EnvLoc} :
    ({ s with envs := s.envs.set! e r } : State).env? e' =
      if e = e' then (if e < s.envs.size then some r else none) else s.env? e' := by
  simp [State.env?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]

@[simp] theorem obj?_setIfInBounds {o : Obj} {l l' : Loc} :
    ({ s with objs := s.objs.setIfInBounds l o } : State).obj? l' =
      if l = l' then (if l < s.objs.size then some o else none) else s.obj? l' := by
  simp [State.obj?, Array.getElem?_setIfInBounds]

@[simp] theorem env?_setIfInBounds {r : EnvRec} {e e' : EnvLoc} :
    ({ s with envs := s.envs.setIfInBounds e r } : State).env? e' =
      if e = e' then (if e < s.envs.size then some r else none) else s.env? e' := by
  simp [State.env?, Array.getElem?_setIfInBounds]

theorem lt_of_obj? {l : Loc} {o : Obj} (h : s.obj? l = some o) : l < s.objs.size := by
  simp only [State.obj?] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

theorem lt_of_env? {e : EnvLoc} {r : EnvRec} (h : s.env? e = some r) : e < s.envs.size := by
  simp only [State.env?] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

end store

/-! ## Extension -/

namespace Extends

variable {s s' s'' : State}

@[refl] theorem refl (s : State) : Extends s s :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem trans (h : Extends s s') (h' : Extends s' s'') : Extends s s'' :=
  ⟨Nat.le_trans h.objs_size h'.objs_size, Nat.le_trans h.envs_size h'.envs_size,
   fun l hl => (h'.obj l (Nat.lt_of_lt_of_le hl h.objs_size)).trans (h.obj l hl),
   fun e he => (h'.env e (Nat.lt_of_lt_of_le he h.envs_size)).trans (h.env e he),
   h'.intrinsics.trans h.intrinsics, h'.globalEnv.trans h.globalEnv⟩

theorem pushObj (o : Obj) : Extends s { s with objs := s.objs.push o } :=
  ⟨by simp, Nat.le_refl _, fun l hl => by simp [Nat.ne_of_lt hl], fun _ _ => rfl, rfl, rfl⟩

theorem pushEnv (r : EnvRec) : Extends s { s with envs := s.envs.push r } :=
  ⟨Nat.le_refl _, by simp, fun _ _ => rfl, fun e he => by simp [Nat.ne_of_lt he], rfl, rfl⟩

/-- Writing an object `s` does not have keeps the cells of `s`. -/
theorem setObj (h : Extends s s') {l : Loc} (hl : s.objs.size ≤ l) (o : Obj) :
    Extends s { s' with objs := s'.objs.set! l o } :=
  ⟨by simpa using h.objs_size, h.envs_size,
   fun l' hl' => by
     simp only [obj?_setObj, Nat.ne_of_gt (Nat.lt_of_lt_of_le hl' hl), ite_false]; exact h.obj l' hl',
   h.env, h.intrinsics, h.globalEnv⟩

/-- Writing an environment record `s` does not have keeps the cells of `s`. -/
theorem setEnv (h : Extends s s') {e : EnvLoc} (he : s.envs.size ≤ e) (r : EnvRec) :
    Extends s { s' with envs := s'.envs.set! e r } :=
  ⟨h.objs_size, by simpa using h.envs_size, h.obj,
   fun e' he' => by
     simp only [env?_setEnv, Nat.ne_of_gt (Nat.lt_of_lt_of_le he' he), ite_false]; exact h.env e' he',
   h.intrinsics, h.globalEnv⟩

theorem valid (h : Extends s s') {v : Value} (hv : v.Valid s) : v.Valid s' :=
  hv.mono h.objs_size

end Extends

/-! ## Well-formedness -/

theorem KindWF.mono {s s' : State} {k : ObjKind} (ho : s.objs.size ≤ s'.objs.size)
    (he : s.envs.size ≤ s'.envs.size) (h : KindWF s k) : KindWF s' k := by
  cases k with
  | array => exact h
  | closure c =>
    obtain ⟨h1, h2, h3⟩ := (h : ClosureWF s c)
    exact ⟨Nat.lt_of_lt_of_le h1 he, fun x hx => Nat.lt_of_lt_of_le (h2 x hx) ho,
      fun k fs hk f hf i hi => Nat.lt_of_lt_of_le (h3 k fs hk f hf i hi) ho⟩
  | _ => trivial

theorem ObjWF.mono {s s' : State} {l : Loc} {o : Obj} (ho : s.objs.size ≤ s'.objs.size)
    (he : s.envs.size ≤ s'.envs.size) (h : ObjWF s l o) : ObjWF s' l o :=
  ⟨h.proto, fun kp hkp => (h.props kp hkp).mono ho, h.kind.mono ho he⟩

theorem EnvWF.mono {s s' : State} {e : EnvLoc} {r : EnvRec} (ho : s.objs.size ≤ s'.objs.size)
    (h : EnvWF s e r) : EnvWF s' e r :=
  ⟨h.outer, fun xb hxb v hv => (h.vars xb hxb v hv).mono ho, fun b hb =>
    ⟨fun v hv => ((h.this b hb).1 v hv).mono ho, fun f hf => Nat.lt_of_lt_of_le ((h.this b hb).2.1 f hf) ho,
      ((h.this b hb).2.2).mono ho⟩⟩

namespace CellsWF

variable {s : State}

theorem pushObj (h : CellsWF s) {o : Obj}
    (ho : ObjWF { s with objs := s.objs.push o } s.objs.size o) :
    CellsWF { s with objs := s.objs.push o } := by
  constructor
  · intro l o' hl
    simp only [obj?_pushObj] at hl
    split at hl
    · subst_vars; cases hl; exact ho
    · exact ObjWF.mono (s := s) (by simp) (Nat.le_refl _) (h.objs l o' hl)
  · intro e r he
    exact EnvWF.mono (s := s) (by simp) (h.envs e r he)

theorem pushEnv (h : CellsWF s) {r : EnvRec} (hr : EnvWF s s.envs.size r) :
    CellsWF { s with envs := s.envs.push r } := by
  constructor
  · intro l o hl
    exact ObjWF.mono (s := s) (Nat.le_refl _) (by simp) (h.objs l o hl)
  · intro e r' he
    simp only [env?_pushEnv] at he
    split at he
    · subst_vars; cases he; exact EnvWF.mono (s := s) (Nat.le_refl _) hr
    · exact EnvWF.mono (s := s) (Nat.le_refl _) (h.envs e r' he)

theorem setObj (h : CellsWF s) {l : Loc} {o : Obj} (ho : ObjWF s l o) :
    CellsWF { s with objs := s.objs.set! l o } := by
  constructor
  · intro l' o' hl
    simp only [obj?_setObj] at hl
    split at hl
    · split at hl
      · subst_vars; cases hl; exact ObjWF.mono (s := s) (by simp) (Nat.le_refl _) ho
      · cases hl
    · exact ObjWF.mono (s := s) (by simp) (Nat.le_refl _) (h.objs l' o' hl)
  · intro e r he
    exact EnvWF.mono (s := s) (by simp) (h.envs e r he)

theorem setEnv (h : CellsWF s) {e : EnvLoc} {r : EnvRec} (hr : EnvWF s e r) :
    CellsWF { s with envs := s.envs.set! e r } := by
  constructor
  · intro l o hl
    exact ObjWF.mono (s := s) (Nat.le_refl _) (by simp) (h.objs l o hl)
  · intro e' r' he
    simp only [env?_setEnv] at he
    split at he
    · split at he
      · subst_vars; cases he; exact EnvWF.mono (s := s) (Nat.le_refl _) hr
      · cases he
    · exact EnvWF.mono (s := s) (Nat.le_refl _) (h.envs e' r' he)

end CellsWF

theorem HasBuiltinMethod.extend {s s' : State} {o : Obj} {key : PropertyKey} {name : String} (hx : Extends s s')
    (h : HasBuiltinMethod s o key name) : HasBuiltinMethod s' o key name := by
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := h
  exact ⟨f, w, e, c, fo, hp, (hx.obj f (lt_of_obj? hf)).trans hf, hk⟩

theorem Realm.extend {s s' : State} (h : Realm s) (hx : Extends s s') : Realm s' := by
  obtain ⟨⟨oo, hoo, hop, hoi⟩, ⟨ao, hao, hap, hai, hpush, hslice, hctor, hiter⟩, ⟨io, hio, hnext⟩,
    hfp, ⟨g, b, m, mo, hg, hb, hbv, hm, hfloor⟩⟩ := h
  have ho : ∀ {l o}, s.obj? l = some o → s'.obj? l = some o :=
    fun hl => (hx.obj _ (lt_of_obj? hl)).trans hl
  refine ⟨⟨oo, ?_, hop, hoi⟩, ⟨ao, ?_, ?_, hai, hpush.extend hx, hslice.extend hx,
    hctor.extend hx, hiter.extend hx⟩, ⟨io, ?_, hnext.extend hx⟩, ?_,
    ⟨g, b, m, mo, ?_, hb, hbv, ho hm, hfloor.extend hx⟩⟩
  · rw [hx.intrinsics]; exact ho hoo
  · rw [hx.intrinsics]; exact ho hao
  · rw [hx.intrinsics]; exact hap
  · rw [hx.intrinsics]; exact ho hio
  · rw [hx.intrinsics]; exact Nat.lt_of_lt_of_le hfp hx.objs_size
  · rw [hx.globalEnv]; exact (hx.env _ (lt_of_env? hg)).trans hg

/-- A state that keeps the cells of a world and whose cells are well-formed is a world. -/
theorem World.of_extends {s s' : State} (h : World s) (hx : Extends s s') (hc : CellsWF s') :
    World s' := ⟨hc, h.realm.extend hx⟩

theorem World.arrayPrototype_lt {s : State} (h : World s) :
    s.intrinsics.arrayPrototype < s.objs.size := by
  obtain ⟨o, ho, _⟩ := h.realm.arrayPrototype
  exact lt_of_obj? ho

theorem World.proto_lt {s : State} (h : World s) {l : Loc} {o : Obj} (ho : s.obj? l = some o)
    {p : Loc} (hp : o.proto = some p) : p < l :=
  (h.cells.objs l o ho).proto p hp

theorem World.outer_lt {s : State} (h : World s) {e : EnvLoc} {r : EnvRec} (he : s.env? e = some r)
    {o : EnvLoc} (ho : r.outer = some o) : o < e :=
  (h.cells.envs e r he).outer o ho

end JS.Logic
