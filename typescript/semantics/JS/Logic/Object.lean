import JS.Logic.Env

/-!
# Object primitives

Specifications of the object operations of the interpreter, by their outcome and final state.
`findPropertyP s l k` is property lookup along the prototype chain (OrdinaryGet without
accessors) as a function of the state, following prototypes only to older objects, which every
well-formed state has. Reads change nothing; allocation adds one object; the array writes change
the one array they write.

These are the only specifications that look into property access: the rules for expressions and
built-ins use `getPropP`, `getMemberP` and the array lemmas below.
-/

namespace JS.Logic

open JSString (ofString)

/-- Property lookup from `l` along prototypes with smaller addresses: `some (some p)` when a
property is found, `some none` when the chain ends without one, `none` when the lookup reaches
something the specification does not cover. -/
def findPropertyP (s : State) (l : Loc) (k : JSString) : Option (Option Property) :=
  match s.obj? l with
  | none => none
  | some o =>
    match o.ownProperty? k with
    | some p => some (some p)
    | none =>
      if o.unmodelled.contains k then none else
      match o.proto with
      | none => some none
      | some p => if p < l then findPropertyP s p k else none
termination_by l

/-- [[Get]] of a property of the object at `l`. -/
def getPropP (s : State) (l : Loc) (k : JSString) : Option Value :=
  (findPropertyP s l k).map fun | some p => p.value | none => .undefined

/-- The property key a primitive converts to (ToPropertyKey). -/
def propertyKeyP : Value → Option JSString
  | .object _ => none
  | v => some (primitiveToString v)

/-- The value of a property reference with an object base (`getMember`). -/
def getMemberP (s : State) (base key : Value) : Option Value :=
  match base with
  | .object l => (propertyKeyP key).bind (getPropP s l)
  | _ => none

/-- The array object that represents an array of Numbers: dense elements, the given prototype, no
other own properties, extensible. -/
def numberArray (proto : Loc) (xs : Array Number) : Obj :=
  { kind := .array (xs.map fun x => some (.number x)), proto := some proto }

/-- The object at `l` is an array with exactly the Numbers `xs` as its elements, dense, with the
realm's array prototype. -/
def DenseNumbers (s : State) (l : Loc) (xs : Array Number) : Prop :=
  s.obj? l = some (numberArray s.intrinsics.arrayPrototype xs)

section

variable {s : State} {l : Loc} {k : JSString}

theorem findPropertyP_eq :
    findPropertyP s l k = match s.obj? l with
      | none => none
      | some o =>
        match o.ownProperty? k with
        | some p => some (some p)
        | none =>
          if o.unmodelled.contains k then none else
          match o.proto with
          | none => some none
          | some p => if p < l then findPropertyP s p k else none := by
  rw [findPropertyP]

theorem run_getObj {o : Obj} (h : s.obj? l = some o) : run (getObj l) s = (.ok o, s) := by
  simp [getObj, run_bind, h]

theorem lt_of_findPropertyP {r} (h : findPropertyP s l k = some r) : l < s.objs.size := by
  rw [findPropertyP_eq] at h
  split at h
  · cases h
  · exact lt_of_obj? (by assumption)

theorem run_findProperty {r : Option Property} (h : findPropertyP s l k = some r) :
    run (findProperty? l k) s = (.ok r, s) := by
  rw [findProperty?, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine run_bind_forIn_walk (rank := id) (P := fun cur => findPropertyP s cur k = some r)
    (res := r) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    rw [findPropertyP_eq] at hp
    split at hp
    · cases hp
    · rename_i o ho
      simp only [run_bind, run_getObj ho]
      split at hp
      · rename_i p hp'
        cases hp
        left
        simp [hp']
      · rename_i hp'
        split at hp
        · cases hp
        · rename_i hu
          have hu' : k ∉ o.unmodelled := by simpa using hu
          split at hp
          · rename_i hpr
            cases hp
            left
            simp [hp', hu', hpr]
          · rename_i p hpr
            split at hp
            · rename_i hlt
              right
              refine ⟨p, hlt, hp, ?_⟩
              simp [hp', hu', hpr]
            · cases hp
  · intro c; rfl
  · have := lt_of_findPropertyP h
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

theorem run_getProp {v : Value} (h : getPropP s l k = some v) :
    run (getProp l k) s = (.ok v, s) := by
  simp only [getPropP, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  simp only [getProp, run_bind, run_findProperty hr]
  cases r <;> rfl

theorem run_toPropertyKey {call : CallFn} {v : Value} {key : JSString}
    (h : propertyKeyP v = some key) : run (toPropertyKey call v) s = (.ok key, s) := by
  cases v <;> simp_all [propertyKeyP, toPropertyKey, toPrimitive]

theorem run_getMember {call : CallFn} {base key v : Value} (h : getMemberP s base key = some v) :
    run (getMember call base key) s = (.ok v, s) := by
  cases base <;> simp only [getMemberP, reduceCtorEq] at h
  rename_i l
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, hv⟩ := h
  simp [getMember, run_bind, run_toPropertyKey hk, getV, run_getProp hv]

theorem run_allocObj (o : Obj) :
    run (allocObj o) s = (.ok s.objs.size, { s with objs := s.objs.push o }) := by
  simp [allocObj, run_bind, run_map]

theorem run_allocArray (vals : List Value) :
    run (allocArray vals) s = (.ok s.objs.size,
      { s with objs := s.objs.push ({ kind := .array (vals.map some).toArray,
                                      proto := some s.intrinsics.arrayPrototype } : Obj) }) := by
  simp [allocArray, intrinsics, run_bind, run_allocObj]

theorem run_isCallable_closure {o : Obj} {c : Closure} (h : s.obj? l = some o)
    (hk : o.kind = .closure c) : run (isCallable (.object l)) s = (.ok true, s) := by
  simp [isCallable, run_bind, run_getObj h, hk]

theorem run_isCallable_builtin {o : Obj} {name : String} (h : s.obj? l = some o)
    (hk : o.kind = .builtin name) : run (isCallable (.object l)) s = (.ok true, s) := by
  simp [isCallable, run_bind, run_getObj h, hk]

end

/-! ## Arrays -/

section arrays

variable {s : State} {l : Loc}

theorem numberArray_kind (p : Loc) (xs : Array Number) :
    (numberArray p xs).kind = .array (xs.map fun x => some (.number x)) := rfl

/-- The own property an array index key finds on a dense array. -/
theorem ownProperty?_array_index {o : Obj} {elems : Array (Option Value)} {i : Nat} {v : Value}
    (hk : o.kind = .array elems) (hi : i < 2^32 - 1) (hv : elems[i]? = some (some v)) :
    o.ownProperty? (JSString.ofNat i) = some { value := v } := by
  simp [Obj.ownProperty?, hk, JSString.isArrayIndex?_ofNat i hi, hv]

theorem ownProperty?_array_index_none {o : Obj} {elems : Array (Option Value)} {i : Nat}
    (hk : o.kind = .array elems) (hi : i < 2^32 - 1) (hv : elems.size ≤ i) :
    o.ownProperty? (JSString.ofNat i) = none := by
  simp [Obj.ownProperty?, hk, JSString.isArrayIndex?_ofNat i hi, hv]

theorem ownProperty?_array_length {o : Obj} {elems : Array (Option Value)}
    (hk : o.kind = .array elems) :
    o.ownProperty? lengthKey =
      some { value := .number (.ofNat elems.size), enumerable := false, configurable := false } := by
  simp only [Obj.ownProperty?, hk]
  rw [show lengthKey.isArrayIndex? = none by decide]
  simp

/-- An own property that is not an array index or `length` is an ordinary property of an array. -/
theorem ownProperty?_array_other {o : Obj} {elems : Array (Option Value)} {k : JSString}
    (hk : o.kind = .array elems) (hi : k.isArrayIndex? = none) (hl : k ≠ lengthKey) :
    o.ownProperty? k = o.props.lookup k := by
  simp [Obj.ownProperty?, hk, hi, hl]

/-- Writing an array element: [[DefineOwnProperty]] of a default data property at an index of an
array that has it or is extensible. -/
theorem run_defineOwnProperty_index {o : Obj} {elems : Array (Option Value)} {i : Nat}
    {d : Descriptor} (ho : s.obj? l = some o) (hk : o.kind = .array elems) (hi : i < 2^32 - 1)
    (hd : ∀ p, d = .full p → p.writable && p.enumerable && p.configurable)
    (hext : i < elems.size ∨ o.extensible) :
    run (defineOwnProperty l (JSString.ofNat i) d) s =
      (.ok true,
        { s with objs := s.objs.set! l ({ o with kind := .array (setElem elems i d.value!) } : Obj) }) := by
  have hn : ¬ (elems.size ≤ i ∧ o.extensible = false) := by
    rintro ⟨h1, h2⟩; rcases hext with h | h
    · omega
    · rw [h2] at h; cases h
  cases d with
  | value v =>
    simp [defineOwnProperty, run_bind, run_getObj ho, hk, JSString.isArrayIndex?_ofNat i hi, setObj,
      hn, run_map]
  | full p =>
    have := hd p rfl
    simp only [Bool.and_eq_true] at this
    simp [defineOwnProperty, run_bind, run_getObj ho, hk, JSString.isArrayIndex?_ofNat i hi, setObj,
      this, hn, run_map]

/-- Setting an array's `length` to its own length changes nothing. -/
theorem run_defineOwnProperty_length_same {o : Obj} {elems : Array (Option Value)}
    (ho : s.obj? l = some o) (hk : o.kind = .array elems) (hs : elems.size < 2^32) :
    run (defineOwnProperty l lengthKey (.value (.number (.ofNat elems.size)))) s = (.ok true, s) := by
  have hlen : lengthKey.isArrayIndex? = none := by decide
  have hu := Number.toUint32Nat_ofNat hs
  have he := Number.equal_ofNat (a := elems.size) (b := elems.size) (by omega) (by omega)
  have hset : s.objs.setIfInBounds l ({ o with kind := .array elems } : Obj) = s.objs := by
    have hl := lt_of_obj? ho
    simp only [State.obj?] at ho
    have : ({ o with kind := .array elems } : Obj) = o := by cases o; simp_all
    rw [this]
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_setIfInBounds]
    split
    · subst_vars; exact ho.symm
    · rfl
  simp [defineOwnProperty, run_bind, run_getObj ho, hk, hlen, arraySetLength, hu, he,
    Descriptor.value!, setObj, hset, run_map]

end arrays

end JS.Logic
