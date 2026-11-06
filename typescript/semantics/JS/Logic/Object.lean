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

/-- [[Get]] of a property of the object at `l` that is a data property or absent; reading an
accessor property runs code and is not covered. -/
def getPropP (s : State) (l : Loc) (k : JSString) : Option Value :=
  (findPropertyP s l k).bind fun
    | some (.data v ..) => some v
    | some (.accessor ..) => none
    | none => some .undefined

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

theorem run_objGet {call : CallFn} {receiver v : Value} (h : getPropP s l k = some v) :
    run (objGet call l k receiver) s = (.ok v, s) := by
  simp only [getPropP, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, hv⟩ := h
  simp only [objGet, run_bind, run_findProperty hr]
  rcases r with _ | p
  · cases hv; rfl
  · cases p <;> cases hv; rfl

theorem run_getProp {call : CallFn} {v : Value} (h : getPropP s l k = some v) :
    run (getProp call l k) s = (.ok v, s) := run_objGet h

theorem run_toPropertyKey {call : CallFn} {v : Value} {key : JSString}
    (h : propertyKeyP v = some key) : run (toPropertyKey call v) s = (.ok key, s) := by
  cases v <;> simp_all [propertyKeyP, toPropertyKey, toPrimitive]

theorem run_getMember {call : CallFn} {base key v : Value} (h : getMemberP s base key = some v) :
    run (getMember call base key) s = (.ok v, s) := by
  cases base <;> simp only [getMemberP, reduceCtorEq] at h
  rename_i l
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, hv⟩ := h
  simp [getMember, run_bind, run_toPropertyKey hk, getV, getPropOf, run_objGet hv]

/-- GetValue of a property reference with an object base and itself as [[ThisValue]]. -/
theorem run_getPropOf {call : CallFn} {l : Loc} {k : JSString} {v : Value}
    (h : getPropP s l k = some v) : run (getPropOf call (.object l) k (.object l)) s = (.ok v, s) := by
  simp [getPropOf, run_objGet h]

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
    o.ownProperty? (JSString.ofNat i) = some (.data v) := by
  simp [Obj.ownProperty?, hk, JSString.isArrayIndex?_ofNat i hi, hv]

theorem ownProperty?_array_index_none {o : Obj} {elems : Array (Option Value)} {i : Nat}
    (hk : o.kind = .array elems) (hi : i < 2^32 - 1) (hv : elems[i]?.join = none) :
    o.ownProperty? (JSString.ofNat i) = none := by
  simp only [Obj.ownProperty?, hk, JSString.isArrayIndex?_ofNat i hi]
  rcases h : elems[i]? with _ | (_ | v) <;> simp_all

theorem ownProperty?_array_length {o : Obj} {elems : Array (Option Value)}
    (hk : o.kind = .array elems) :
    o.ownProperty? lengthKey =
      some (.data (.number (.ofNat elems.size)) (enumerable := false) (configurable := false)) := by
  simp only [Obj.ownProperty?, hk]
  rw [show lengthKey.isArrayIndex? = none by decide]
  simp

/-- An own property that is not an array index or `length` is an ordinary property of an array. -/
theorem ownProperty?_array_other {o : Obj} {elems : Array (Option Value)} {k : JSString}
    (hk : o.kind = .array elems) (hi : k.isArrayIndex? = none) (hl : k ≠ lengthKey) :
    o.ownProperty? k = o.props.lookup k := by
  simp [Obj.ownProperty?, hk, hi, hl]

theorem ofNat_ne_lengthKey {i : Nat} (hi : i < 2^32 - 1) : JSString.ofNat i ≠ lengthKey := by
  intro h
  have := JSString.isArrayIndex?_ofNat i hi
  rw [h, show lengthKey.isArrayIndex? = none by decide] at this
  cases this

/-- CreateDataProperty of an absent array element of an extensible array. -/
theorem run_createDataProperty_index {o : Obj} {elems : Array (Option Value)} {i : Nat}
    {v : Value} (ho : s.obj? l = some o) (hk : o.kind = .array elems) (hi : i < 2^32 - 1)
    (habs : elems[i]?.join = none) (hext : o.extensible = true) :
    run (createDataProperty l (JSString.ofNat i) v) s =
      (.ok true,
        { s with objs := s.objs.set! l ({ o with kind := .array (setElem elems i v) } : Obj) }) := by
  have hown := ownProperty?_array_index_none hk hi habs
  simp [createDataProperty, defineOwnProperty, run_bind, run_getObj ho, hk,
    ofNat_ne_lengthKey hi, JSString.isArrayIndex?_ofNat i hi, hown, validateAndApply, hext,
    Descriptor.ofValue, Property.toDescriptor, Descriptor.isAccessor, setObj, run_map]

/-- [[Set]] of an index beyond the end of an extensible array whose prototype chain has no such
property appends the element. -/
theorem run_objSet_append {call : CallFn} {o : Obj} {elems : Array (Option Value)} {v : Value}
    (ho : s.obj? l = some o) (hk : o.kind = .array elems) (hi : elems.size < 2^32 - 1)
    (hext : o.extensible = true) (hf : findPropertyP s l (JSString.ofNat elems.size) = some none) :
    run (objSet call l (JSString.ofNat elems.size) v (.object l)) s =
      (.ok true,
        { s with objs := s.objs.set! l ({ o with kind := .array (setElem elems elems.size v) } : Obj) }) := by
  have hown := ownProperty?_array_index_none (i := elems.size) hk hi (by simp)
  have hc := run_createDataProperty_index (v := v) ho hk hi (by simp) hext
  simp [objSet, setWithOwnDescriptor, run_bind, run_findProperty hf, getOwnProperty?,
    run_getObj ho, hown, hc]

/-- [[Set]] of an array's `length` to its own length changes nothing. -/
theorem run_objSet_length_same {call : CallFn} {o : Obj} {elems : Array (Option Value)}
    (ho : s.obj? l = some o) (hk : o.kind = .array elems) (hs : elems.size < 2^32) :
    run (objSet call l lengthKey (.number (.ofNat elems.size)) (.object l)) s = (.ok true, s) := by
  have hlen : lengthKey.isArrayIndex? = none := by decide
  have hu := Number.toUint32Nat_ofNat hs
  have he := Number.equal_ofNat (a := elems.size) (b := elems.size) (by omega) (by omega)
  have hown := ownProperty?_array_length hk
  have hf : findPropertyP s l lengthKey = some (some (.data (.number (.ofNat elems.size))
      (enumerable := false) (configurable := false))) := by
    rw [findPropertyP_eq, ho]; simp [hown]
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
  simp [objSet, setWithOwnDescriptor, run_bind, run_findProperty hf, getOwnProperty?,
    run_getObj ho, hown, defineOwnProperty, hk, arraySetLength, hu, he, validateAndApply,
    Descriptor.isAccessor, Descriptor.isData, setObj, hset, run_map, Id.run]

end arrays

end JS.Logic
