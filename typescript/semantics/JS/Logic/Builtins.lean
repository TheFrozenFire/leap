import JS.Logic.Stmt

/-!
# Certified built-ins

Specifications of the built-ins whose behavior the logic certifies, on dense arrays of Numbers in
a `World`: `Array.prototype.push` with one argument, `Array.prototype.slice` with one or two
safe natural arguments, and `Math.floor`. Each is a run equation, valid for every call operation,
and a rule for a method call that reaches it through the realm's `Array.prototype` or `Math`.
-/

namespace JS.Logic

open JSString (ofString)
open Builtins.Array Builtins.Object

section chain

variable {s : State} {l : Loc} {xs : Array Number}

theorem DenseNumbers.arrayVals (h : DenseNumbers s l xs) (hs : xs.size ≤ 2^32 - 1) :
    ArrayVals s l (xs.map .number) :=
  ⟨_, h, by simp [numberArray, Array.map_map, Function.comp_def], by simpa using hs⟩

theorem DenseNumbers.proto_lt (hw : World s) (h : DenseNumbers s l xs) :
    s.intrinsics.arrayPrototype < l :=
  hw.proto_lt h rfl

/-- An array has at most 2^32 − 1 elements in a world. -/
theorem DenseNumbers.size_le (hw : World s) (h : DenseNumbers s l xs) : xs.size ≤ 2^32 - 1 := by
  have := (hw.cells.objs l _ h).kind
  simpa [numberArray, KindWF] using this.1

/-- An array index key is found on neither `Array.prototype` nor `Object.prototype`. -/
theorem findPropertyP_arrayPrototype_index (hw : World s) {i : Nat} (hi : i < 2^32 - 1) :
    findPropertyP s s.intrinsics.arrayPrototype (JSString.ofNat i) = some none := by
  obtain ⟨ao, hao, hap, hai, _⟩ := hw.realm.arrayPrototype
  obtain ⟨oo, hoo, hop, hoi⟩ := hw.realm.objectPrototype
  have hlt := hw.proto_lt hao hap
  have h1 := hai i hi
  have h2 := hoi i hi
  rw [findPropertyP_eq, hao]
  simp only [h1.1, h1.2, Bool.false_eq_true, ↓reduceIte, hap, hlt]
  have h2' : JSString.ofNat i ∉ oo.unmodelled := by simpa using h2.2
  rw [findPropertyP_eq, hoo]
  simp [h2.1, h2', hop]

/-- Appending to an array: no property at the next index along its prototype chain. -/
theorem findPropertyP_dense_end (hw : World s) (h : DenseNumbers s l xs)
    (hs : xs.size < 2^32 - 1) :
    findPropertyP s l (JSString.ofNat xs.size) = some none := by
  have hown := ownProperty?_array_index_none (o := numberArray s.intrinsics.arrayPrototype xs)
    (i := xs.size) (numberArray_kind _ _) hs (by simp)
  rw [findPropertyP_eq, h]
  simp only [hown]
  simp [numberArray, h.proto_lt hw, findPropertyP_arrayPrototype_index hw hs]

/-- A method of `Array.prototype` that is neither an index nor `length`, read from a dense array. -/
theorem getPropP_arrayMethod (hw : World s) (h : DenseNumbers s l xs) {key name : String}
    (hkey : (ofString key).isArrayIndex? = none) (hlen : ofString key ≠ lengthKey)
    (hm : ∀ o, s.obj? s.intrinsics.arrayPrototype = some o → HasBuiltinMethod s o key name) :
    ∃ f fo, getPropP s l (ofString key) = some (.object f) ∧ s.obj? f = some fo ∧
      fo.kind = .builtin name := by
  obtain ⟨ao, hao, _⟩ := hw.realm.arrayPrototype
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := hm ao hao
  refine ⟨f, fo, ?_, hf, hk⟩
  have hown := ownProperty?_array_other (o := numberArray s.intrinsics.arrayPrototype xs)
    (numberArray_kind _ _) hkey hlen
  rw [getPropP, findPropertyP_eq, h]
  simp only [hown]
  simp [numberArray, h.proto_lt hw]
  rw [findPropertyP_eq, hao]
  simp [hp]

end chain

/-! ## Conversions -/

theorem rat_floor_natCast (n : Nat) : Rat.floor (n : Rat) = n := by
  rw [← Rat.intCast_natCast, Rat.floor_intCast]

section conversions

variable {s : State} {call : CallFn}

theorem run_toLength_ofNat {n : Nat} (h : n ≤ 2^53 - 1) :
    run (toLength call (.number (.ofNat n))) s = (.ok n, s) := by
  have hb : n ≤ 2^53 := by omega
  simp only [toLength, toNumber, Number.toIntegerOrInfinity_ofNat hb, Number.isNegative_ofNat hb,
    Number.isZero_ofNat hb, Number.isFinite_ofNat hb, Number.toRat?_ofNat hb, run_bind, run_pure]
  by_cases hn : n = 0
  · subst hn; rfl
  · simp [hn, rat_floor_natCast]
    omega

theorem run_lengthOfArrayLike {l : Loc} {xs : Array Number} (h : DenseNumbers s l xs)
    (hs : xs.size ≤ 2^32 - 1) : run (lengthOfArrayLike call l) s = (.ok xs.size, s) := by
  have hown := ownProperty?_array_length (o := numberArray s.intrinsics.arrayPrototype xs)
    (numberArray_kind _ _)
  have hg : getPropP s l lengthKey = some (.number (.ofNat xs.size)) := by
    rw [getPropP, findPropertyP_eq, h]; simp [hown]
  simp [lengthOfArrayLike, run_bind, run_getProp hg, run_toLength_ofNat (show xs.size ≤ 2^53 - 1 by omega)]

theorem run_relativeIndex_ofNat {a len : Nat} (ha : a ≤ 2^53) :
    run (relativeIndex call (.number (.ofNat a)) len) s = (.ok (min a len), s) := by
  simp only [relativeIndex, integer, toNumber, Number.toIntegerOrInfinity_ofNat ha,
    Number.isZero_ofNat ha, Number.isFinite_ofNat ha, Number.toRat?_ofNat ha, run_bind, run_pure]
  by_cases h0 : a = 0
  · subst h0; simp
  · have h1 : max (-(len : Int)) (min (len : Int) (a : Int)) = ((min a len : Nat) : Int) := by omega
    simp [h0, rat_floor_natCast, h1]
    omega

end conversions

/-! ## `Array.prototype.push` -/

section push

variable {s : State} {l : Loc} {xs : Array Number} {call : CallFn}

theorem numberArray_push (p : Loc) (x : Number) :
    ({ numberArray p xs with kind := .array (setElem (xs.map fun x => some (.number x)) xs.size (.number x)) } : Obj) =
      numberArray p (xs.push x) := by
  simp [numberArray, setElem, Array.map_push]

/-- `a.push(x)` on a dense array of Numbers appends `x` and returns the new length. -/
theorem run_push (hw : World s) (h : DenseNumbers s l xs) {x : Number}
    (hs : xs.size < 2^32 - 1) :
    run (push call (.object l) [.number x]) s =
      (.ok (.number (.ofNat (xs.size + 1))),
        { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) }) := by
  have hs' : xs.size ≤ 2^32 - 1 := by omega
  have hl := lt_of_obj? h
  have h1 : run (objSet call l (JSString.ofNat xs.size) (.number x) (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) }) := by
    have := run_objSet_append (call := call) (v := .number x) h (numberArray_kind _ _)
      (by simpa using hs) rfl (by simpa using findPropertyP_dense_end hw h hs)
    simpa [numberArray_push] using this
  have h2 : run (objSet call l lengthKey (.number (.ofNat (xs.size + 1))) (.object l))
      { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) } =
      (.ok true, { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) }) := by
    have := run_objSet_length_same (call := call)
      (s := { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) })
      (l := l) (o := numberArray s.intrinsics.arrayPrototype (xs.push x))
      (by simp [hl]) (numberArray_kind _ _) (by simp; omega)
    simpa using this
  simp only [Array.set!_eq_setIfInBounds] at h1 h2 ⊢
  simp [push, toObject, run_bind, run_lengthOfArrayLike (call := call) h hs',
    show ¬ (xs.size + 1 > 9007199254740991) by omega, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, putIndex, Builtins.Object.set, h1, setLength, h2, num, arg]

end push

/-! ## `Array.prototype.slice` -/

/-- A `for` loop over consecutive numbers whose body yields, moving through given states. -/
theorem run_forIn_range' (body : Nat → PUnit → M (ForInStep PUnit)) :
    ∀ (m a : Nat) (st : Nat → State),
      (∀ i, i < m → run (body (a + i) ⟨⟩) (st i) = (.ok (.yield ⟨⟩), st (i + 1))) →
      run (forIn (List.range' a m) ⟨⟩ body) (st 0) = (.ok ⟨⟩, st m) := by
  intro m
  induction m with
  | zero => intro a st _; rfl
  | succ m ih =>
    intro a st h
    rw [List.range'_succ, List.forIn_cons, run_bind, show a = a + 0 by rfl, h 0 (by omega)]
    exact ih (a + 1) (fun i => st (i + 1)) (fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega]; exact h (i + 1) (by omega))

section slice

variable {s : State} {l : Loc} {xs : Array Number} {call : CallFn}

/-- The array `slice` builds, with its first `i` elements copied. -/
def sliceArray (proto : Loc) (xs : Array Number) (start count i : Nat) : Obj :=
  { kind := .array ((xs.extract start (start + i)).map (fun x => some (.number x)) ++
      Array.replicate (count - i) none),
    proto := some proto }

theorem sliceArray_step {proto : Loc} {start count i : Nat} (hi : i < count)
    (hn : start + count ≤ xs.size) :
    ({ sliceArray proto xs start count i with
        kind := .array (setElem ((xs.extract start (start + i)).map (fun x => some (.number x)) ++
          Array.replicate (count - i) none) i (.number xs[start + i]!)) } : Obj) =
      sliceArray proto xs start count (i + 1) := by
  simp only [sliceArray, Obj.mk.injEq, and_true, ObjKind.array.injEq, setElem]
  have hsz : i < ((xs.extract start (start + i)).map (fun x => some (Value.number x)) ++
      Array.replicate (count - i) none).size := by simp; omega
  simp only [hsz, ↓reduceIte]
  apply Array.ext_getElem?
  intro j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hsz, ↓reduceIte]
  simp only [Array.getElem?_append, Array.size_map, Array.size_extract, Array.getElem?_map,
    Array.getElem?_extract, Array.getElem?_replicate]
  by_cases hji : i = j
  · subst hji
    simp [show i < min (start + (i + 1)) xs.size - start by omega, show start + i < xs.size by omega]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < i
    · simp [show min (start + i) xs.size - start = i by omega, hj,
        show j < min (start + (i + 1)) xs.size - start by omega]
    · simp [show min (start + i) xs.size - start = i by omega, hj,
        show min (start + (i + 1)) xs.size - start = i + 1 by omega]
      by_cases hj' : j < i + 1
      · omega
      · simp only [hj', ↓reduceIte]
        by_cases hc : j - i < count - i
        · simp [hc, show j - (i + 1) < count - (i + 1) by omega]
        · simp [hc, show ¬ j - (i + 1) < count - (i + 1) by omega]

theorem run_speciesCreate (hw : World s) (h : DenseNumbers s l xs) {count : Nat}
    (hc : count ≤ 2^32 - 1) :
    run (speciesCreate call l count) s = (.ok s.objs.size,
      { s with objs := s.objs.push (sliceArray s.intrinsics.arrayPrototype xs 0 count 0) }) := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := getPropP_arrayMethod (key := "constructor") (name := "Array") hw h
    (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, _, _, hctor⟩ := hw.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hctor)
  simp [speciesCreate, isArrayValue, isArrayConstructor, run_bind, run_getObj h, numberArray,
    run_getProp (call := call) hf, run_getObj hfo, hk, arrayCreate, arrayCreateWith, intrinsics,
    show ¬ count > 4294967295 by omega, run_allocObj, sliceArray]

/-- `a.slice(start, stop)` on a dense array of Numbers allocates a dense array with the elements
from `start` to `stop`, each clamped to the length; `stop` is the length when absent. -/
theorem run_slice (hw : World s) (h : DenseNumbers s l xs) {args : List Value} {a stop : Nat}
    (ha : arg args 0 = .number (.ofNat a)) (ha' : a ≤ 2^53)
    (hstop : (arg args 1 = .undefined ∧ stop = xs.size) ∨
      ∃ b, arg args 1 = .number (.ofNat b) ∧ b ≤ 2^53 ∧ stop = min b xs.size) :
    run (slice call (.object l) args) s = (.ok (.object s.objs.size),
      { s with objs := s.objs.push (numberArray s.intrinsics.arrayPrototype (xs.extract (min a xs.size) stop)) }) := by
  have hn := h.size_le hw
  have hav := h.arrayVals hn
  have hl := lt_of_obj? h
  have hstop' : stop ≤ xs.size := by rcases hstop with ⟨_, rfl⟩ | ⟨b, _, _, rfl⟩ <;> omega
  generalize hstart : min a xs.size = start
  have hst : start ≤ xs.size := by omega
  let st : Nat → State := fun i =>
    { s with objs := s.objs.push (sliceArray s.intrinsics.arrayPrototype xs start (stop - start) i) }
  have hloop : ∀ i, i < stop - start → run ((fun i (_ : PUnit.{1}) => do
      if ← hasIndex l (start + i) then createIndex s.objs.size i (← getIndex call l (start + i))
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → M (ForInStep PUnit)) (0 + i) ⟨⟩) (st i) =
      (.ok (.yield ⟨⟩), st (i + 1)) := by
    intro i hi
    have hlt : start + i < xs.size := by omega
    have hav' : ArrayVals (st i) l (xs.map .number) := by
      obtain ⟨o, ho, hk, hs⟩ := hav
      exact ⟨o, by simp [st, Nat.ne_of_lt hl, ho], hk, hs⟩
    have hget := getPropP_index hav' (i := start + i) (by simpa using hlt)
    have hfind : findPropertyP (st i) l (JSString.ofNat (start + i)) =
        some (some (.data (.number xs[start + i]))) := by
      obtain ⟨o, ho, hk, hs⟩ := hav'
      rw [findPropertyP_eq, ho]
      simp [ownProperty?_array_index (i := start + i) (v := .number xs[start + i]) hk (by omega)
        (by simp [hlt])]
    have hN : (st i).obj? s.objs.size = some (sliceArray s.intrinsics.arrayPrototype xs start (stop - start) i) := by
      simp [st]
    have hhole : ((xs.extract start (start + i)).map (fun x => some (Value.number x)) ++
        Array.replicate (stop - start - i) none)[i]?.join = none := by
      have h1 : min (start + i) xs.size - start = i := by omega
      simp [h1, show 0 < stop - start - i by omega]
    have hc := run_createDataProperty_index (v := .number xs[start + i]) hN rfl (i := i) (by omega)
      hhole rfl
    simp only [Nat.zero_add, run_bind, hasIndex, hasProperty, run_findProperty hfind, run_pure,
      Option.isSome_some, ↓reduceIte, getIndex, run_getProp hget, createIndex,
      createDataPropertyOrThrow]
    simp only [Array.getElem_map, hc, ↓reduceIte, run_pure]
    have hstep := sliceArray_step (proto := s.intrinsics.arrayPrototype) (xs := xs) (start := start)
      (count := stop - start) (i := i) hi (by omega)
    rw [show xs[start + i]! = xs[start + i] by simp [hlt]] at hstep
    simp only [sliceArray] at hstep ⊢
    rw [hstep]
    simp [st, sliceArray, Array.set!_eq_setIfInBounds, push_setIfInBounds]
  have hcount : stop - start ≤ 2^32 - 1 := by omega
  have hsp : run (speciesCreate call l (stop - start)) s = (.ok s.objs.size, st 0) := by
    rw [run_speciesCreate hw h hcount]
    simp [st, sliceArray, Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
  have hend : run (objSet call s.objs.size lengthKey (.number (.ofNat (stop - start)))
      (.object s.objs.size)) (st (stop - start)) = (.ok true, st (stop - start)) := by
    have := run_objSet_length_same (call := call) (s := st (stop - start)) (l := s.objs.size)
      (o := sliceArray s.intrinsics.arrayPrototype xs start (stop - start) (stop - start))
      (by simp [st]) rfl (by simp; omega)
    have hsz : min (start + (stop - start)) xs.size - start = stop - start := by omega
    simpa [hsz] using this
  have hfinal :
      st (stop - start) = { s with objs := s.objs.push (numberArray s.intrinsics.arrayPrototype (xs.extract start stop)) } := by
    simp only [st, sliceArray, numberArray, Nat.sub_self, Array.replicate_zero, Array.append_empty]
    by_cases hss : start ≤ stop
    · rw [Nat.add_sub_cancel' hss]
    · simp [show stop - start = 0 by omega, Array.extract_empty_of_stop_le_start (Nat.le_refl _),
        Array.extract_empty_of_stop_le_start (show stop ≤ start by omega)]
  have hrun :
      run (do
        let a ← speciesCreate call l (stop - start)
        forIn [:stop - start] PUnit.unit (fun i (_ : PUnit.{1}) => do
          if ← hasIndex l (start + i) then createIndex a i (← getIndex call l (start + i))
          pure (ForInStep.yield PUnit.unit))
        setLength call a (stop - start)
        pure (Value.object a)) s = (.ok (.object s.objs.size), st (stop - start)) := by
    rw [run_bind_ok hsp, Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [run_bind_ok (run_forIn_range' _ (stop - start) 0 st hloop)]
    simp [setLength, Builtins.Object.set, run_bind, hend]
  rw [← hfinal]
  rcases hstop with ⟨h1, rfl⟩ | ⟨b, h1, hb, rfl⟩
  · simp only [slice, toObject, run_bind, run_pure, run_lengthOfArrayLike (call := call) h hn, ha,
      run_relativeIndex_ofNat ha', hstart, h1]
    simpa using hrun
  · simp only [slice, toObject, run_bind, run_pure, run_lengthOfArrayLike (call := call) h hn, ha,
      run_relativeIndex_ofNat ha', hstart, h1]
    simp only [show (Value.number (Number.ofNat b) == Value.undefined) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, run_bind, run_relativeIndex_ofNat (call := call) hb]
    simpa [run_bind, run_map] using hrun

end slice

/-! ## `Math.floor` -/

theorem run_floor {s : State} {call : CallFn} {thisV : Value} {x : Number} {rest : List Value} :
    run (Builtins.Math.exactUnary "floor" call thisV (.number x :: rest)) s =
      (.ok (.number x.floor), s) := by
  simp [Builtins.Math.exactUnary, toNumber, arg, run_bind]

/-- The global `Math` object of a world and its `floor` method. -/
theorem World.mathFloor {s : State} (hw : World s) :
    ∃ g b m f fo, s.env? s.globalEnv = some g ∧ g.vars.lookup "Math" = some b ∧
      b.value = some (.object m) ∧ getPropP s m (ofString "floor") = some (.object f) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin "Math.floor" := by
  obtain ⟨g, b, m, mo, hg, hb, hbv, hm, f, w, e, c, fo, hp, hf, hk⟩ := hw.realm.math
  refine ⟨g, b, m, f, fo, hg, hb, hbv, ?_, hf, hk⟩
  rw [getPropP, findPropertyP_eq, hm]
  simp [hp]

/-! ## Method calls -/

section methods

variable {s : State} {env : EnvLoc} {Q : Post Value}

theorem findBuiltin_push :
    ∃ b, findBuiltin "Array.prototype.push" = some b ∧ b.call = Builtins.Array.push := ⟨_, rfl, rfl⟩

theorem findBuiltin_slice :
    ∃ b, findBuiltin "Array.prototype.slice" = some b ∧ b.call = Builtins.Array.slice := ⟨_, rfl, rfl⟩

theorem findBuiltin_floor :
    ∃ b, findBuiltin "Math.floor" = some b ∧ b.call = Builtins.Math.exactUnary "floor" := ⟨_, rfl, rfl⟩

/-- `a.push(x)` on a dense array of Numbers. -/
theorem evalExpr_call_push (hw : World s) {obj argE : Expr} {l : Loc} {xs : Array Number}
    {x : Number} (hobj : evalPure s env obj = some (.object l)) (ha : DenseNumbers s l xs)
    (harg : evalPure s env argE = some (.number x)) (hs : xs.size < 2^32 - 1)
    (hq : Q.ok (.number (.ofNat (xs.size + 1)))
      { s with objs := s.objs.set! l (numberArray s.intrinsics.arrayPrototype (xs.push x)) }) :
    Total (evalExpr · env (.call (.member obj "push") [.expr argE])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := getPropP_arrayMethod (key := "push") (name := "Array.prototype.push")
    hw ha (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, hpush, _⟩ := hw.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hpush)
  obtain ⟨b, hb, hbc⟩ := findBuiltin_push
  refine evalExpr_call_member hobj hf (evalArgs_pure (vs := [.number x]) (by simp [evalPureArgs, harg]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk hb ?_⟩
  rw [hbc]
  exact Total.of_forall (fun _ => run_push hw ha hs) hq

/-- `a.slice(…)` on a dense array of Numbers, with safe natural arguments. -/
theorem evalExpr_call_slice (hw : World s) {obj : Expr} {args : List ArrayElem} {l : Loc}
    {xs : Array Number} {vs : List Value} {a stop : Nat}
    (hobj : evalPure s env obj = some (.object l)) (ha : DenseNumbers s l xs)
    (hargs : evalPureArgs s env args = some vs)
    (ha0 : arg vs 0 = .number (.ofNat a)) (ha' : a ≤ 2^53)
    (hstop : (arg vs 1 = .undefined ∧ stop = xs.size) ∨
      ∃ b, arg vs 1 = .number (.ofNat b) ∧ b ≤ 2^53 ∧ stop = min b xs.size)
    (hq : Q.ok (.object s.objs.size)
      { s with objs := s.objs.push (numberArray s.intrinsics.arrayPrototype (xs.extract (min a xs.size) stop)) }) :
    Total (evalExpr · env (.call (.member obj "slice") args)) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := getPropP_arrayMethod (key := "slice") (name := "Array.prototype.slice")
    hw ha (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, _, hslice, _⟩ := hw.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hslice)
  obtain ⟨b, hb, hbc⟩ := findBuiltin_slice
  refine evalExpr_call_member hobj hf (evalArgs_pure hargs ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk hb ?_⟩
  rw [hbc]
  exact Total.of_forall (fun _ => run_slice hw ha ha0 ha' hstop) hq

/-- `Math.floor(x)` for a Number `x`, `Math` being an object whose `floor` is the built-in. -/
theorem evalExpr_call_floor {obj argE : Expr} {m f : Loc} {fo : Obj} {x : Number}
    (hobj : evalPure s env obj = some (.object m))
    (hf : getPropP s m (ofString "floor") = some (.object f)) (hfo : s.obj? f = some fo)
    (hk : fo.kind = .builtin "Math.floor") (harg : evalPure s env argE = some (.number x))
    (hq : Q.ok (.number x.floor) s) :
    Total (evalExpr · env (.call (.member obj "floor") [.expr argE])) Q s := by
  obtain ⟨b, hb, hbc⟩ := findBuiltin_floor
  refine evalExpr_call_member hobj hf (evalArgs_pure (vs := [.number x]) (by simp [evalPureArgs, harg]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk hb ?_⟩
  rw [hbc]
  exact Total.of_forall (fun _ => run_floor) hq

end methods

end JS.Logic
