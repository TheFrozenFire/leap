module
public import Kernel.Model.Std
public import Kernel.Funs
meta import Kernel.Model.Std
meta import Kernel.Model.StdTypes
@[expose] public section
open Aeneas Aeneas.Std Result WP
open Kernel
set_option linter.dupNamespace false

namespace StdModel

/-- The JSON step used by the external adapter methods equals the generated Rust step. -/
theorem json_next_eq (self : json.Elements) :
    jsonNext self = json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next self := by
  simp [jsonNext, json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next, json.Value.at, bind_ok]


@[step]
theorem vec_push_spec {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x
    ⦃ result => result.val = v.val ++ [x] ∧ (alloc.vec.Vec.len result).val = v.val.length + 1 ⦄ := by
  apply spec_mono (alloc.vec.Vec.push_spec v x h)
  intro result hr
  simp [hr]

@[step]
theorem vec_index_spec {T : Type _} (v : alloc.vec.Vec T) (i : Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
    ⦃ value => value = v.val[i.val] ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact alloc.vec.Vec.index_usize_spec v i h

@[simp]
theorem vec_len_spec {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v

@[step]
theorem vec_truncate_spec {T : Type _} (A : Type _) (v : alloc.vec.Vec T) (n : Usize) :
    alloc.vec.Vec.truncate A v n
    ⦃ result => result.val = v.val.take n.val ∧
      (alloc.vec.Vec.len result).val = min n.val v.val.length ⦄ := by
  simp [alloc.vec.Vec.truncate, spec_ok]

@[step]
theorem vec_as_slice_spec {T : Type _} (A : Type _) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.as_slice A v ⦃ s => s.val = v.val ⦄ := by
  simp [alloc.vec.Vec.as_slice, alloc.vec.Vec.val, spec_ok]

@[step]
theorem vec_clear_spec {T : Type _} (A : Type _) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.clear A v ⦃ result => result.val = [] ⦄ := by
  simp [alloc.vec.Vec.clear, alloc.vec.Vec.new, spec_ok]

@[step]
theorem vec_pop_spec {T : Type _} (A : Type _) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.pop A v
    ⦃ item result => item = v.val.getLast? ∧ result.val = v.val.take (v.val.length - 1) ⦄ := by
  simp [alloc.vec.Vec.pop, spec_ok]

@[step]
theorem vec_split_off_spec {T A : Type _} (clone : core.clone.Clone A)
    (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.split_off clone v n
    ⦃ tail head => tail.val = v.val.drop n.val ∧ head.val = v.val.take n.val ⦄ := by
  simp [alloc.vec.Vec.split_off, h, spec_ok]

@[step]
theorem vec_append_spec {T : Type _} (A : Type _) (v w : alloc.vec.Vec T)
    (h : v.val.length + w.val.length ≤ Usize.max) :
    alloc.vec.Vec.append A v w
    ⦃ result source => result.val = v.val ++ w.val ∧ source.val = [] ⦄ := by
  simp [alloc.vec.Vec.append, h, alloc.vec.Vec.new, spec_ok]

@[step]
theorem slice_first_spec {T : Type _} (s : Slice T) :
    core.slice.Slice.first s ⦃ result => result = s.val.head? ⦄ := by
  simp [core.slice.Slice.first, spec_ok]

@[step]
theorem slice_last_spec {T : Type _} (s : Slice T) :
    core.slice.Slice.last s ⦃ result => result = s.val.getLast? ⦄ := by
  simp [core.slice.Slice.last, spec_ok]

@[step]
theorem slice_iter_spec {T : Type _} (s : Slice T) :
    core.slice.Slice.iter s ⦃ iter => iter.slice = s ∧ iter.i = 0 ⦄ := by
  simp [core.slice.Slice.iter, spec_ok]

@[step]
theorem slice_next_some_spec {T : Type _} (iter : core.slice.iter.Iter T)
    (h : iter.i < iter.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next iter
    ⦃ item rest => item = some iter.slice.val[iter.i] ∧
      rest.slice = iter.slice ∧ rest.i = iter.i + 1 ⦄ := by
  simp [core.slice.iter.IteratorSliceIter.next, h, spec_ok]
  exact Slice.getElem_Nat_eq iter.slice iter.i h

@[step]
theorem slice_next_none_spec {T : Type _} (iter : core.slice.iter.Iter T)
    (h : iter.slice.val.length ≤ iter.i) :
    core.slice.iter.IteratorSliceIter.next iter ⦃ item rest => item = none ∧ rest = iter ⦄ := by
  simp [core.slice.iter.IteratorSliceIter.next, show ¬iter.i < iter.slice.val.length from by omega, spec_ok]

@[step]
theorem slice_index_spec {T : Type _} (s : Slice T) (i : Usize)
    (h : i.val < s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexUsizeSlice T) s i
    ⦃ value => value = s.val[i.val] ⦄ := by
  change Slice.index_usize s i ⦃ value => value = s.val[i.val] ⦄
  exact Slice.index_usize_spec s i h

@[step]
theorem slice_get_spec {T : Type _} (s : Slice T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i
    ⦃ result => result = s.val[i.val]? ⦄ := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, spec_ok]

@[step]
theorem option_map_or_none_spec {T U F : Type _} (fn : core.ops.function.FnOnce F T U)
    (fallback : U) (f : F) :
    core.option.Option.map_or fn none fallback f ⦃ result => result = fallback ⦄ := by
  simp [core.option.Option.map_or, spec_ok]

@[simp]
theorem option_map_or_some {T U F : Type _} (fn : core.ops.function.FnOnce F T U)
    (value : T) (fallback : U) (f : F) :
    core.option.Option.map_or fn (some value) fallback f = fn.call_once f value := rfl

@[step]
theorem option_and_then_none_spec {T U F : Type _} (fn : core.ops.function.FnOnce F T (Option U))
    (f : F) :
    core.option.Option.and_then fn none f ⦃ result => result = none ⦄ := by
  simp [core.option.Option.and_then, spec_ok]

@[simp]
theorem option_and_then_some {T U F : Type _} (fn : core.ops.function.FnOnce F T (Option U))
    (value : T) (f : F) :
    core.option.Option.and_then fn (some value) f = fn.call_once f value := rfl

@[step]
theorem option_ok_or_else_some_spec {T E F : Type _} (fn : core.ops.function.FnOnce F Unit E)
    (value : T) (f : F) :
    core.option.Option.ok_or_else fn (some value) f ⦃ result => result = .Ok value ⦄ := by
  simp [core.option.Option.ok_or_else, spec_ok]

@[simp]
theorem option_ok_or_else_none {T E F : Type _} (fn : core.ops.function.FnOnce F Unit E) (f : F) :
    core.option.Option.ok_or_else (T := T) fn none f = (do
      let error ← fn.call_once f ()
      .ok (.Err error)) := rfl

@[step]
theorem result_map_err_spec {T E U F : Type _} (fn : core.ops.function.FnOnce F T U)
    (error : E) (f : F) :
    core.result.Result.map fn (.Err error) f ⦃ result => result = .Err error ⦄ := by
  simp [core.result.Result.map, spec_ok]

@[simp]
theorem result_map_ok {T E U F : Type _} (fn : core.ops.function.FnOnce F T U)
    (value : T) (f : F) :
    core.result.Result.map (E := E) fn (.Ok value) f = (do
      let result ← fn.call_once f value
      .ok (.Ok result)) := rfl

@[step]
theorem result_is_ok_and_err_spec {T E F : Type _} (fn : core.ops.function.FnOnce F T Bool)
    (error : E) (f : F) :
    core.result.Result.is_ok_and fn (.Err error) f ⦃ result => result = false ⦄ := by
  simp [core.result.Result.is_ok_and, spec_ok]

@[step]
theorem result_ok_spec {T E : Type _} (r : core.result.Result T E) :
    core.result.Result.ok r
    ⦃ result => match r with | .Ok value => result = some value | .Err _ => result = none ⦄ := by
  cases r <;> simp [core.result.Result.ok, spec_ok]

@[step]
theorem range_usize_next_spec (r : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r
    ⦃ item rest =>
      (if r.start.val < r.end.val then item = some r.start ∧ rest.start.val = r.start.val + 1
       else item = none ∧ rest.start = r.start) ∧ rest.end = r.end ⦄ :=
  core.iter.range.IteratorRange.next_Usize_spec r

@[step]
theorem str_len_spec (s : Str) :
    core.str.Str.len s ⦃ size => size.val = s.val.length ⦄ := by
  simp [core.str.Str.len, spec_ok]

end StdModel

namespace StdModel

/-- A predicate whose decision depends on how often it has been called. -/
private def secondCall : core.ops.function.FnMut Nat Nat Bool := {
  FnOnceInst := {call_once := fun n _ => .ok (n == 1)}
  call_mut := fun n _ => .ok (n == 1, n + 1)
}

private def testArray (xs : List Nat) : core.array.iter.IntoIter Nat 3#usize := ⟨xs⟩

#guard (do
  let (item, rest) ← filterNext (arrayIterator Nat 3#usize) secondCall ⟨testArray [10, 20, 30], 0⟩
  .ok (item, rest.predicate, rest.iter.remaining)).reducesTo (some 20, 2, [30])

#guard (do
  let (item, rest) ← find (arrayIterator Nat 3#usize) secondCall (testArray [10, 20, 30]) 0
  .ok (item, rest.remaining)).reducesTo (some 20, [30])

#guard (do
  let (item, rest) ← position (arrayIterator Nat 3#usize) secondCall (testArray [10, 20, 30]) 0
  .ok (item, rest.remaining)).reducesTo (some 1#usize, [30])

#guard (do
  let (found, rest) ← any (arrayIterator Nat 3#usize) secondCall (testArray [10, 20, 30]) 0
  .ok (found, rest.remaining)).reducesTo (true, [30])

#guard (do
  let (every, rest) ← all (arrayIterator Nat 3#usize) secondCall (testArray [10, 20, 30]) 0
  .ok (every, rest.remaining)).reducesTo (false, [20, 30])

/-- An iterator that can yield another element after `None`. -/
private def resumable : core.iter.traits.iterator.Iterator (List (Option Nat)) Nat := {
  next := fun xs => match xs with
    | [] => .ok (none, [])
    | x :: xs => .ok (x, xs)
}

#guard (do
  let (_, chain) ← chainNext resumable resumable ⟨some [some 1, none, some 2], [some 3, none, some 4]⟩
  let (second, chain) ← chainNext resumable resumable chain
  let (third, chain) ← chainNext resumable resumable chain
  let (fourth, _) ← chainNext resumable resumable chain
  .ok (second, third, fourth)).reducesTo (some 3, none, some 4)

/-- `PartialEq::ne` is an independently implemented trait method. -/
private def independentNe : core.cmp.PartialEq Nat Nat := {
  eq := fun _ _ => .ok true
  ne := fun _ _ => .ok true
}

#guard (Pair.Insts.CoreCmpPartialEqPair.ne independentNe independentNe (1, 2) (1, 2)).reducesTo true

#guard utf8Error [0x61#u8, 0xC0#u8, 0x80#u8] 0 = some ⟨1, some 1⟩
#guard utf8Error [0xED#u8, 0xA0#u8, 0x80#u8] 0 = some ⟨0, some 1⟩
#guard utf8Error [0xF4#u8, 0x90#u8, 0x80#u8, 0x80#u8] 0 = some ⟨0, some 1⟩
#guard utf8Error [0xF0#u8, 0x90#u8, 0x80#u8] 0 = some ⟨0, none⟩
#guard utf8Error [0xF0#u8, 0x90#u8, 0x80#u8, 0x61#u8] 0 = some ⟨0, some 3⟩
#guard utf8Error [0xF4#u8, 0x8F#u8, 0xBF#u8, 0xBF#u8] 0 = none

#guard (do
  let result ← U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (toStr "+18446744073709551615")
  .ok (match result with | .Ok value => value.val == 18446744073709551615 | .Err _ => false)).reducesTo true
#guard (do
  let result ← U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (toStr "18446744073709551616")
  .ok (match result with | .Err .posOverflow => true | _ => false)).reducesTo true
#guard (do
  let result ← U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (toStr "+")
  .ok (match result with | .Err .invalidDigit => true | _ => false)).reducesTo true
#guard (do
  let result ← core.num.U32.from_str_radix (toStr "fF") 16#u32
  .ok (match result with | .Ok value => value.val == 255 | .Err _ => false)).reducesTo true
#guard (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get ⟨1#usize, 2#usize⟩ (toStr "é")).reducesTo none
#guard (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get ⟨0#usize, 2#usize⟩ (toStr "é")).reducesTo (some (toStr "é"))

end StdModel
