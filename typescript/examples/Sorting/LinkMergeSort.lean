import JS.Logic
import Sorting.Programs
import Sorting.Proofs

/-!
# `sorting/mergeSort.ts` agrees with its shallow model
-/

namespace Sorting

open JS JS.Logic
open JSString (ofString)

/-- The declaration of `mergeSort` in `sorting/mergeSort.ts`. -/
def mergeSortFn : JS.Function := match mergeSort.module.body with
  | [.funDecl _ f, _] => f
  | _ => default

/-- The declaration of `merge` in `sorting/mergeSort.ts`. -/
def mergeFn : JS.Function := match mergeSort.module.body with
  | [_, .funDecl _ f] => f
  | _ => default

def mergeSortBody : List Stmt := match mergeSortFn with | .mk _ _ _ b _ => b
def mergeBody : List Stmt := match mergeFn with | .mk _ _ _ b _ => b

theorem mergeSort_module_body :
    mergeSort.module.body = [.funDecl "mergeSort" mergeSortFn, .funDecl "merge" mergeFn] := rfl
theorem mergeSortFn_eq : mergeSortFn = .mk (some "mergeSort") [.ident "xs"] none mergeSortBody .normal := rfl
theorem mergeFn_eq : mergeFn = .mk (some "merge") [.ident "left", .ident "right"] none mergeBody .normal := rfl

/-- The module environment of `sorting/mergeSort.ts`: `mergeSort` and `merge` are bound to closures
of their declarations over it, and `Math` resolves to an object whose `floor` is the built-in. -/
structure MergeSortEnv (s : State) (menv : EnvLoc) (msL mergeL : Loc) : Prop where
  mergeSort : lookupVar s menv "mergeSort" = some (.object msL)
  merge : lookupVar s menv "merge" = some (.object mergeL)
  mergeSortClosure : ClosureAt s msL mergeSortFn menv
  mergeClosure : ClosureAt s mergeL mergeFn menv
  math : ∃ m f fo, lookupVar s menv "Math" = some (.object m) ∧
    getPropP s m (ofString "floor") = some (.object f) ∧ s.obj? f = some fo ∧ fo.kind = .builtin "Math.floor"

theorem MergeSortEnv.extends {s s' : State} {menv : EnvLoc} {msL mergeL : Loc} (hx : Extends s s')
    (h : MergeSortEnv s menv msL mergeL) : MergeSortEnv s' menv msL mergeL := by
  obtain ⟨m, f, fo, hm, hf, hfo, hk⟩ := h.math
  exact ⟨lookupVar_extends hx h.mergeSort, lookupVar_extends hx h.merge,
    h.mergeSortClosure.kept hx.kept, h.mergeClosure.kept hx.kept,
    ⟨m, f, fo, lookupVar_extends hx hm, getPropP_kept hx.kept hf, (hx.obj f (lt_of_obj? hfo)).trans hfo, hk⟩⟩

theorem mergeSort_simple {c : Closure} (hcode : c.code = .function mergeSortFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["xs"] mergeSortBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, mergeSortFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem merge_simple {c : Closure} (hcode : c.code = .function mergeFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["left", "right"] mergeBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, mergeFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem mergeSortBody_lexical :
    lexicalNames mergeSortBody = [("mid", false), ("left", false), ("right", false)] := rfl
theorem mergeBody_lexical : lexicalNames mergeBody = [("result", false), ("i", true), ("j", true)] := rfl

theorem merge_size (left right : Array JS.Number) : (merge left right).size = left.size + right.size := by
  simpa using (merge_perm left right).length_eq

theorem mergeSort_size (xs : Array JS.Number) : (mergeSort xs).size = xs.size := by
  simpa using (mergeSort_perm xs).length_eq

/-- The bindings of `merge`'s function environment record during its loop. -/
def mergeVars (argsL leftL rightL resL : Loc) (i j : Nat) : List (String × Binding) :=
  [("arguments", ⟨some (.object argsL), false⟩), ("left", ⟨some (.object leftL), true⟩),
   ("right", ⟨some (.object rightL), true⟩), ("result", ⟨some (.object resL), false⟩),
   ("i", ⟨some (.number (.ofNat i)), true⟩), ("j", ⟨some (.number (.ofNat j)), true⟩)]

/-- The loop invariant of `merge`, with the measure `n`: the counters and the result array
correspond to the arguments of the shallow `mergeLoop` whose result is that of the whole loop. -/
def MergeInv (c : Ctx) (argsL leftL rightL resL : Loc) (left right : Array JS.Number) (n : Nat)
    (σ : State) : Prop :=
  ∃ acc i j, n = left.size - i + (right.size - j) ∧ i ≤ left.size ∧ j ≤ right.size ∧
    acc.size = i + j ∧ mergeLoop left right acc i j = mergeLoop left right #[] 0 0 ∧
    Frame c (mergeVars argsL leftL rightL resL i j) c.fenv σ ∧ DenseNumbers σ resL acc ∧
    c.s₀.objs.size ≤ resL

theorem mergeLoop_step_left {left right acc : Array JS.Number} {i j : Nat} (hi : i < left.size)
    (hj : j < right.size) (hle : JS.Number.lessThan right[j] left[i] = some false) :
    mergeLoop left right acc i j = mergeLoop left right (acc.push left[i]) (i + 1) j := by
  rw [mergeLoop]; simp [hi, hj, hle]

theorem mergeLoop_step_right {left right acc : Array JS.Number} {i j : Nat} (hi : i < left.size)
    (hj : j < right.size) (hle : JS.Number.lessThan right[j] left[i] ≠ some false) :
    mergeLoop left right acc i j = mergeLoop left right (acc.push right[j]) i (j + 1) := by
  rw [mergeLoop]; simp [hi, hj, hle]

theorem mergeLoop_done {left right acc : Array JS.Number} {i j : Nat}
    (h : ¬ (i < left.size ∧ j < right.size)) : mergeLoop left right acc i j = (acc, i, j) := by
  rw [mergeLoop]; simp [h]

/-- `merge(left, right)` returns a new array holding `merge left right`. -/
theorem merge_link {s : State} {menv : EnvLoc} {msL mergeL leftL rightL : Loc}
    {left right : Array JS.Number} (hw : World s) (henv : MergeSortEnv s menv msL mergeL)
    (hl : DenseNumbers s leftL left) (hr : DenseNumbers s rightL right)
    (hsz : left.size + right.size ≤ 2^32 - 1) :
    Total (callFunction · (.object mergeL) .undefined [.object leftL, .object rightL])
      (ReturnsNumbers s (merge left right) (s.objs.size ≤ ·)) s := by
  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.mergeClosure
  refine callFunction_frame hw ho hk (merge_simple hcode hkind) trivial (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl)
    · exact lt_of_obj? hl
    · exact lt_of_obj? hr) fun σ hF => ?_
  -- `const result = [];`
  refine hF.declIdent (by decide) rfl (by simp) (by simp) (hF.array (evalElems_nil ⟨[], rfl, hF,
    by simp, by simp, fun σ1 hF1 _ hd1 => ⟨hF1, lt_of_obj? hd1, fun σ2 hF2 hk2 => ?_⟩⟩))
  -- `let i = 0;`
  refine hF2.declIdent (by decide) rfl (by simp) (by simp) (Total.evalPure (v := .number ⟨0⟩)
    (by simp [evalPure]) ⟨hF2, trivial, fun σ3 hF3 hk3 => ?_⟩)
  -- `let j = 0;`
  refine hF3.declIdent (by decide) rfl (by simp) (by simp) (Total.evalPure (v := .number ⟨0⟩)
    (by simp [evalPure]) ⟨hF3, trivial, fun σ4 hF4 hk4 => ?_⟩)
  -- `while (i < left.length && j < right.length) { … }`
  have hinit : MergeInv (Ctx.call s cl mergeL .undefined) s.objs.size leftL rightL σ.objs.size left right
      (left.size - 0 + (right.size - 0)) σ4 := by
    refine ⟨#[], 0, 0, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, ?_, ?_, hF.ext.objs_size⟩
    · simpa [bodyVars, paramBindings, updateVars, mergeVars, number_zero, mergeBody_lexical] using hF4
    · exact DenseNumbers.of_dense ((hd1.kept hk2).kept (hk3.trans hk4)) (by simp)
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_while
    (evalWhile_rule (MergeInv (Ctx.call s cl mergeL .undefined) s.objs.size leftL rightL σ.objs.size
      left right) ?_ _ σ4 hinit)))
  intro n τ ⟨acc, i, j, hn, hi, hj, hacc, hloop, hF, hres, hresL⟩
  simp only [Ctx.call_fenv] at hF
  have hsl := hl.size_le hw
  have hsr := hr.size_le hw
  have hlτ := hl.kept hF.ext.kept
  have hrτ := hr.kept hF.ext.kept
  have hli : lookupVar τ s.envs.size "i" = some (.number (.ofNat i)) := hF.var rfl
  have hlj : lookupVar τ s.envs.size "j" = some (.number (.ofNat j)) := hF.var rfl
  have hll : lookupVar τ s.envs.size "left" = some (.object leftL) := hF.var rfl
  have hlr : lookupVar τ s.envs.size "right" = some (.object rightL) := hF.var rfl
  have hlres : lookupVar τ s.envs.size "result" = some (.object σ.objs.size) := hF.var rfl
  refine Total.evalPure (v := .bool (decide (i < left.size ∧ j < right.size))) ?_ ?_
  · by_cases hil : i < left.size
    · simp [evalPure, hli, hlj, hll, hlr, hlτ.getMemberP_length, hrτ.getMemberP_length, binaryP,
        Number.lessThan_ofNat (show i ≤ 2^53 by omega) (show left.size ≤ 2^53 by omega),
        Number.lessThan_ofNat (show j ≤ 2^53 by omega) (show right.size ≤ 2^53 by omega), hil, toBoolean]
    · simp [evalPure, hli, hll, hlτ.getMemberP_length, binaryP, toBoolean,
        Number.lessThan_ofNat (show i ≤ 2^53 by omega) (show left.size ≤ 2^53 by omega), hil]
  by_cases hc : i < left.size ∧ j < right.size
  · simp only [toBoolean, decide_eq_true hc, ↓reduceIte]
    obtain ⟨hil, hjr⟩ := hc
    -- `{ if (left[i] <= right[j]) { … } else { … } }`
    refine hF.blockStmt rfl rfl fun τb hFb hkb => ?_
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_if
      (Total.evalPure (v := .bool (JS.Number.lessThan right[j] left[i] == some false)) ?_ ?_)))
    · simp [evalPure, hFb.var (x := "i") rfl, hFb.var (x := "j") rfl, hFb.var (x := "left") rfl,
        hFb.var (x := "right") rfl, (hlτ.kept hkb).getMemberP_index hsl hil,
        (hrτ.kept hkb).getMemberP_index hsr hjr, binaryP]
    -- Both branches push an element of one array and step its counter.
    have hbranch : ∀ (src : String) (srcL : Loc) (xs : Array JS.Number) (k : Nat) (cnt : String)
        (hk : k < xs.size) (hsrc : DenseNumbers s srcL xs)
        (hlsrc : (mergeVars s.objs.size leftL rightL σ.objs.size i j).lookup src =
          some ⟨some (.object srcL), true⟩)
        (hcnt : (mergeVars s.objs.size leftL rightL σ.objs.size i j).lookup cnt =
          some ⟨some (.number (.ofNat k)), true⟩)
        (i' j' : Nat) (hnext : updateVars (mergeVars s.objs.size leftL rightL σ.objs.size i j) cnt
          ⟨some (.number (.ofNat (k + 1))), true⟩ = mergeVars s.objs.size leftL rightL σ.objs.size i' j')
        (Q : StmtPost)
        (hQ : ∀ τ', Frame (Ctx.call s cl mergeL .undefined)
            (mergeVars s.objs.size leftL rightL σ.objs.size i' j') s.envs.size τ' →
          DenseNumbers τ' σ.objs.size (acc.push xs[k]) → Q.normal τ'),
        Total (evalStmt · τ.envs.size (.block [
          .expr (.call (.member (.ident "result") "push") [.expr (.index (.ident src) (.ident cnt))]),
          .expr (.update true false (.ident cnt))])) Q.post τb := by
      intro src srcL xs k cnt hk hsrc hlsrc hcnt i' j' hnext Q hQ
      refine hFb.blockStmt rfl rfl fun τbb hFbb hkbb => ?_
      have hxs := hsrc.size_le hw
      have hk' := hkb.trans hkbb
      refine evalStmts_cons (hFbb.push (v := .number xs[k])
        (by simp [evalPure, hFbb.var (x := "result") rfl]) (hres.kept hk').dense hresL
        (by simp [evalPure, hFbb.var (x := src) (v := .object srcL) (by simp [hlsrc]),
          hFbb.var (x := cnt) (v := .number (.ofNat k)) (by simp [hcnt]),
          (hsrc.kept (hFbb.ext.kept)).getMemberP_index hxs hk]) trivial (by simp; omega)
        fun τ' hF' hd' _ => ?_)
      refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (hF'.update hcnt fun τ'' hF'' hk'' =>
        evalStmts_nil (hQ τ'' (hF''.top.congr ?_) (DenseNumbers.of_dense (hd'.kept hk'') (by simp))))))
      simpa [Number.add_ofNat (show k + 1 ≤ 2^53 by omega)] using hnext
    by_cases hle : JS.Number.lessThan right[j] left[i] = some false
    · simp only [hle, BEq.rfl]
      refine hbranch "left" leftL left i "i" hil hl rfl rfl (i + 1) j (by simp [mergeVars, updateVars]) _
        fun τ' hF' hd' => evalStmts_nil ⟨left.size - (i + 1) + (right.size - j), by omega,
          acc.push left[i], i + 1, j, rfl, hil, hj, by simp [hacc]; omega, ?_, hF', hd', hresL⟩
      rw [← hloop, mergeLoop_step_left hil hjr hle]
    · have hle' : (JS.Number.lessThan right[j] left[i] == some false) = false := by simpa using hle
      simp only [hle']
      refine hbranch "right" rightL right j "j" hjr hr rfl rfl i (j + 1) (by simp [mergeVars, updateVars]) _
        fun τ' hF' hd' => evalStmts_nil ⟨left.size - i + (right.size - (j + 1)), by omega,
          acc.push right[j], i, j + 1, rfl, hi, hjr, by simp [hacc]; omega, ?_, hF', hd', hresL⟩
      rw [← hloop, mergeLoop_step_right hil hjr hle]
  · simp only [toBoolean, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hmerge : merge left right = acc ++ left.extract i left.size ++ right.extract j right.size := by
      simp only [merge, ← hloop, mergeLoop_done hc]
    -- `return [...result, ...left.slice(i), ...right.slice(j)];`
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (hF.array (hF.spread
      (Total.evalPure (v := .object σ.objs.size) (by simp [evalPure, hlres])
        ⟨σ.objs.size, _, rfl, hF, hres.dense, fun τ2 hF2 _ => hF2.spread
          (hF2.slice (vs := [.number (.ofNat i)]) (a := i) (by simp [evalPure, hF2.var (x := "left") rfl])
            (hl.kept hF2.ext.kept).dense (by simp [evalPureArgs, evalPure, hF2.var (x := "i") rfl]) rfl
            (by omega) (Or.inl ⟨rfl, rfl⟩)
            fun τ3 hF3 _ hd3 => ⟨_, _, rfl, hF3, hd3, fun τ4 hF4 _ => hF4.spread
              (hF4.slice (vs := [.number (.ofNat j)]) (a := j)
                (by simp [evalPure, hF4.var (x := "right") rfl]) (hr.kept hF4.ext.kept).dense
                (by simp [evalPureArgs, evalPure, hF4.var (x := "j") rfl]) rfl (by omega)
                (Or.inl ⟨rfl, rfl⟩)
                fun τ5 hF5 _ hd5 => ⟨_, _, rfl, hF5, hd5, fun τ6 hF6 _ => evalElems_nil
                  ⟨acc.toList.map .number ++ (((left.toList.map .number).drop (min i left.size)).take
                    (left.size - min i left.size) ++ ((right.toList.map .number).drop
                      (min j right.size)).take (right.size - min j right.size)), by simp, hF6, ?_, ?_,
                    fun τ7 hF7 _ hd7 =>
                      hF7.returnsNumbers (DenseNumbers.of_dense hd7 ?_) hF6.ext.objs_size⟩⟩)⟩)⟩)))))
    · rw [numbers_slice, numbers_slice]
      intro w hw'
      simp only [List.mem_append, List.mem_map] at hw'
      rcases hw' with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> trivial
    · rw [numbers_slice, numbers_slice]; simp; omega
    · rw [numbers_slice, numbers_slice, hmerge]; simp

/-- `mergeSort(xs)` returns an array holding `mergeSort xs`: `xs` itself when it has at most one
element, a new array otherwise. -/
theorem mergeSort_link : ∀ (n : Nat) (xs : Array JS.Number), xs.size = n →
    ∀ {s : State} {menv : EnvLoc} {msL mergeL xsL : Loc},
    World s → MergeSortEnv s menv msL mergeL → DenseNumbers s xsL xs →
    Total (callFunction · (.object msL) .undefined [.object xsL])
      (ReturnsNumbers s (mergeSort xs)
        fun out => (xs.size ≤ 1 → out = xsL) ∧ (1 < xs.size → s.objs.size ≤ out)) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn s menv msL mergeL xsL hw henv ha
  have hsz := ha.size_le hw
  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.mergeSortClosure
  refine callFunction_frame hw ho hk (mergeSort_simple hcode hkind) trivial
    (by simp only [List.mem_singleton]; rintro a rfl; exact lt_of_obj? ha) fun σ hF => ?_
  have hxs : lookupVar σ s.envs.size "xs" = some (.object xsL) := hF.var rfl
  have haσ := ha.kept hF.ext.kept
  -- `if (xs.length <= 1) return xs;`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure
    (v := .bool (decide (xs.size ≤ 1))) ?_ ?_)))
  · have h1 : JS.Number.lessThan (.ofNat 1) (.ofNat xs.size) = some (decide (1 < xs.size)) :=
      Number.lessThan_ofNat (by omega) (by omega)
    simp [evalPure, hxs, haσ.getMemberP_length, binaryP, number_one, h1]
    by_cases h : xs.size ≤ 1 <;> simp [h] <;> omega
  simp only [toBoolean]
  by_cases h1 : xs.size ≤ 1
  · simp only [h1, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (Total.evalPure (v := .object xsL)
      (by simp [evalPure, hxs]) ?_))
    have hms : mergeSort xs = xs := by rw [mergeSort]; simp [h1]
    exact hF.returnsNumbers (by rw [hms]; exact haσ) ⟨fun _ => rfl, fun h => absurd h (by omega)⟩
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m, f, fo, hm, hf, hfo, hkf⟩ := henv.math
  have hmath : lookupVar σ s.envs.size "Math" = some (.object m) :=
    (hF.lookupVar_outer rfl).trans (by simpa [hcenv] using hm)
  -- `const mid = Math.floor(xs.length / 2);`
  refine hF.declIdent (by decide) rfl (by simp) (by simp) (evalExpr_call_floor
    (x := JS.Number.div (.ofNat xs.size) (.ofNat 2)) (by simp [evalPure, hmath])
    (getPropP_kept hF.ext.kept hf) ((hF.ext.obj f (lt_of_obj? hfo)).trans hfo) hkf
    (by simp [evalPure, hxs, haσ.getMemberP_length, number_two, binaryP])
    ⟨hF, trivial, fun σM hFM _ => ?_⟩)
  rw [Number.floor_div_ofNat_two _ (by omega)] at hFM
  have hxsM : lookupVar σM s.envs.size "xs" = some (.object xsL) := hFM.var rfl
  have hmidM : lookupVar σM s.envs.size "mid" = some (.number (.ofNat (xs.size / 2))) := hFM.var rfl
  have hmsM : lookupVar σM s.envs.size "mergeSort" = some (.object msL) :=
    (hFM.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.mergeSort)
  -- `const left = mergeSort(xs.slice(0, mid));`
  refine hFM.declIdent (by decide) rfl (by simp) (by simp) (evalExpr_call_ident hmsM (evalArgs_total
    (evalElems_expr (hFM.slice (vs := [.number ⟨0⟩, .number (.ofNat (xs.size / 2))]) (a := 0)
      (stop := xs.size / 2) (by simp [evalPure, hxsM]) (ha.kept hFM.ext.kept).dense
      (by simp [evalPureArgs, evalPure, hmidM]) (by simp [arg, number_zero]) (by omega)
      (Or.inr ⟨xs.size / 2, rfl, by omega, by simp; omega⟩) fun σS hFS _ hdS => evalElems_nil
        ⟨(henv.mergeSortClosure.kept hFS.ext.kept).callable, ?_⟩))))
  have hih := ih (xs.size / 2) (by omega) (xs.extract 0 (xs.size / 2)) (by simp; omega) hFS.world
    (henv.extends hFS.ext) (DenseNumbers.of_dense hdS (by simp [List.take_drop]))
  refine hih.returnsNumbers_frame hFS fun outL σL hFL _ hdL _ =>
    ⟨hFL, lt_of_obj? hdL, fun σL' hFL' hkL' => ?_⟩
  have hxsL : lookupVar σL' s.envs.size "xs" = some (.object xsL) := hFL'.var rfl
  have hmidL : lookupVar σL' s.envs.size "mid" = some (.number (.ofNat (xs.size / 2))) := hFL'.var rfl
  have hmsL : lookupVar σL' s.envs.size "mergeSort" = some (.object msL) :=
    (hFL'.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.mergeSort)
  -- `const right = mergeSort(xs.slice(mid));`
  refine hFL'.declIdent (by decide) rfl (by simp) (by simp) (evalExpr_call_ident hmsL (evalArgs_total
    (evalElems_expr (hFL'.slice (vs := [.number (.ofNat (xs.size / 2))]) (a := xs.size / 2)
      (stop := xs.size) (by simp [evalPure, hxsL]) (ha.kept hFL'.ext.kept).dense
      (by simp [evalPureArgs, evalPure, hmidL]) rfl (by omega) (Or.inl ⟨rfl, by simp⟩)
      fun σS hFS hkS hdS => evalElems_nil ⟨(henv.mergeSortClosure.kept hFS.ext.kept).callable, ?_⟩))))
  have hih' := ih (xs.size - xs.size / 2) (by omega) (xs.extract (xs.size / 2) xs.size) (by simp)
    hFS.world (henv.extends hFS.ext)
    (DenseNumbers.of_dense hdS (by simpa using numbers_slice xs (xs.size / 2) xs.size))
  refine hih'.returnsNumbers_frame hFS fun outR σR hFR hkR hdR _ =>
    ⟨hFR, lt_of_obj? hdR, fun σR' hFR' hkR' => ?_⟩
  have hleftR : lookupVar σR' s.envs.size "left" = some (.object outL) := hFR'.var rfl
  have hrightR : lookupVar σR' s.envs.size "right" = some (.object outR) := hFR'.var rfl
  have hmergeR : lookupVar σR' s.envs.size "merge" = some (.object mergeL) :=
    (hFR'.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.merge)
  -- `return merge(left, right);`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_call_ident hmergeR
    (evalArgs_pure (vs := [.object outL, .object outR]) (by simp [evalPureArgs, evalPure, hleftR, hrightR])
      ⟨(henv.mergeClosure.kept hFR'.ext.kept).callable, ?_⟩))))
  have hdLR := hdL.kept (hkL'.trans (hkS.trans (hkR.trans hkR')))
  refine Total.mono (merge_link hFR'.world (henv.extends hFR'.ext) hdLR (hdR.kept hkR')
      (by rw [mergeSort_size, mergeSort_size]; simp; omega))
    (fun v σF ⟨out, hv, hdF, hfF, hwF, hxF⟩ => ⟨out, hv, ?_, ⟨by simp, fun _ => ?_⟩, hwF,
      hFR'.ext.trans hxF⟩) (fun _ _ h => h)
  · have hms : mergeSort xs = merge (mergeSort (xs.extract 0 (xs.size / 2)))
        (mergeSort (xs.extract (xs.size / 2) xs.size)) := by rw [mergeSort]; simp [h1]
    rw [hms]; exact hdF
  · exact Nat.le_trans hFR'.ext.objs_size hfF

/-- Evaluating `sorting/mergeSort.ts` in a world binds `mergeSort` and `merge` to closures of their
declarations in the new module environment record, through which `Math` resolves to the realm's
`Math`, and ends in a world that keeps every cell. -/
theorem mergeSort_module {s : State} (hw : World s) :
    ∃ s', Converges (evalModule · mergeSort.module) s (.ok s.envs.size, s') ∧ World s' ∧ Extends s s' ∧
      MergeSortEnv s' s.envs.size s.objs.size (s.objs.size + 2) := by
  obtain ⟨s', hc, hw', hx, hrec, hb⟩ := evalModule_functions
    (fs := [("mergeSort", mergeSortFn), ("merge", mergeFn)]) hw mergeSort_module_body (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨_, _, _, _, mergeSortFn_eq⟩
      · exact ⟨_, _, _, _, mergeFn_eq⟩)
  obtain ⟨hi1, hi2⟩ := hb 0 (by decide)
  obtain ⟨hs1, hs2⟩ := hb 1 (by decide)
  obtain ⟨g, b, m, f, fo, hg, hgb, hbv, hf, hfo, hk⟩ := hw'.mathFloor
  have hglob : s.globalEnv < s.envs.size := by
    obtain ⟨g', _, _, _, hg', _⟩ := hw.realm.math; exact lt_of_env? hg'
  have hmath : lookupVar s' s.envs.size "Math" = some (.object m) := by
    rw [lookupVar_outer hrec rfl rfl rfl hglob, ← hx.globalEnv, lookupVar_here hg hgb, hbv]
  exact ⟨s', hc, hw', hx, ⟨hi1, hs1, hi2, hs2, ⟨m, f, fo, hmath, hf, hfo, hk⟩⟩⟩

/-- Evaluating `sorting/mergeSort.ts` in the initial realm ends in a world in which the module
environment binds `mergeSort` and `merge` to closures of their declarations and `Math` to the
realm's `Math`. -/
theorem mergeSort_initial :
    ∃ s', Converges (evalModule · mergeSort.module) initialState (.ok initialState.envs.size, s') ∧
      World s' ∧ MergeSortEnv s' initialState.envs.size initialState.objs.size (initialState.objs.size + 2) := by
  obtain ⟨s', hc, hw, -, he⟩ := mergeSort_module world_initialState
  exact ⟨s', hc, hw, he⟩

/-- The link theorem of `mergeSort`: in every world where `mergeSort` is bound as by module
evaluation, a call on a dense array of Numbers returns, for all sufficiently large fuel, an array that
represents the shallow `mergeSort` of its elements: the input itself when it has at most one
element, a new array otherwise; every existing cell is kept. -/
theorem mergeSort_call {s : State} {menv : EnvLoc} {msL mergeL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : MergeSortEnv s menv msL mergeL) (ha : DenseNumbers s xsL xs) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (callFunction k (.object msL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out (mergeSort xs) ∧ (xs.size ≤ 1 → out = xsL) ∧ (1 < xs.size → s.objs.size ≤ out) ∧
      World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, ⟨h1, h2⟩, hw', hx⟩ := (mergeSort_link _ xs rfl hw henv ha).returnsNumbers
  exact ⟨k₀, out, s', hk, hd, h1, h2, hw', hx⟩

/-- The deep `mergeSort` sorts: its result is a sorted permutation of the input when no element is
NaN, the input itself when it has at most one element and a new array otherwise. -/
theorem mergeSort_sorts {s : State} {menv : EnvLoc} {msL mergeL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : MergeSortEnv s menv msL mergeL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object msL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      (xs.size ≤ 1 → out = xsL) ∧ (1 < xs.size → s.objs.size ≤ out) ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, h1, h2, hw', hx⟩ := mergeSort_call hw henv ha
  exact ⟨k₀, out, s', mergeSort xs, hk, hd, mergeSort_sorted hn, mergeSort_perm xs, h1, h2, hw', hx⟩

end Sorting
