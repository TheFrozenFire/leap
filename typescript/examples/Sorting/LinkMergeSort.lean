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
    h.mergeSortClosure.extends hx, h.mergeClosure.extends hx,
    ⟨m, f, fo, lookupVar_extends hx hm, getPropP_extends hx hf, (hx.obj f (lt_of_obj? hfo)).trans hfo, hk⟩⟩

theorem mergeSort_simple {c : Closure} (hcode : c.code = .function mergeSortFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["xs"] mergeSortBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, mergeSortFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem merge_simple {c : Closure} (hcode : c.code = .function mergeFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["left", "right"] mergeBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, mergeFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem mergeSortBody_lexical : lexicalNames mergeSortBody = [("mid", false), ("left", false), ("right", false)] := rfl
theorem mergeBody_lexical : lexicalNames mergeBody = [("result", false), ("i", true), ("j", true)] := rfl

theorem number_one : (⟨0x3ff0000000000000⟩ : JS.Number) = .ofNat 1 := by
  set_option exponentiation.threshold 2048 in decide

theorem number_two : (⟨0x4000000000000000⟩ : JS.Number) = .ofNat 2 := by
  set_option exponentiation.threshold 2048 in decide

theorem merge_size (left right : Array JS.Number) : (merge left right).size = left.size + right.size := by
  have := (merge_perm left right).length_eq
  simpa using this

/-- The bindings of `merge`'s environment record during its loop. -/
def mergeVars (leftL rightL resL : Loc) (i j : Nat) : List (String × Binding) :=
  [("left", ⟨some (.object leftL), true⟩), ("right", ⟨some (.object rightL), true⟩),
   ("result", ⟨some (.object resL), false⟩), ("i", ⟨some (.number (.ofNat i)), true⟩),
   ("j", ⟨some (.number (.ofNat j)), true⟩)]

/-- The loop invariant of `merge`: the counters and the result array correspond to the arguments of
the shallow `mergeLoop` whose result is that of the whole loop. -/
def MergeInv (s : State) (fenv : EnvLoc) (R : EnvRec) (leftL rightL resL : Loc)
    (left right : Array JS.Number) (n : Nat) (σ : State) : Prop :=
  ∃ acc i j, n = left.size - i + (right.size - j) ∧ i ≤ left.size ∧ j ≤ right.size ∧
    acc.size = i + j ∧ mergeLoop left right acc i j = mergeLoop left right #[] 0 0 ∧
    σ.env? fenv = some { R with vars := mergeVars leftL rightL resL i j } ∧
    DenseNumbers σ resL acc ∧ World σ ∧ Extends s σ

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
  obtain ⟨o, c, ho, hk, hcode, hcenv, hkind⟩ := henv.mergeClosure
  refine callFunction_closure ho hk (merge_simple hcode hkind) ?_
  rw [mergeBody_lexical]
  generalize hRdef : callEnvRec c mergeL .undefined ["left", "right"] [.object leftL, .object rightL]
    [("result", false), ("i", true), ("j", true)] = R
  have hRv : R.vars = [("left", ⟨some (.object leftL), true⟩), ("right", ⟨some (.object rightL), true⟩),
      ("result", ⟨none, false⟩), ("i", ⟨none, true⟩), ("j", ⟨none, true⟩)] := by subst hRdef; rfl
  have hRo : R.outer = some menv := by subst hRdef; simp [callEnvRec, hcenv]
  have hRu : R.unmodelled = ["arguments"] := by subst hRdef; rfl
  have hR := env?_top (s := s) (R := R)
  have hlo := lt_of_obj? ho
  have hw1 : World { s with envs := s.envs.push R } := hw.pushEnv (by
    subst hRdef; exact EnvWF.callEnvRec (hw.closure_env ho hk) hlo trivial (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro a (rfl | rfl)
      · exact lt_of_obj? hl
      · exact lt_of_obj? hr))
  have hx1 : Extends s { s with envs := s.envs.push R } := Extends.pushEnv R
  have hsl := hl.size_le hw
  have hsr := hr.size_le hw
  -- `const result = [];`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
    (evalNamed_expr (by simp) (by simp) (evalExpr_array (evalElems_nil ?_))))))
  have hlit : literalArray s.intrinsics.arrayPrototype [] = numberArray s.intrinsics.arrayPrototype #[] := by
    simp [literalArray, numberArray]
  simp only [hlit]
  have hwA := hw1.pushObj (o := numberArray s.intrinsics.arrayPrototype #[])
    (ObjWF.numberArray hw.arrayPrototype_lt (by simp))
  have hxA := hx1.trans (Extends.pushObj (s := { s with envs := s.envs.push R })
    (numberArray s.intrinsics.arrayPrototype #[]))
  refine bindIdent_world (R := R) hw hxA hwA (Nat.le_refl _) (by simp [State.env?]) (by rw [hRv]; rfl)
    (by simp [Value.Valid]) ?_
  intro σB hwB hxB hobjsB hintB heB _
  refine evalDecls_nil ?_
  -- `let i = 0;`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
    (evalNamed_expr (by simp) (by simp) (Total.evalPure (v := .number ⟨0⟩) (by simp [evalPure]) ?_)))))
  refine bindIdent_world hw hxB hwB (Nat.le_refl _) heB (by rw [hRv]; rfl) trivial ?_
  intro σC hwC hxC hobjsC hintC heC _
  refine evalDecls_nil ?_
  -- `let j = 0;`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
    (evalNamed_expr (by simp) (by simp) (Total.evalPure (v := .number ⟨0⟩) (by simp [evalPure]) ?_)))))
  refine bindIdent_world hw hxC hwC (Nat.le_refl _) heC (by rw [hRv]; rfl) trivial ?_
  intro σD hwD hxD hobjsD hintD heD _
  refine evalDecls_nil ?_
  have hD : MergeInv s s.envs.size R leftL rightL s.objs.size left right
      (left.size - 0 + (right.size - 0)) σD := by
    refine ⟨#[], 0, 0, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, ?_, ?_, hwD, hxD⟩
    · rw [heD]; simp [hRv, updateVars, mergeVars, number_zero]
    · simp [DenseNumbers, State.obj?, hobjsD, hobjsC, hobjsB, hintD, hintC, hintB]
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_while
    (evalWhile_rule (MergeInv s s.envs.size R leftL rightL s.objs.size left right) ?_ _ σD hD)))
  intro n σ ⟨acc, i, j, hn, hi, hj, hacc, hloop, heσ, hres, hwσ, hxσ⟩
  have hlook : ∀ y, ((mergeVars leftL rightL s.objs.size i j).lookup y).isSome →
      lookupVar σ s.envs.size y = ((mergeVars leftL rightL s.objs.size i j).lookup y).bind (·.value) :=
    fun y hy => lookupVar_of_env heσ hy
  have hli : lookupVar σ s.envs.size "i" = some (.number (.ofNat i)) := by
    rw [hlook "i" rfl]; rfl
  have hlj : lookupVar σ s.envs.size "j" = some (.number (.ofNat j)) := by
    rw [hlook "j" rfl]; rfl
  have hll : lookupVar σ s.envs.size "left" = some (.object leftL) := by
    rw [hlook "left" rfl]; rfl
  have hlr : lookupVar σ s.envs.size "right" = some (.object rightL) := by
    rw [hlook "right" rfl]; rfl
  have hlres : lookupVar σ s.envs.size "result" = some (.object s.objs.size) := by
    rw [hlook "result" rfl]; rfl
  have hlσ : DenseNumbers σ leftL left := hl.extends hxσ
  have hrσ : DenseNumbers σ rightL right := hr.extends hxσ
  refine Total.evalPure (v := .bool (decide (i < left.size ∧ j < right.size))) ?_ ?_
  · by_cases hil : i < left.size
    · simp [evalPure, hli, hlj, hll, hlr, getMemberP_length hlσ, getMemberP_length hrσ, binaryP,
        Number.lessThan_ofNat (show i ≤ 2^53 by omega) (show left.size ≤ 2^53 by omega),
        Number.lessThan_ofNat (show j ≤ 2^53 by omega) (show right.size ≤ 2^53 by omega), hil, toBoolean]
    · simp [evalPure, hli, hll, getMemberP_length hlσ, binaryP, toBoolean,
        Number.lessThan_ofNat (show i ≤ 2^53 by omega) (show left.size ≤ 2^53 by omega), hil]
  by_cases hc : i < left.size ∧ j < right.size
  · simp only [toBoolean, decide_eq_true hc, ↓reduceIte]
    obtain ⟨hil, hjr⟩ := hc
    have hfenv : s.envs.size < σ.envs.size := lt_of_env? heσ
    refine evalStmt_labeled (evalLabeled_block' rfl rfl ?_)
    have hwb := hwσ.pushBlock hfenv
    have hxb : Extends σ { σ with envs := σ.envs.push (blockEnv s.envs.size) } := Extends.pushEnv _
    have hbb : ({ σ with envs := σ.envs.push (blockEnv s.envs.size) } : State).env? σ.envs.size =
        some (blockEnv s.envs.size) := env?_top
    have hvb : ∀ y v, lookupVar σ s.envs.size y = some v →
        lookupVar { σ with envs := σ.envs.push (blockEnv s.envs.size) } σ.envs.size y = some v :=
      fun y v h => by rw [lookupVar_block hbb hfenv]; exact lookupVar_extends hxb h
    have hlσb := hlσ.extends hxb
    have hrσb := hrσ.extends hxb
    have hiv : i < 2^32 - 1 := by omega
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_if
      (Total.evalPure (v := .bool (JS.Number.lessThan right[j] left[i] == some false)) ?_ ?_)))
    · simp [evalPure, hvb _ _ hli, hvb _ _ hlj, hvb _ _ hll, hvb _ _ hlr,
        getMemberP_index hlσb (by omega) hil, getMemberP_index hrσb (by omega) hjr, binaryP]
    generalize hσb : ({ σ with envs := σ.envs.push (blockEnv s.envs.size) } : State) = σb at hwb hxb hbb hvb hlσb hrσb
    have hσbsize : σb.envs.size = σ.envs.size + 1 := by rw [← hσb]; simp
    have hσbobjs : σb.objs = σ.objs := by rw [← hσb]
    have hσbint : σb.intrinsics = σ.intrinsics := by rw [← hσb]
    have heσb : σb.env? s.envs.size = some { R with vars := mergeVars leftL rightL s.objs.size i j } := by
      rw [hxb.env _ hfenv, heσ]
    have hresb := hres.extends hxb
    -- Both branches push an element and step a counter; `hbranch` is that block.
    have hbranch : ∀ (src : String) (srcL : Loc) (xs : Array JS.Number) (k : Nat) (cnt : String)
        (hk : k < xs.size) (hsrc : DenseNumbers σb srcL xs)
        (hlsrc : lookupVar σ s.envs.size src = some (.object srcL))
        (hlcnt : lookupVar σ s.envs.size cnt = some (.number (.ofNat k)))
        (hcnt : (mergeVars leftL rightL s.objs.size i j).lookup cnt = some ⟨some (.number (.ofNat k)), true⟩)
        (next : Array JS.Number → List (String × Binding))
        (hnext : updateVars (mergeVars leftL rightL s.objs.size i j) cnt
          ⟨some (.number (.ofNat (k + 1))), true⟩ = next (acc.push xs[k]))
        (Qb : StmtPost)
        (hQ : ∀ σu, World σu → Extends s σu → DenseNumbers σu s.objs.size (acc.push xs[k]) →
          σu.env? s.envs.size = some { R with vars := next (acc.push xs[k]) } → Qb.normal σu),
        Total (evalStmt · σ.envs.size (.block [
          .expr (.call (.member (.ident "result") "push") [.expr (.index (.ident src) (.ident cnt))]),
          .expr (.update true false (.ident cnt))])) Qb.post σb := by
      intro src srcL xs k cnt hk hsrc hlsrc hlcnt hcnt next hnext Qb hQ
      refine evalStmt_labeled (evalLabeled_block' rfl rfl ?_)
      have hb1 : σb.envs.size < σb.envs.size + 1 := Nat.lt_succ_self _
      have hσlt : σ.envs.size < σb.envs.size := by omega
      have hwbb := hwb.pushBlock (e := σ.envs.size) hσlt
      generalize hσbb : ({ σb with envs := σb.envs.push (blockEnv σ.envs.size) } : State) = σbb at hwbb
      have hxbb : Extends σb σbb := hσbb ▸ Extends.pushEnv _
      have hbbb : σbb.env? σb.envs.size = some (blockEnv σ.envs.size) := hσbb ▸ env?_top
      have hvbb : ∀ y v, lookupVar σ s.envs.size y = some v → lookupVar σbb σb.envs.size y = some v :=
        fun y v h => by
          rw [lookupVar_block hbbb hσlt]; exact lookupVar_extends hxbb (hvb y v h)
      have hbσbb : σbb.env? σ.envs.size = some (blockEnv s.envs.size) := by
        rw [hxbb.env _ hσlt, hbb]
      have heσbb : σbb.env? s.envs.size = some { R with vars := mergeVars leftL rightL s.objs.size i j } := by
        rw [hxbb.env _ (by omega), heσb]
      have hσbbobjs : σbb.objs = σ.objs := by rw [← hσbb, ← hσbobjs]
      have hσbbint : σbb.intrinsics = σ.intrinsics := by rw [← hσbb, ← hσbint]
      have hxσbb : Extends s σbb := hxσ.trans (hxb.trans hxbb)
      have hacc' : acc.size < 2^32 - 1 := by omega
      refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (evalExpr_call_push (x := xs[k]) hwbb
        (by simp [evalPure, hvbb _ _ hlres]) (hres.extends (hxb.trans hxbb))
        (by simp [evalPure, hvbb _ _ hlsrc, hvbb _ _ hlcnt, getMemberP_index (hsrc.extends hxbb)
          (by have := hsrc.size_le hwb; omega) hk]) hacc' ?_)))
      have hapN : σbb.intrinsics.arrayPrototype < s.objs.size := by
        rw [hσbbint]; exact hres.proto_lt hwσ
      obtain ⟨hwp, hxp⟩ := World.setObj hw hxσbb hwbb.cells (Nat.le_refl _)
        (ObjWF.numberArray (xs := acc.push xs[k]) hapN (by simp; omega) (s := σbb))
      have hpenv : ∀ e, ({ σbb with objs := σbb.objs.set! s.objs.size (numberArray σbb.intrinsics.arrayPrototype (acc.push xs[k])) } : State).env? e = σbb.env? e :=
        fun e => rfl
      have hpres : DenseNumbers
          ({ σbb with objs := σbb.objs.set! s.objs.size (numberArray σbb.intrinsics.arrayPrototype (acc.push xs[k])) } : State)
          s.objs.size (acc.push xs[k]) := by
        have hNlt : s.objs.size < σbb.objs.size := by rw [hσbbobjs]; exact lt_of_obj? hres
        simp [DenseNumbers, hNlt]
      generalize hσp :
          ({ σbb with objs := σbb.objs.set! s.objs.size (numberArray σbb.intrinsics.arrayPrototype (acc.push xs[k])) } : State)
          = σp at hwp hxp hpenv hpres ⊢
      have hlb : lookupBinding σp σb.envs.size cnt = some (s.envs.size, ⟨some (.number (.ofNat k)), true⟩) := by
        rw [lookupBinding_block (by rw [hpenv]; exact hbbb) hσlt,
          lookupBinding_block (by rw [hpenv]; exact hbσbb) hfenv]
        exact lookupBinding_here (by rw [hpenv]; exact heσbb) hcnt
      refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (evalExpr_update_ident hlb
        (by rw [hpenv]; exact heσbb) rfl rfl ?_)))
      refine evalStmts_nil ?_
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hxssz := hsrc.size_le hwb
      have hadd : JS.Number.add (.ofNat k) (.ofNat 1) = .ofNat (k + 1) := Number.add_ofNat (by omega)
      rw [hadd]
      obtain ⟨hwu, hxu⟩ := World.write hw hxp hwp.cells (Nat.le_refl _) (by rw [hpenv]; exact heσbb)
        (x := cnt) (b := ⟨some (.number (.ofNat (k + 1))), true⟩) (fun v hv => by cases hv; trivial)
      refine hQ _ hwu hxu (by simpa [DenseNumbers] using hpres) ?_
      rw [writeBinding_env?]
      have : s.envs.size < σp.envs.size := lt_of_env? (by rw [hpenv]; exact heσbb)
      simp [this, hnext]
    have hsl' : left.size ≤ 2^32 - 1 := hl.size_le hw
    have hsr' : right.size ≤ 2^32 - 1 := hr.size_le hw
    by_cases hle : JS.Number.lessThan right[j] left[i] = some false
    · simp only [toBoolean, hle, BEq.rfl, ↓reduceIte]
      refine hbranch "left" leftL left i "i" hil hlσb hll hli rfl
        (fun _ => mergeVars leftL rightL s.objs.size (i + 1) j) (by simp [mergeVars, updateVars]) _ ?_
      intro σu hwu hxu hdu heu
      refine evalStmts_nil ⟨left.size - (i + 1) + (right.size - j), by omega,
        acc.push left[i], i + 1, j, rfl, hil, hj, by simp [hacc]; omega, ?_, heu, hdu, hwu, hxu⟩
      rw [← hloop, mergeLoop_step_left hil hjr hle]
    · have hle' : (JS.Number.lessThan right[j] left[i] == some false) = false := by simpa using hle
      simp only [toBoolean, hle', Bool.false_eq_true, ↓reduceIte]
      refine hbranch "right" rightL right j "j" hjr hrσb hlr hlj rfl
        (fun _ => mergeVars leftL rightL s.objs.size i (j + 1)) (by simp [mergeVars, updateVars]) _ ?_
      intro σu hwu hxu hdu heu
      refine evalStmts_nil ⟨left.size - i + (right.size - (j + 1)), by omega,
        acc.push right[j], i, j + 1, rfl, hi, hjr, by simp [hacc]; omega, ?_, heu, hdu, hwu, hxu⟩
      rw [← hloop, mergeLoop_step_right hil hjr hle]
  · simp only [toBoolean, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hsl' : left.size ≤ 2^32 - 1 := hl.size_le hw
    have hsr' : right.size ≤ 2^32 - 1 := hr.size_le hw
    have hmerge : merge left right = acc ++ left.extract i left.size ++ right.extract j right.size := by
      simp only [merge, ← hloop, mergeLoop_done hc]
    have hapσ : σ.intrinsics.arrayPrototype < σ.objs.size := hwσ.arrayPrototype_lt
    have hw1 := hwσ.pushObj (o := numberArray σ.intrinsics.arrayPrototype (left.extract (min i left.size) left.size))
      (ObjWF.numberArray hapσ (by simp; omega))
    have hx1 := hxσ.trans (Extends.pushObj (s := σ)
      (numberArray σ.intrinsics.arrayPrototype (left.extract (min i left.size) left.size)))
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_array
      (evalElems_spread (Total.evalPure (v := .object s.objs.size) (by simp [evalPure, hlres])
        ⟨s.objs.size, acc.map .number, rfl, hres.arrayVals (by have := hres.size_le hwσ; omega),
         evalElems_spread (evalExpr_call_slice (vs := [.number (.ofNat i)]) hwσ
          (by simp [evalPure, hll]) hlσ (by simp [evalPureArgs, evalPure, hli]) rfl (by omega)
          (Or.inl ⟨rfl, rfl⟩) ⟨σ.objs.size, (left.extract (min i left.size) left.size).map .number,
            rfl, ?_, ?_⟩)⟩)))))
    · exact DenseNumbers.arrayVals (by simp [DenseNumbers]) (by simp; omega)
    have hx1' : Extends σ { σ with objs := σ.objs.push (numberArray σ.intrinsics.arrayPrototype
        (left.extract (min i left.size) left.size)) } := Extends.pushObj _
    generalize hσ1 : ({ σ with objs := σ.objs.push (numberArray σ.intrinsics.arrayPrototype
        (left.extract (min i left.size) left.size)) } : State) = σ1 at hw1 hx1 hx1' ⊢
    have hint1 : σ1.intrinsics = σ.intrinsics := by rw [← hσ1]
    have hap1 : σ1.intrinsics.arrayPrototype < σ1.objs.size := hw1.arrayPrototype_lt
    have hw2 := hw1.pushObj (o := numberArray σ1.intrinsics.arrayPrototype (right.extract (min j right.size) right.size))
      (ObjWF.numberArray hap1 (by simp; omega))
    have hx2 := hx1.trans (Extends.pushObj (s := σ1)
      (numberArray σ1.intrinsics.arrayPrototype (right.extract (min j right.size) right.size)))
    refine evalElems_spread (evalExpr_call_slice (vs := [.number (.ofNat j)]) hw1
      (by simp [evalPure, lookupVar_extends hx1' hlr]) (hrσ.extends hx1')
      (by simp [evalPureArgs, evalPure, lookupVar_extends hx1' hlj]) rfl (by omega) (Or.inl ⟨rfl, rfl⟩)
      ⟨σ1.objs.size, (right.extract (min j right.size) right.size).map .number, rfl,
        DenseNumbers.arrayVals (by simp [DenseNumbers]) (by simp; omega), evalElems_nil ?_⟩)
    refine ReturnsNumbers.ofLiteral hw2 hx2 ?_ ?_ ?_
    · rw [hmerge, Nat.min_eq_left hi, Nat.min_eq_left hj]
      apply Array.toList_inj.mp; simp; rfl
    · rw [merge_size]; omega
    · have := hx1.objs_size; simp at this ⊢; omega

theorem mergeSort_size (xs : Array JS.Number) : (mergeSort xs).size = xs.size := by
  have := (mergeSort_perm xs).length_eq
  simpa using this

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
  have hsz : xs.size ≤ 2^32 - 1 := ha.size_le hw
  obtain ⟨o, c, ho, hk, hcode, hcenv, hkind⟩ := henv.mergeSortClosure
  refine callFunction_closure ho hk (mergeSort_simple hcode hkind) ?_
  rw [mergeSortBody_lexical]
  generalize hRdef : callEnvRec c msL .undefined ["xs"] [.object xsL]
    [("mid", false), ("left", false), ("right", false)] = R
  have hRv : R.vars = [("xs", ⟨some (.object xsL), true⟩), ("mid", ⟨none, false⟩),
      ("left", ⟨none, false⟩), ("right", ⟨none, false⟩)] := by subst hRdef; rfl
  have hRo : R.outer = some menv := by subst hRdef; simp [callEnvRec, hcenv]
  have hRu : R.unmodelled = ["arguments"] := by subst hRdef; rfl
  have hR := env?_top (s := s) (R := R)
  have ha1 : DenseNumbers { s with envs := s.envs.push R } xsL xs := ha
  have hxs : lookupVar { s with envs := s.envs.push R } s.envs.size "xs" = some (.object xsL) := by
    rw [lookupVar_of_env hR (by rw [hRv]; rfl), hRv]; rfl
  have hlo := lt_of_obj? ho
  have hw1 : World { s with envs := s.envs.push R } := hw.pushEnv (by
    subst hRdef; exact EnvWF.callEnvRec (hw.closure_env ho hk) hlo trivial (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro a rfl; exact lt_of_obj? ha))
  have hx1 : Extends s { s with envs := s.envs.push R } := Extends.pushEnv R
  have hmenv : menv < s.envs.size := hcenv ▸ hw.closure_env ho hk
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure (v := .bool (decide (xs.size ≤ 1))) ?_ ?_)))
  · have h1 : JS.Number.lessThan (.ofNat 1) (.ofNat xs.size) = some (decide (1 < xs.size)) :=
      Number.lessThan_ofNat (by omega) (by omega)
    simp [evalPure, hxs, getMemberP_length ha1, binaryP, number_one, h1]
    by_cases h : xs.size ≤ 1 <;> simp [h] <;> omega
  simp only [toBoolean]
  by_cases h1 : xs.size ≤ 1
  · simp only [h1, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (Total.evalPure (v := .object xsL) (by simp [evalPure, hxs]) ?_))
    have hms : mergeSort xs = xs := by rw [mergeSort]; simp [h1]
    exact ⟨xsL, rfl, by rw [hms]; exact ha1, ⟨fun _ => rfl, fun h => absurd h (by omega)⟩, hw1, hx1⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hn2 : 2 ≤ xs.size := by omega
    obtain ⟨m, f, fo, hm, hf, hfo, hkf⟩ := henv.math
    have hmath1 : lookupVar { s with envs := s.envs.push R } s.envs.size "Math" = some (.object m) := by
      rw [lookupVar_outer hR (by rw [hRv]; rfl) (by rw [hRu]; rfl) hRo hmenv]
      exact lookupVar_extends hx1 hm
    -- `const mid = Math.floor(xs.length / 2);`
    have hdiv : binaryP .div (.number (.ofNat xs.size)) (.number (.ofNat 2)) =
        some (.number (JS.Number.div (.ofNat xs.size) (.ofNat 2))) := rfl
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
      (evalNamed_expr (by simp) (by simp) (evalExpr_call_floor
        (x := JS.Number.div (.ofNat xs.size) (.ofNat 2)) (by simp [evalPure, hmath1])
        (getPropP_extends hx1 hf) ((hx1.obj f (lt_of_obj? hfo)).trans hfo) hkf
        (by simp [evalPure, hxs, getMemberP_length ha1, number_two, hdiv]) ?_)))))
    rw [Number.floor_div_ofNat_two _ (by omega)]
    refine bindIdent_world hw hx1 hw1 (Nat.le_refl _) hR (by rw [hRv]; rfl) trivial ?_
    intro σM hwM hxM hobjsM hintM heM _
    refine evalDecls_nil ?_
    simp only [hRv, updateVars] at heM
    generalize hRMdef : ({ R with vars := _ } : EnvRec) = RM at heM
    have hRMv : RM.vars = [("xs", ⟨some (.object xsL), true⟩), ("mid", ⟨some (.number (.ofNat (xs.size / 2))), false⟩),
        ("left", ⟨none, false⟩), ("right", ⟨none, false⟩)] := by rw [← hRMdef]; rfl
    have hRMo : RM.outer = some menv := by rw [← hRMdef]; exact hRo
    have hRMu : RM.unmodelled = ["arguments"] := by rw [← hRMdef]; exact hRu
    have hxsM : lookupVar σM s.envs.size "xs" = some (.object xsL) := by
      rw [lookupVar_of_env heM (by rw [hRMv]; rfl), hRMv]; rfl
    have hmidM : lookupVar σM s.envs.size "mid" = some (.number (.ofNat (xs.size / 2))) := by
      rw [lookupVar_of_env heM (by rw [hRMv]; rfl), hRMv]; rfl
    have hmsM : lookupVar σM s.envs.size "mergeSort" = some (.object msL) := by
      rw [lookupVar_outer heM (by rw [hRMv]; rfl) (by rw [hRMu]; rfl) hRMo hmenv]
      exact lookupVar_extends hxM henv.mergeSort
    have haM := ha.extends hxM
    have hapM : σM.intrinsics.arrayPrototype < σM.objs.size := hwM.arrayPrototype_lt
    have hfenvM : s.envs.size < σM.envs.size := lt_of_env? heM
    -- `const left = mergeSort(xs.slice(0, mid));`
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
      (evalNamed_expr (by simp) (by simp) (evalExpr_call_ident hmsM (evalArgs_total (evalElems_expr
        (evalExpr_call_slice (vs := [.number ⟨0⟩, .number (.ofNat (xs.size / 2))]) (a := 0) hwM
          (by simp [evalPure, hxsM]) haM (by simp [evalPureArgs, evalPure, hmidM])
          (by simp [arg, number_zero]) (by omega) (Or.inr ⟨xs.size / 2, rfl, by omega, rfl⟩)
          (evalElems_nil ?_)))))))))
    have hslice1 : xs.extract (min 0 xs.size) (min (xs.size / 2) xs.size) = xs.extract 0 (xs.size / 2) := by
      rw [Nat.min_eq_left (Nat.zero_le _), Nat.min_eq_left (by omega)]
    simp only [hslice1, List.map_cons, List.map_nil, Option.getD_some]
    have hwS := hwM.pushObj (o := numberArray σM.intrinsics.arrayPrototype (xs.extract 0 (xs.size / 2)))
      (ObjWF.numberArray hapM (by simp; omega))
    have hxS' : Extends σM
        ({ σM with objs := σM.objs.push (numberArray σM.intrinsics.arrayPrototype (xs.extract 0 (xs.size / 2))) } : State) := Extends.pushObj _
    generalize hσS :
        ({ σM with objs := σM.objs.push (numberArray σM.intrinsics.arrayPrototype (xs.extract 0 (xs.size / 2))) } : State)
        = σS at hwS hxS' ⊢
    have hdS : DenseNumbers σS σM.objs.size (xs.extract 0 (xs.size / 2)) := by
      rw [← hσS]; simp [DenseNumbers]
    refine ⟨(henv.mergeSortClosure.extends (hxM.trans hxS')).callable, ?_⟩
    have hih := ih (xs.size / 2) (by omega) (xs.extract 0 (xs.size / 2)) (by simp; omega) hwS
      (henv.extends (hxM.trans hxS')) hdS
    refine Total.mono hih ?_ (fun _ _ h => h.elim)
    rintro v σL1 ⟨outL, rfl, hdL, -, hwL1, hxL1⟩
    have heL1 : σL1.env? s.envs.size = some RM := by
      rw [hxL1.env _ (by rw [← hσS]; exact hfenvM), ← hσS]; exact heM
    refine bindIdent_world hw (hxM.trans (hxS'.trans hxL1)) hwL1 (Nat.le_refl _) heL1
      (by rw [hRMv]; rfl) (lt_of_obj? hdL) ?_
    intro σL hwL hxL hobjsL hintL heL _
    refine evalDecls_nil ?_
    simp only [hRMv, updateVars] at heL
    generalize hRLdef : ({ RM with vars := _ } : EnvRec) = RL at heL
    have hRLv : RL.vars = [("xs", ⟨some (.object xsL), true⟩), ("mid", ⟨some (.number (.ofNat (xs.size / 2))), false⟩),
        ("left", ⟨some (.object outL), false⟩), ("right", ⟨none, false⟩)] := by rw [← hRLdef]; rfl
    have hRLo : RL.outer = some menv := by rw [← hRLdef]; exact hRMo
    have hRLu : RL.unmodelled = ["arguments"] := by rw [← hRLdef]; exact hRMu
    have hdLL : DenseNumbers σL outL (mergeSort (xs.extract 0 (xs.size / 2))) := by
      unfold DenseNumbers at hdL ⊢; rw [show σL.obj? outL = σL1.obj? outL by simp [State.obj?, hobjsL], hdL, hintL]
    have hxsL : lookupVar σL s.envs.size "xs" = some (.object xsL) := by
      rw [lookupVar_of_env heL (by rw [hRLv]; rfl), hRLv]; rfl
    have hmidL : lookupVar σL s.envs.size "mid" = some (.number (.ofNat (xs.size / 2))) := by
      rw [lookupVar_of_env heL (by rw [hRLv]; rfl), hRLv]; rfl
    have hmsL : lookupVar σL s.envs.size "mergeSort" = some (.object msL) := by
      rw [lookupVar_outer heL (by rw [hRLv]; rfl) (by rw [hRLu]; rfl) hRLo hmenv]
      exact lookupVar_extends hxL henv.mergeSort
    have haL := ha.extends hxL
    have hapL : σL.intrinsics.arrayPrototype < σL.objs.size := hwL.arrayPrototype_lt
    have hfenvL : s.envs.size < σL.envs.size := lt_of_env? heL
    -- `const right = mergeSort(xs.slice(mid));`
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
      (evalNamed_expr (by simp) (by simp) (evalExpr_call_ident hmsL (evalArgs_total (evalElems_expr
        (evalExpr_call_slice (vs := [.number (.ofNat (xs.size / 2))]) (a := xs.size / 2) hwL
          (by simp [evalPure, hxsL]) haL (by simp [evalPureArgs, evalPure, hmidL])
          rfl (by omega) (Or.inl ⟨rfl, rfl⟩) (evalElems_nil ?_)))))))))
    have hslice2 : xs.extract (min (xs.size / 2) xs.size) xs.size = xs.extract (xs.size / 2) xs.size := by
      rw [Nat.min_eq_left (by omega)]
    simp only [hslice2, List.map_cons, List.map_nil, Option.getD_some]
    have hwS2 := hwL.pushObj (o := numberArray σL.intrinsics.arrayPrototype (xs.extract (xs.size / 2) xs.size))
      (ObjWF.numberArray hapL (by simp; omega))
    have hxS2' : Extends σL
        ({ σL with objs := σL.objs.push (numberArray σL.intrinsics.arrayPrototype (xs.extract (xs.size / 2) xs.size)) } : State) :=
      Extends.pushObj _
    generalize hσS2 :
        ({ σL with objs := σL.objs.push (numberArray σL.intrinsics.arrayPrototype (xs.extract (xs.size / 2) xs.size)) } : State)
        = σS2 at hwS2 hxS2' ⊢
    have hdS2 : DenseNumbers σS2 σL.objs.size (xs.extract (xs.size / 2) xs.size) := by
      rw [← hσS2]; simp [DenseNumbers]
    refine ⟨(henv.mergeSortClosure.extends (hxL.trans hxS2')).callable, ?_⟩
    have hih2 := ih (xs.size - xs.size / 2) (by omega) (xs.extract (xs.size / 2) xs.size) (by simp) hwS2
      (henv.extends (hxL.trans hxS2')) hdS2
    refine Total.mono hih2 ?_ (fun _ _ h => h.elim)
    rintro v σR1 ⟨outR, rfl, hdR, -, hwR1, hxR1⟩
    have heR1 : σR1.env? s.envs.size = some RL := by
      rw [hxR1.env _ (by rw [← hσS2]; exact hfenvL), ← hσS2]; exact heL
    refine bindIdent_world hw (hxL.trans (hxS2'.trans hxR1)) hwR1 (Nat.le_refl _) heR1
      (by rw [hRLv]; rfl) (lt_of_obj? hdR) ?_
    intro σR hwR hxR hobjsR hintR heR _
    refine evalDecls_nil ?_
    simp only [hRLv, updateVars] at heR
    generalize hRRdef : ({ RL with vars := _ } : EnvRec) = RR at heR
    have hRRv : RR.vars = [("xs", ⟨some (.object xsL), true⟩), ("mid", ⟨some (.number (.ofNat (xs.size / 2))), false⟩),
        ("left", ⟨some (.object outL), false⟩), ("right", ⟨some (.object outR), false⟩)] := by rw [← hRRdef]; rfl
    have hRRo : RR.outer = some menv := by rw [← hRRdef]; exact hRLo
    have hRRu : RR.unmodelled = ["arguments"] := by rw [← hRRdef]; exact hRLu
    have hleftR : lookupVar σR s.envs.size "left" = some (.object outL) := by
      rw [lookupVar_of_env heR (by rw [hRRv]; rfl), hRRv]; rfl
    have hrightR : lookupVar σR s.envs.size "right" = some (.object outR) := by
      rw [lookupVar_of_env heR (by rw [hRRv]; rfl), hRRv]; rfl
    have hmergeR : lookupVar σR s.envs.size "merge" = some (.object mergeL) := by
      rw [lookupVar_outer heR (by rw [hRRv]; rfl) (by rw [hRRu]; rfl) hRRo hmenv]
      exact lookupVar_extends hxR henv.merge
    have hdRR : DenseNumbers σR outR (mergeSort (xs.extract (xs.size / 2) xs.size)) := by
      unfold DenseNumbers at hdR ⊢; rw [show σR.obj? outR = σR1.obj? outR by simp [State.obj?, hobjsR], hdR, hintR]
    have hdLR : DenseNumbers σR outL (mergeSort (xs.extract 0 (xs.size / 2))) := by
      have hx : Extends σL σR1 := hxS2'.trans hxR1
      unfold DenseNumbers at hdLL ⊢
      rw [show σR.obj? outL = σR1.obj? outL by simp [State.obj?, hobjsR], hx.obj _ (lt_of_obj? hdLL), hdLL,
        hintR, hx.intrinsics]
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_call_ident hmergeR
      (evalArgs_pure (vs := [.object outL, .object outR]) (by simp [evalPureArgs, evalPure, hleftR, hrightR])
        ⟨(henv.mergeClosure.extends hxR).callable, ?_⟩))))
    have hm := merge_link hwR (henv.extends hxR) hdLR hdRR (by
      rw [mergeSort_size, mergeSort_size]; simp; omega)
    refine Total.mono hm ?_ (fun _ _ h => h.elim)
    rintro v σF ⟨out, rfl, hdF, hfF, hwF, hxF⟩
    have hms : mergeSort xs = merge (mergeSort (xs.extract 0 (xs.size / 2)))
        (mergeSort (xs.extract (xs.size / 2) xs.size)) := by
      rw [mergeSort]; simp [h1]
    refine ⟨out, rfl, by rw [hms]; exact hdF, ⟨fun h => h.elim, fun _ => ?_⟩, hwF, hxR.trans hxF⟩
    exact Nat.le_trans hxR.objs_size hfF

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
NaN. -/
theorem mergeSort_sorts {s : State} {menv : EnvLoc} {msL mergeL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : MergeSortEnv s menv msL mergeL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object msL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      (xs.size ≤ 1 → out = xsL) ∧ (1 < xs.size → s.objs.size ≤ out) ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, h1, h2, hw', hx⟩ := mergeSort_call hw henv ha
  exact ⟨k₀, out, s', mergeSort xs, hk, hd, mergeSort_sorted hn, mergeSort_perm xs, h1, h2, hw', hx⟩

end Sorting
