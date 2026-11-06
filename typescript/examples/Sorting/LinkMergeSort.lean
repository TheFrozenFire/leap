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

end Sorting
