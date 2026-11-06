import JS.Logic
import Sorting.Programs
import Sorting.Proofs

/-!
# `sorting/sort.ts` agrees with its shallow model
-/

namespace Sorting

open JS JS.Logic
open JSString (ofString)

/-- The declaration of `insert` in `sorting/sort.ts`. -/
def insertFn : JS.Function := match sort.module.body with
  | [.funDecl _ f, _] => f
  | _ => default

/-- The declaration of `sort` in `sorting/sort.ts`. -/
def sortFn : JS.Function := match sort.module.body with
  | [_, .funDecl _ f] => f
  | _ => default

def insertBody : List Stmt := match insertFn with | .mk _ _ _ b _ => b
def sortBody : List Stmt := match sortFn with | .mk _ _ _ b _ => b

theorem sort_module_body : sort.module.body = [.funDecl "insert" insertFn, .funDecl "sort" sortFn] := rfl
theorem insertFn_eq : insertFn = .mk (some "insert") [.ident "x", .ident "xs"] none insertBody .normal := rfl
theorem sortFn_eq : sortFn = .mk (some "sort") [.ident "xs"] none sortBody .normal := rfl

/-- The module environment of `sorting/sort.ts`: `insert` and `sort` are bound to closures of
their declarations over it. -/
structure SortEnv (s : State) (menv : EnvLoc) (insL sortL : Loc) : Prop where
  insert : lookupVar s menv "insert" = some (.object insL)
  sort : lookupVar s menv "sort" = some (.object sortL)
  insertClosure : ClosureAt s insL insertFn menv
  sortClosure : ClosureAt s sortL sortFn menv

theorem SortEnv.extends {s s' : State} {menv : EnvLoc} {insL sortL : Loc} (hx : Extends s s')
    (h : SortEnv s menv insL sortL) : SortEnv s' menv insL sortL :=
  ⟨lookupVar_extends hx h.insert, lookupVar_extends hx h.sort, h.insertClosure.extends hx,
    h.sortClosure.extends hx⟩

theorem insert_simple {c : Closure} (hcode : c.code = .function insertFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["x", "xs"] insertBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, insertFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem sort_simple {c : Closure} (hcode : c.code = .function sortFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["xs"] sortBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, sortFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem insertBody_lexical : lexicalNames insertBody = [("head", false), ("tail", false)] := rfl
theorem sortBody_lexical : lexicalNames sortBody = [("head", false), ("tail", false)] := rfl

theorem insert_size (x : Number) (xs : Array Number) : (insert x xs).size = xs.size + 1 := by
  have := (insert_perm x xs).length_eq
  simpa using this

theorem sort_size (xs : Array Number) : (sort xs).size = xs.size := by
  have := (sort_perm xs).length_eq
  simpa using this

/-- `insert(x, xs)` returns a new array holding `insert x xs`. -/
theorem insert_link : ∀ (n : Nat) (xs : Array Number), xs.size = n →
    ∀ {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {x : Number},
    World s → SortEnv s menv insL sortL → DenseNumbers s xsL xs → xs.size < 2^32 - 1 →
    Total (callFunction · (.object insL) .undefined [.number x, .object xsL])
      (ReturnsNumbers s (insert x xs) (s.objs.size ≤ ·)) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn s menv insL sortL xsL x hw henv ha hsz
  obtain ⟨o, c, ho, hk, hcode, hcenv, hkind⟩ := henv.insertClosure
  refine callFunction_closure ho hk (insert_simple hcode hkind) ?_
  rw [insertBody_lexical]
  generalize hRdef : callEnvRec c insL .undefined ["x", "xs"] [.number x, .object xsL]
    [("head", false), ("tail", false)] = R
  have hRv : R.vars = [("x", ⟨some (.number x), true⟩), ("xs", ⟨some (.object xsL), true⟩),
      ("head", ⟨none, false⟩), ("tail", ⟨none, false⟩)] := by subst hRdef; rfl
  have hRo : R.outer = some menv := by subst hRdef; simp [callEnvRec, hcenv]
  have hRu : R.unmodelled = ["arguments"] := by subst hRdef; rfl
  have hR := env?_top (s := s) (R := R)
  have ha1 : DenseNumbers { s with envs := s.envs.push R } xsL xs := ha
  have hxs : lookupVar { s with envs := s.envs.push R } s.envs.size "xs" = some (.object xsL) := by
    rw [lookupVar_of_env hR (by rw [hRv]; rfl), hRv]; rfl
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure (v := .bool (decide (xs.size = 0))) ?_ ?_)))
  · simp [evalPure, hxs, getMemberP_length ha1, binaryP, isStrictlyEqual, number_zero,
      Number.equal_ofNat (show xs.size ≤ 2^53 by omega) (show 0 ≤ 2^53 by omega)]
  have hxv : lookupVar { s with envs := s.envs.push R } s.envs.size "x" = some (.number x) := by
    rw [lookupVar_of_env hR (by rw [hRv]; rfl), hRv]; rfl
  have hl := lt_of_obj? ho
  have hw1 : World { s with envs := s.envs.push R } := hw.pushEnv (by
    subst hRdef; exact EnvWF.callEnvRec (hw.closure_env ho hk) hl trivial (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro a (rfl | rfl)
      · trivial
      · exact lt_of_obj? ha))
  have hx1 : Extends s { s with envs := s.envs.push R } := Extends.pushEnv R
  simp only [toBoolean]
  by_cases h0 : xs.size = 0
  · simp only [h0, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (evalExpr_array (evalElems_expr
      (Total.evalPure (v := .number x) (by simp [evalPure, hxv]) (evalElems_nil ?_)))))
    refine ReturnsNumbers.ofLiteral hw1 hx1 ?_ ?_ (by simp)
    · rw [insert]; simp [h0]
    · rw [insert]; simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmenv : menv < s.envs.size := hcenv ▸ hw.closure_env ho hk
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
      (evalNamed_expr (by simp) (by simp) (Total.evalPure (v := .object xsL) (by simp [evalPure, hxs]) ?_)))))
    refine bindHeadRest_numbers hw hx1 hw1 (Nat.le_refl _) hR (by rw [hRv]; rfl) (by rw [hRv]; rfl) ha1
      (by omega) ?_
    intro s2 hw2 hx2 hsz2 htail hR2
    refine evalDecls_nil ?_
    simp only [hRv, updateVars] at hR2
    generalize hR2def : ({ R with vars := _ } : EnvRec) = R2 at hR2
    have hR2v : R2.vars = [("x", ⟨some (.number x), true⟩), ("xs", ⟨some (.object xsL), true⟩),
        ("head", ⟨some (.number xs[0]!), false⟩), ("tail", ⟨some (.object s.objs.size), false⟩)] := by
      rw [← hR2def]; rfl
    have hR2o : R2.outer = some menv := by rw [← hR2def]; exact hRo
    have hR2u : R2.unmodelled = ["arguments"] := by rw [← hR2def]; exact hRu
    have hlook : ∀ y, (R2.vars.lookup y).isSome → lookupVar s2 s.envs.size y = (R2.vars.lookup y).bind (·.value) :=
      fun y hy => lookupVar_of_env hR2 hy
    have hxv2 : lookupVar s2 s.envs.size "x" = some (.number x) := by
      rw [hlook "x" (by rw [hR2v]; rfl), hR2v]; rfl
    have hxs2 : lookupVar s2 s.envs.size "xs" = some (.object xsL) := by
      rw [hlook "xs" (by rw [hR2v]; rfl), hR2v]; rfl
    have hhead2 : lookupVar s2 s.envs.size "head" = some (.number xs[0]!) := by
      rw [hlook "head" (by rw [hR2v]; rfl), hR2v]; rfl
    have htail2 : lookupVar s2 s.envs.size "tail" = some (.object s.objs.size) := by
      rw [hlook "tail" (by rw [hR2v]; rfl), hR2v]; rfl
    have hins2 : lookupVar s2 s.envs.size "insert" = some (.object insL) := by
      rw [lookupVar_outer hR2 (by rw [hR2v]; rfl) (by rw [hR2u]; rfl) hR2o hmenv]
      exact lookupVar_extends hx2 henv.insert
    have hne : 0 < xs.size := by omega
    have h0' : xs[0]! = xs[0] := by simp [hne]
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_cond
      (Total.evalPure (v := .bool (Number.lessThan xs[0]! x == some false))
        (by simp [evalPure, hxv2, hhead2, binaryP]) ?_))))
    simp only [toBoolean]
    by_cases hle : Number.lessThan xs[0]! x = some false
    · simp only [hle, BEq.rfl, ↓reduceIte]
      refine evalExpr_array (evalElems_expr (Total.evalPure (v := .number x) (by simp [evalPure, hxv2])
        (evalElems_spread (Total.evalPure (v := .object xsL) (by simp [evalPure, hxs2])
          ⟨xsL, xs.map .number, rfl, (ha.extends hx2).arrayVals (by omega), evalElems_nil ?_⟩))))
      refine ReturnsNumbers.ofLiteral hw2 hx2 ?_ ?_ (by simp at hsz2; omega)
      · rw [insert]; simp only [h0, ↓reduceDIte, ← h0', hle, ↓reduceIte]
        apply Array.toList_inj.mp; simp
      · rw [insert]; simp only [h0, ↓reduceDIte, ← h0', hle, ↓reduceIte]; simp; omega
    · have hle' : (Number.lessThan xs[0]! x == some false) = false := by simpa using hle
      simp only [hle', Bool.false_eq_true, ↓reduceIte]
      have hsz2' : s.objs.size < s2.objs.size := by simpa using hsz2
      refine evalExpr_array (evalElems_expr (Total.evalPure (v := .number xs[0]!) (by simp [evalPure, hhead2])
        (evalElems_spread (evalExpr_call_ident hins2 (evalArgs_pure (vs := [.number x, .object s.objs.size])
          (by simp [evalPureArgs, evalPure, hxv2, htail2]) ?_)))))
      refine ⟨(henv.insertClosure.extends hx2).callable, ?_⟩
      have hih := ih (n - 1) (by omega) (xs.extract 1 xs.size) (by simp; omega) (x := x) hw2
        (henv.extends hx2) htail (by simp; omega)
      refine Total.mono hih ?_ (fun _ _ h => h.elim)
      rintro v s3 ⟨out, rfl, hd3, hf3, hw3, hx3⟩
      have hs3 : (insert x (xs.extract 1 xs.size)).size ≤ 2^32 - 1 := hd3.size_le hw3
      refine ⟨out, _, rfl, hd3.arrayVals hs3, evalElems_nil ?_⟩
      have hsz3 : s.objs.size ≤ s3.objs.size := Nat.le_trans (Nat.le_of_lt hsz2') hx3.objs_size
      have hins : insert x xs = #[xs[0]] ++ insert x (xs.extract 1 xs.size) := by
        rw [insert]; simp only [h0, ↓reduceDIte, ← h0', hle, ↓reduceIte]
      refine ReturnsNumbers.ofLiteral hw3 (hx2.trans hx3) ?_ ?_ hsz3
      · rw [hins, ← h0']; apply Array.toList_inj.mp; simp
      · rw [hins]; simp [insert_size]; omega

/-- `sort(xs)` returns a new array holding `sort xs`. -/
theorem sort_link : ∀ (n : Nat) (xs : Array Number), xs.size = n →
    ∀ {s : State} {menv : EnvLoc} {insL sortL xsL : Loc},
    World s → SortEnv s menv insL sortL → DenseNumbers s xsL xs →
    Total (callFunction · (.object sortL) .undefined [.object xsL])
      (ReturnsNumbers s (sort xs) (s.objs.size ≤ ·)) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn s menv insL sortL xsL hw henv ha
  have hsz : xs.size ≤ 2^32 - 1 := ha.size_le hw
  obtain ⟨o, c, ho, hk, hcode, hcenv, hkind⟩ := henv.sortClosure
  refine callFunction_closure ho hk (sort_simple hcode hkind) ?_
  rw [sortBody_lexical]
  generalize hRdef : callEnvRec c sortL .undefined ["xs"] [.object xsL]
    [("head", false), ("tail", false)] = R
  have hRv : R.vars = [("xs", ⟨some (.object xsL), true⟩), ("head", ⟨none, false⟩),
      ("tail", ⟨none, false⟩)] := by subst hRdef; rfl
  have hRo : R.outer = some menv := by subst hRdef; simp [callEnvRec, hcenv]
  have hRu : R.unmodelled = ["arguments"] := by subst hRdef; rfl
  have hR := env?_top (s := s) (R := R)
  have ha1 : DenseNumbers { s with envs := s.envs.push R } xsL xs := ha
  have hxs : lookupVar { s with envs := s.envs.push R } s.envs.size "xs" = some (.object xsL) := by
    rw [lookupVar_of_env hR (by rw [hRv]; rfl), hRv]; rfl
  have hl := lt_of_obj? ho
  have hw1 : World { s with envs := s.envs.push R } := hw.pushEnv (by
    subst hRdef; exact EnvWF.callEnvRec (hw.closure_env ho hk) hl trivial (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro a rfl; exact lt_of_obj? ha))
  have hx1 : Extends s { s with envs := s.envs.push R } := Extends.pushEnv R
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure (v := .bool (decide (xs.size = 0))) ?_ ?_)))
  · simp [evalPure, hxs, getMemberP_length ha1, binaryP, isStrictlyEqual, number_zero,
      Number.equal_ofNat (show xs.size ≤ 2^53 by omega) (show 0 ≤ 2^53 by omega)]
  simp only [toBoolean]
  by_cases h0 : xs.size = 0
  · simp only [h0, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (evalExpr_array (evalElems_nil ?_)))
    refine ReturnsNumbers.ofLiteral hw1 hx1 ?_ ?_ (by simp)
    · rw [sort]; simp [h0]
    · rw [sort]; simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmenv : menv < s.envs.size := hcenv ▸ hw.closure_env ho hk
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_decl (evalDecls_cons (by decide)
      (evalNamed_expr (by simp) (by simp) (Total.evalPure (v := .object xsL) (by simp [evalPure, hxs]) ?_)))))
    refine bindHeadRest_numbers hw hx1 hw1 (Nat.le_refl _) hR (by rw [hRv]; rfl) (by rw [hRv]; rfl) ha1
      (by omega) ?_
    intro s2 hw2 hx2 hsz2 htail hR2
    refine evalDecls_nil ?_
    simp only [hRv, updateVars] at hR2
    generalize hR2def : ({ R with vars := _ } : EnvRec) = R2 at hR2
    have hR2v : R2.vars = [("xs", ⟨some (.object xsL), true⟩),
        ("head", ⟨some (.number xs[0]!), false⟩), ("tail", ⟨some (.object s.objs.size), false⟩)] := by
      rw [← hR2def]; rfl
    have hR2o : R2.outer = some menv := by rw [← hR2def]; exact hRo
    have hR2u : R2.unmodelled = ["arguments"] := by rw [← hR2def]; exact hRu
    have hlook : ∀ y, (R2.vars.lookup y).isSome → lookupVar s2 s.envs.size y = (R2.vars.lookup y).bind (·.value) :=
      fun y hy => lookupVar_of_env hR2 hy
    have hhead2 : lookupVar s2 s.envs.size "head" = some (.number xs[0]!) := by
      rw [hlook "head" (by rw [hR2v]; rfl), hR2v]; rfl
    have htail2 : lookupVar s2 s.envs.size "tail" = some (.object s.objs.size) := by
      rw [hlook "tail" (by rw [hR2v]; rfl), hR2v]; rfl
    have hins2 : lookupVar s2 s.envs.size "insert" = some (.object insL) := by
      rw [lookupVar_outer hR2 (by rw [hR2v]; rfl) (by rw [hR2u]; rfl) hR2o hmenv]
      exact lookupVar_extends hx2 henv.insert
    have hsort2 : lookupVar s2 s.envs.size "sort" = some (.object sortL) := by
      rw [lookupVar_outer hR2 (by rw [hR2v]; rfl) (by rw [hR2u]; rfl) hR2o hmenv]
      exact lookupVar_extends hx2 henv.sort
    have hne : 0 < xs.size := by omega
    have h0' : xs[0]! = xs[0] := by simp [hne]
    have hsz2' : s.objs.size < s2.objs.size := by simpa using hsz2
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_call_ident hins2
      (evalArgs_total (evalElems_expr (Total.evalPure (v := .number xs[0]!) (by simp [evalPure, hhead2])
        (evalElems_expr (evalExpr_call_ident hsort2 (evalArgs_pure (vs := [.object s.objs.size])
          (by simp [evalPureArgs, evalPure, htail2]) ?_)))))))))
    refine ⟨(henv.sortClosure.extends hx2).callable, ?_⟩
    have hih := ih (n - 1) (by omega) (xs.extract 1 xs.size) (by simp; omega) hw2 (henv.extends hx2) htail
    refine Total.mono hih ?_ (fun _ _ h => h.elim)
    rintro v s3 ⟨out, rfl, hd3, hf3, hw3, hx3⟩
    refine evalElems_nil ?_
    simp only [List.map_cons, List.map_nil, Option.getD_some]
    refine ⟨(henv.insertClosure.extends (hx2.trans hx3)).callable, ?_⟩
    have hs3 := hd3.size_le hw3
    have hins := insert_link _ _ rfl (x := xs[0]!) hw3 (henv.extends (hx2.trans hx3)) hd3
      (by rw [sort_size] at hs3 ⊢; simp; omega)
    refine Total.mono hins ?_ (fun _ _ h => h)
    rintro v s4 ⟨out', rfl, hd4, hf4, hw4, hx4⟩
    refine ⟨out', rfl, ?_, ?_, hw4, hx2.trans (hx3.trans hx4)⟩
    · have : sort xs = insert xs[0]! (sort (xs.extract 1 xs.size)) := by
        rw [sort]; simp [h0, h0']
      rw [this]; exact hd4
    · exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt hsz2') hx3.objs_size) hf4

/-- Evaluating `sorting/sort.ts` in a world binds `insert` and `sort` to closures of their
declarations in the new module environment record, and ends in a world that keeps every cell. -/
theorem sort_module {s : State} (hw : World s) :
    ∃ s', Converges (evalModule · sort.module) s (.ok s.envs.size, s') ∧ World s' ∧ Extends s s' ∧
      SortEnv s' s.envs.size s.objs.size (s.objs.size + 2) := by
  obtain ⟨s', hc, hw', hx, -, hb⟩ := evalModule_functions (fs := [("insert", insertFn), ("sort", sortFn)])
    hw sort_module_body (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨_, _, _, _, insertFn_eq⟩
      · exact ⟨_, _, _, _, sortFn_eq⟩)
  obtain ⟨hi1, hi2⟩ := hb 0 (by decide)
  obtain ⟨hs1, hs2⟩ := hb 1 (by decide)
  exact ⟨s', hc, hw', hx, ⟨hi1, hs1, hi2, hs2⟩⟩

/-- The link theorem of `sort`: in every world where `sort` is bound as by module evaluation, a
call on a dense array of Numbers returns, for all sufficiently large fuel, a new array that
represents the shallow `sort` of its elements, keeping every existing cell. -/
theorem sort_call {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {xs : Array Number}
    (hw : World s) (henv : SortEnv s menv insL sortL) (ha : DenseNumbers s xsL xs) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (callFunction k (.object sortL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out (sort xs) ∧ s.objs.size ≤ out ∧ World s' ∧ Extends s s' :=
  (sort_link _ xs rfl hw henv ha).returnsNumbers

/-- The deep `sort` sorts: its result is a sorted permutation of the input when no element is
NaN. -/
theorem sort_sorts {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {xs : Array Number}
    (hw : World s) (henv : SortEnv s menv insL sortL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object sortL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      s.objs.size ≤ out ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, hf, hw', hx⟩ := sort_call hw henv ha
  exact ⟨k₀, out, s', sort xs, hk, hd, sort_sorted hn, sort_perm xs, hf, hw', hx⟩

end Sorting
