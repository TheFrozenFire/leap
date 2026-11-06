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
  ⟨lookupVar_extends hx h.insert, lookupVar_extends hx h.sort, h.insertClosure.kept hx.kept,
    h.sortClosure.kept hx.kept⟩

theorem insert_simple {c : Closure} (hcode : c.code = .function insertFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["x", "xs"] insertBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, insertFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem sort_simple {c : Closure} (hcode : c.code = .function sortFn) (hkind : c.kind = .normal) :
    SimpleFunction c ["xs"] sortBody :=
  ⟨hkind, ⟨_, _, by rw [hcode, sortFn_eq]; rfl⟩, rfl, rfl, by decide, by decide⟩

theorem insert_size (x : JS.Number) (xs : Array JS.Number) : (insert x xs).size = xs.size + 1 := by
  simpa using (insert_perm x xs).length_eq

theorem sort_size (xs : Array JS.Number) : (sort xs).size = xs.size := by
  simpa using (sort_perm xs).length_eq

/-- `insert(x, xs)` returns a new array holding `insert x xs`. -/
theorem insert_link : ∀ (n : Nat) (xs : Array JS.Number), xs.size = n →
    ∀ {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {x : JS.Number},
    World s → SortEnv s menv insL sortL → DenseNumbers s xsL xs → xs.size < 2^32 - 1 →
    Total (callFunction · (.object insL) .undefined [.number x, .object xsL])
      (ReturnsNumbers s (insert x xs) (s.objs.size ≤ ·)) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn s menv insL sortL xsL x hw henv ha hsz
  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.insertClosure
  refine callFunction_frame hw ho hk (insert_simple hcode hkind) trivial (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl)
    · trivial
    · exact lt_of_obj? ha) fun σ hF => ?_
  have hxs : lookupVar σ s.envs.size "xs" = some (.object xsL) := hF.var rfl
  have hx : lookupVar σ s.envs.size "x" = some (.number x) := hF.var rfl
  have haσ := ha.kept hF.ext.kept
  -- `if (xs.length === 0) return [x];`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure
    (v := .bool (decide (xs.size = 0))) ?_ ?_)))
  · simp [evalPure, hxs, haσ.getMemberP_length, binaryP, isStrictlyEqual, number_zero,
      Number.equal_ofNat (show xs.size ≤ 2^53 by omega) (show 0 ≤ 2^53 by omega)]
  simp only [toBoolean]
  by_cases h0 : xs.size = 0
  · simp only [h0, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (hF.array (evalElems_expr
      (Total.evalPure (v := .number x) (by simp [evalPure, hx]) (evalElems_nil
        ⟨[.number x], rfl, hF, by simp [Value.Valid], by simp, fun σ' hF' _ hd =>
          hF'.returnsNumbers (DenseNumbers.of_dense hd ?_) hF.ext.objs_size⟩)))))
    rw [insert]; simp [h0]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hne : 0 < xs.size := by omega
  -- `const [head, ...tail] = xs;`
  refine Frame.declHeadRest hF (v₀ := .number xs[0]) (by decide) rfl rfl (by simp) (by simp)
    (by simp [evalPure, hxs]) haσ.dense (by simp [hne]) fun tl σ hF hk htl hdt => ?_
  have hx : lookupVar σ s.envs.size "x" = some (.number x) := hF.var rfl
  have hxs : lookupVar σ s.envs.size "xs" = some (.object xsL) := hF.var rfl
  have hhead : lookupVar σ s.envs.size "head" = some (.number xs[0]) := hF.var rfl
  have htail : lookupVar σ s.envs.size "tail" = some (.object tl) := hF.var rfl
  have hins : lookupVar σ s.envs.size "insert" = some (.object insL) :=
    (hF.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.insert)
  have haσ := ha.kept hF.ext.kept
  -- `return x <= head ? [x, ...xs] : [head, ...insert(x, tail)];`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_cond
    (Total.evalPure (v := .bool (JS.Number.lessThan xs[0] x == some false))
      (by simp [evalPure, hx, hhead, binaryP]) ?_))))
  simp only [toBoolean]
  by_cases hle : JS.Number.lessThan xs[0] x = some false
  · simp only [hle, BEq.rfl, ↓reduceIte]
    refine hF.array (evalElems_expr (Total.evalPure (v := .number x) (by simp [evalPure, hx])
      (hF.spread (Total.evalPure (v := .object xsL) (by simp [evalPure, hxs])
        ⟨xsL, _, rfl, hF, haσ.dense, fun σ2 hF2 _ => evalElems_nil
          ⟨.number x :: xs.toList.map .number, by simp, hF2, by simp [Value.Valid], by simp; omega,
            fun σ' hF' _ hd => hF'.returnsNumbers (DenseNumbers.of_dense hd ?_) hF2.ext.objs_size⟩⟩))))
    rw [insert]; simp [h0, hle]
  · have hle' : (JS.Number.lessThan xs[0] x == some false) = false := by simpa using hle
    simp only [hle', Bool.false_eq_true, ↓reduceIte]
    refine hF.array (evalElems_expr (Total.evalPure (v := .number xs[0]) (by simp [evalPure, hhead])
      (hF.spread (evalExpr_call_ident hins (evalArgs_pure (vs := [.number x, .object tl])
        (by simp [evalPureArgs, evalPure, hx, htail])
        ⟨(henv.insertClosure.kept (hF.ext.kept)).callable, ?_⟩)))))
    have hih := ih (n - 1) (by omega) (xs.extract 1 xs.size) (by simp; omega) (x := x) hF.world
      (henv.extends hF.ext) (DenseNumbers.of_drop hdt) (by simp; omega)
    refine hih.returnsNumbers_frame hF fun out σ' hF' _ hd _ => ⟨out, _, rfl, hF', hd.dense,
      fun σ2 hF2 _ => evalElems_nil ⟨.number xs[0] :: (insert x (xs.extract 1 xs.size)).toList.map .number,
        by simp, hF2, by simp [Value.Valid], by simp [insert_size]; omega,
        fun σ'' hF'' _ hd' => hF''.returnsNumbers (DenseNumbers.of_dense hd' ?_) hF2.ext.objs_size⟩⟩
    have : insert x xs = #[xs[0]] ++ insert x (xs.extract 1 xs.size) := by rw [insert]; simp [h0, hle]
    rw [this]; simp

/-- `sort(xs)` returns a new array holding `sort xs`. -/
theorem sort_link : ∀ (n : Nat) (xs : Array JS.Number), xs.size = n →
    ∀ {s : State} {menv : EnvLoc} {insL sortL xsL : Loc},
    World s → SortEnv s menv insL sortL → DenseNumbers s xsL xs →
    Total (callFunction · (.object sortL) .undefined [.object xsL])
      (ReturnsNumbers s (sort xs) (s.objs.size ≤ ·)) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn s menv insL sortL xsL hw henv ha
  have hsz := ha.size_le hw
  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.sortClosure
  refine callFunction_frame hw ho hk (sort_simple hcode hkind) trivial
    (by simp only [List.mem_singleton]; rintro a rfl; exact lt_of_obj? ha) fun σ hF => ?_
  have hxs : lookupVar σ s.envs.size "xs" = some (.object xsL) := hF.var rfl
  have haσ := ha.kept hF.ext.kept
  -- `if (xs.length === 0) return [];`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_if (Total.evalPure
    (v := .bool (decide (xs.size = 0))) ?_ ?_)))
  · simp [evalPure, hxs, haσ.getMemberP_length, binaryP, isStrictlyEqual, number_zero,
      Number.equal_ofNat (show xs.size ≤ 2^53 by omega) (show 0 ≤ 2^53 by omega)]
  simp only [toBoolean]
  by_cases h0 : xs.size = 0
  · simp only [h0, decide_true, ↓reduceIte]
    refine evalStmt_labeled (evalLabeled_return (hF.array (evalElems_nil ⟨[], rfl, hF, by simp,
      by simp, fun σ' hF' _ hd => hF'.returnsNumbers (DenseNumbers.of_dense hd ?_) hF.ext.objs_size⟩)))
    rw [sort]; simp [h0]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hne : 0 < xs.size := by omega
  -- `const [head, ...tail] = xs;`
  refine Frame.declHeadRest hF (v₀ := .number xs[0]) (by decide) rfl rfl (by simp) (by simp)
    (by simp [evalPure, hxs]) haσ.dense (by simp [hne]) fun tl σ hF hk htl hdt => ?_
  have hhead : lookupVar σ s.envs.size "head" = some (.number xs[0]) := hF.var rfl
  have htail : lookupVar σ s.envs.size "tail" = some (.object tl) := hF.var rfl
  have hins : lookupVar σ s.envs.size "insert" = some (.object insL) :=
    (hF.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.insert)
  have hsort : lookupVar σ s.envs.size "sort" = some (.object sortL) :=
    (hF.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.sort)
  -- `return insert(head, sort(tail));`
  refine evalStmts_cons (evalStmt_labeled (evalLabeled_return (evalExpr_call_ident hins
    (evalArgs_total (evalElems_expr (Total.evalPure (v := .number xs[0]) (by simp [evalPure, hhead])
      (evalElems_expr (evalExpr_call_ident hsort (evalArgs_pure (vs := [.object tl])
        (by simp [evalPureArgs, evalPure, htail])
        ⟨(henv.sortClosure.kept hF.ext.kept).callable, ?_⟩)))))))))
  have hih := ih (n - 1) (by omega) (xs.extract 1 xs.size) (by simp; omega) hF.world
    (henv.extends hF.ext) (DenseNumbers.of_drop hdt)
  refine hih.returnsNumbers_frame hF fun out σ' hF' _ hd hfresh => evalElems_nil ?_
  refine ⟨(henv.insertClosure.kept hF'.ext.kept).callable, ?_⟩
  have hs' : (sort (xs.extract 1 xs.size)).size < 2^32 - 1 := by rw [sort_size]; simp; omega
  refine Total.mono (insert_link _ _ rfl (x := xs[0]) hF'.world (henv.extends hF'.ext) hd hs')
    (fun v σ'' ⟨out', hv, hd', hf', hw', hx'⟩ => ⟨out', hv, ?_, ?_, hw', hF'.ext.trans hx'⟩)
    (fun _ _ h => h)
  · have : sort xs = insert xs[0] (sort (xs.extract 1 xs.size)) := by rw [sort]; simp [h0]
    rw [this]; exact hd'
  · exact Nat.le_trans hF'.ext.objs_size hf'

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

/-- Evaluating `sorting/sort.ts` in the initial realm ends in a world in which the module
environment binds `insert` and `sort` to closures of their declarations. -/
theorem sort_initial :
    ∃ s', Converges (evalModule · sort.module) initialState (.ok initialState.envs.size, s') ∧ World s' ∧
      SortEnv s' initialState.envs.size initialState.objs.size (initialState.objs.size + 2) := by
  obtain ⟨s', hc, hw, -, he⟩ := sort_module world_initialState
  exact ⟨s', hc, hw, he⟩

/-- The link theorem of `sort`: in every world where `sort` is bound as by module evaluation, a
call on a dense array of Numbers returns, for all sufficiently large fuel, a new array that
represents the shallow `sort` of its elements, keeping every existing cell. -/
theorem sort_call {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : SortEnv s menv insL sortL) (ha : DenseNumbers s xsL xs) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (callFunction k (.object sortL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out (sort xs) ∧ s.objs.size ≤ out ∧ World s' ∧ Extends s s' :=
  (sort_link _ xs rfl hw henv ha).returnsNumbers

/-- The deep `sort` sorts: its result is a new sorted permutation of the input when no element is
NaN. -/
theorem sort_sorts {s : State} {menv : EnvLoc} {insL sortL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (henv : SortEnv s menv insL sortL) (ha : DenseNumbers s xsL xs) (hn : NoNaN xs) :
    ∃ k₀ out s' ys, (∀ k, k₀ ≤ k → run (callFunction k (.object sortL) .undefined [.object xsL]) s =
        (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ Sorted ys ∧ ys.toList.Perm xs.toList ∧
      s.objs.size ≤ out ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, out, s', hk, hd, hf, hw', hx⟩ := sort_call hw henv ha
  exact ⟨k₀, out, s', sort xs, hk, hd, sort_sorted hn, sort_perm xs, hf, hw', hx⟩

end Sorting
