import Layered.Check.EnvOKSteps

/-!
# Checking Dependencies and Validating a Block

`Input::check_dependencies` (`parse.rs:1630-1826`) only marks visited expressions and records
dependency edges: it keeps the environment and the terms. `inductive::validate_all`
(`inductive.rs:820-836`) validates the row of every name of the block, so each such row whose name is
reserved is safe.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

open Lean Elab Tactic Meta in
/-- Split a bound value of a product type into its components. -/
partial def unwindDestruct (x : Ident) : TacticM Unit := withMainContext do
  let ty ← whnfR (← instantiateMVars (← getLocalDeclFromUserName x.getId).type)
  if ty.isAppOf ``Prod then
    let a := mkIdent (← mkFreshUserName `a)
    let b := mkIdent (← mkFreshUserName `b)
    evalTactic (← `(tactic| obtain ⟨$a, $b⟩ := $x:ident))
    unwindDestruct a
    unwindDestruct b

open Lean Elab Tactic Meta in
/-- Reduce `uncurry f p` in `h`, naming the components of `p` when it is not a pair. -/
def unwindUncurry (h : Ident) (u : Expr) : TacticM Unit := do
  let p := u.getArg! 4
  if !p.isAppOf ``Prod.mk then
    let v := mkIdent (← mkFreshUserName `v)
    let e := mkIdent (← mkFreshUserName `e)
    let ps ← Term.exprToSyntax p
    evalTactic (← `(tactic| generalize $e:ident : $ps = $v:ident at $h:ident))
    unwindDestruct v
  evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair] at $h:ident))

open Lean Elab Tactic Meta in
/-- Reduce or split a branch `m` of `h`: a match with a single alternative (a tuple pattern) on a
computed value names the value's components and reduces; any other branch is split. -/
def unwindBranch (h : Ident) (m : Expr) : TacticM Unit := do
  if let some app ← matchMatcherApp? m then
    if app.alts.size == 1 then
      for d in app.discrs do
        unless d.isAppOf ``Prod.mk || d.isFVar do
          let v := mkIdent (← mkFreshUserName `v)
          let e := mkIdent (← mkFreshUserName `e)
          let ds ← Term.exprToSyntax d
          evalTactic (← `(tactic| generalize $e:ident : $ds = $v:ident at $h:ident))
          unwindDestruct v
        if d.isFVar then
          let some ldecl := (← getLCtx).find? d.fvarId! | pure ()
          unwindDestruct (mkIdent ldecl.userName)
      evalTactic (← `(tactic| simp only at $h:ident))
      return
  if m.isAppOf ``ite || m.isAppOf ``dite then
    evalTactic (← `(tactic| first
      | simp only [↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
          dite_true, dite_false] at $h:ident
      | split at $h:ident))
  else
    evalTactic (← `(tactic| first | simp only at $h:ident | split at $h:ident))

open Lean Elab Tactic Meta in
/-- The function a lemma's last hypothesis `f .. = ok ..` is about. -/
def unwindLemmaHead (n : Name) : TacticM (Option Name) := do
  let c ← realizeGlobalConstNoOverloadCore n
  let ty := (← getConstInfo c).type
  forallTelescopeReducing ty fun xs _ => do
    let some x := xs.back? | return none
    let some (_, l, _) := (← instantiateMVars (← inferType x)).eq? | return none
    return l.consumeMData.getAppFn.constName?

open Lean Elab Tactic Meta in
/-- One step of decomposing an accepted call `h : e = ok v`: reduce or reassociate a bind of a value
or of a bind, split a bound or outer branch, or bind an opaque first step and split the bound value
into its components; fails once `e` is a value or an opaque call. -/
def unwindStepCore (h : Ident) (lems : Array Ident) (ty : Expr) : TacticM Unit := withMainContext do
  let some (_, lhs, _) := ty.eq? | throwError "unwind: not an equation"
  let lhs := lhs.consumeMData
  if lhs.isAppOf ``Aeneas.Std.uncurry then
    unwindUncurry h lhs
  else if lhs.getAppFn.isLambda || lhs.isLet then
    evalTactic (← `(tactic| beta_reduce at $h:ident))
    evalTactic (← `(tactic| try dsimp only at $h:ident))
  else if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    if x.isAppOf ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| simp only [bind_ok, bind_tc_ok] at $h:ident))
    else if x.isAppOf ``Aeneas.Std.uncurry then
      unwindUncurry h x
    else if x.isAppOf ``Bind.bind || x.isAppOf ``Aeneas.Std.bind then
      evalTactic (← `(tactic| simp only [bind_assoc_eq, Aeneas.Std.bind_assoc] at $h:ident))
    else if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then
      unwindBranch h x
    else
      let v := mkIdent (← mkFreshUserName `v)
      let hv := mkIdent (← mkFreshUserName `hv)
      evalTactic (← `(tactic| obtain ⟨$v, $hv, $h:ident⟩ := bind_eq_ok $h:ident))
      withMainContext do
        let hvTy ← instantiateMVars (← getLocalDeclFromUserName hv.getId).type
        let head := hvTy.eq?.bind fun (_, l, _) => l.consumeMData.getAppFn.constName?
        for lem in lems do
          if head.isSome && (← unwindLemmaHead lem.getId) == head then
            evalTactic (← `(tactic| have := $lem $hv))
      unwindDestruct v
  else if lhs.isAppOf ``Aeneas.Std.Result.ok then
    throwError "unwind: value"
  else
    unwindBranch h lhs

open Lean Elab Tactic Meta in
/-- One step of `unwind`. -/
elab "unwind_step " h:ident lems:ident* : tactic => withMainContext do
  unwindStepCore h lems (← instantiateMVars (← getLocalDeclFromUserName h.getId).type)

open Lean Elab Tactic Meta in
/-- Clear the recorded steps `e = ok v` of an unwound call. -/
elab "clear_steps" : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    if let some (_, _, r) := (← instantiateMVars ld.type).eq? then
      if r.consumeMData.isAppOf ``Aeneas.Std.Result.ok then
        try liftMetaTactic1 fun g => g.clear ld.fvarId catch _ => pure ()

/-- Decompose an accepted call down to the values it returns, recording what the lemmas listed after `using` say
about each opaque step. -/
syntax "unwind " ident (" using " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| unwind $h:ident) => `(tactic| repeat' unwind_step $h:ident)
  | `(tactic| unwind $h:ident using [$ls,*]) => `(tactic| repeat' unwind_step $h:ident $(ls.getElems)*)

theorem string_literal_support_frame {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)

theorem mark_dependency_frame {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self')) : self'.env = self.env ∧ self'.t = self.t := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)

theorem check_dependencies_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact string_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1⟩ := ih _ _ _ h
       first
         | exact ⟨e1, t1⟩
         | (obtain ⟨e2, t2⟩ := string_literal_support_frame ‹_›; exact ⟨e1.trans e2, t1.trans t2⟩))

theorem check_dependencies_for_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact string_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1⟩ := ih _ _ _ _ _ h
       first
         | exact ⟨e1, t1⟩
         | (obtain ⟨e2, t2⟩ := string_literal_support_frame ‹_›; exact ⟨e1.trans e2, t1.trans t2⟩))

private theorem check_dependencies_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t :=
  check_dependencies_loop_frame _ _ _ h

private theorem check_dependencies_for_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t :=
  check_dependencies_for_loop_frame _ _ _ _ _ h

/-- `Input::check_dependencies` keeps the environment and the terms. -/
theorem check_dependencies_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = ok (r, self')) : self'.env = self.env ∧ self'.t = self.t := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for parse.Input.check_dependencies_loop
    parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_frame, check_dependencies_loop_frame', check_dependencies_for_loop_frame']
  all_goals (cases Result.ok_injective h; clear_steps; simp_all only [and_self, not_true_eq_false])

/-- Every reserved text has a reserved shape. -/
theorem reserved_shape_reserved {x : Str} (hx : x ∈ reservedTexts) :
    ∃ p, builtins.reserved_shape x = ok (some p) := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a reserved shape only
when it is safe. -/
theorem validate_shape_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {p : Usize × builtins.Shape}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names
      (UScalar.cast .Usize d.name) = ok nm)
    (hs : builtins.reserved_shape nm = ok (some p))
    (h : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname, alloc.sync.Arc.as_ref, hs] at h
  obtain ⟨q, _, h⟩ := bind_eq_ok h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
  have : sh = Sum.inl (some p) := by
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
    · simp only [↓reduceIte] at hsh
      exact (Result.ok_injective hsh).symm
  subst this
  cases hu : d.unsafe_ <;> cases hp : d.«partial»
  · exact ⟨rfl, rfl⟩
  all_goals
    simp only [hu, hp, ↓reduceIte, Bool.false_eq_true] at h
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

theorem validate_rules_frame {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        ok res → (∀ inp', res = Sum.inl inp' → inp'.env = input.env) ∧
          (∀ q, res = Sum.inr q → q.1 ≠ .Ok ()) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h
  unwind h using [check_dependencies_frame]
  all_goals first
    | (cases Result.ok_injective h; simp)
    | (obtain ⟨h1, h2⟩ := ih _ _ _ h
       exact ⟨fun inp' hres => (h1 inp' hres).trans ‹_ ∧ _›.1, h2⟩)

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and the row of every
name it validates exists and is safe when its name is reserved. -/
theorem validate_all_loop_safe {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = ok res → res.1 = .Ok () →
      EnvRows inp.env rows → InMemoryArenaWF inp.env.names →
      res.2.env = inp.env ∧ ∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
          d.unsafe_ = false ∧ d.«partial» = false := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hnw
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨rfl, by simp [hrem]⟩
  rename_i x xs hrem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hx := hrows.map x
  unfold lookupDeclInMap at hx
  rw [hx] at ho1
  cases Result.ok_injective ho1
  cases hrx : rows x with
  | none =>
    simp only [hrx, core.option.Option.ok_or_else] at h
    unwind h
    all_goals (cases Result.ok_injective h; cases hok)
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hf1 := (check_dependencies_frame hdep).1
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok _ =>
  try dsimp only at h
  obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
  have hskr : ∀ q, sk = Sum.inr q → q.1 ≠ .Ok () := by
    intro q hq
    subst hq
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk
        exact (validate_rules_frame _ _ _ hs1).2 _ rfl
    · cases Result.ok_injective hsk
  have hsk' : ∀ p, sk = Sum.inl p → p.1.env = inp.env := by
    intro p hp
    subst hp
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        exact ((validate_rules_frame _ _ _ hs1).1 _ rfl).trans hf1
      · cases Result.ok_injective hsk
    · cases Result.ok_injective hsk
      exact hf1
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    have he2 : input2.env = inp.env := hsk' _ rfl
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    try dsimp only at h
    have hiter : iter2 = ⟨xs⟩ := by
      split at hsk
      · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
        obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk; rfl
        · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk; rfl
    subst hiter
    obtain ⟨hres, hrest⟩ := ih _ _ _ h hok (by simpa [he2] using hrows) (by simpa [he2] using hnw)
    refine ⟨hres.trans he2, fun n hn => ?_⟩
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · refine ⟨val, hrx, fun text hc ht => ?_⟩
      obtain ⟨p, hp⟩ := reserved_shape_reserved ht
      have hname := hrows.names n val hrx
      refine validate_shape_safe (nm := text) ?_ hp hval
      rw [he2]
      exact arena_index_of_cell hnw (by rw [Layered.Terms.cast_usize_val, hname]; exact hc)
    · obtain ⟨d, hd, hs⟩ := hrest n hn
      exact ⟨d, hd, fun text hc ht => hs text (by simpa [he2] using hc) ht⟩
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and every name of
`used` has a row, which is safe when its name is reserved. -/
theorem validate_all_safe {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hnw : InMemoryArenaWF inp.env.names) :
    inp'.env = inp.env ∧ ∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
        d.unsafe_ = false ∧ d.«partial» = false := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨he, hs⟩ := validate_all_loop_safe _ _ _ h rfl hrows hnw
  exact ⟨he, fun n hn => hs n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩
#print axioms check_dependencies_frame
#print axioms validate_all_safe

end Layered.Check
