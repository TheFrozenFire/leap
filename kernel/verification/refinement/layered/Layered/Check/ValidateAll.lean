import Layered.Check.EnvOKSteps
import Layered.Check.KnownResolutions
import Layered.Check.Unwind

/-!
# Checking Dependencies and Validating a Block

`Input::check_dependencies` (`parse.rs:2352-2476`) only marks visited expressions: it keeps the
environment, the terms and the package verdicts. `inductive::validate_all`
(`inductive.rs:820-836`) validates the row of every name of the block, so each such row whose name is
reserved is safe.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

theorem string_literal_support_frame {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)

theorem mark_dependency_frame {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)

theorem check_dependencies_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact ⟨rfl, rfl, rfl⟩ | exact string_literal_support_frame ‹_›)
    | (obtain ⟨e1, t1, c1⟩ := ih _ _ _ h
       first
         | exact ⟨e1, t1, c1⟩
         | (obtain ⟨e2, t2, c2⟩ := string_literal_support_frame ‹_›
            exact ⟨e1.trans e2, t1.trans t2, c1.trans c2⟩))

theorem check_dependencies_monotonic_loop_frame :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok res →
        res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts := by
  sorry

private theorem check_dependencies_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts := by
  sorry

private theorem check_dependencies_monotonic_loop_frame' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok res) :
    res.2.1.env = self.env ∧ res.2.1.t = self.t ∧ res.2.1.package_verdicts = self.package_verdicts := by
  sorry

/-- `Input::check_dependencies` keeps the environment, the terms and the package verdicts. -/
theorem check_dependencies_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) :
    self'.env = self.env ∧ self'.t = self.t ∧ self'.package_verdicts = self.package_verdicts := by
  sorry

/-- Every reserved text has a reserved shape. -/
theorem reserved_shape_reserved {x : Str} (hx : x ∈ reservedTexts) :
    ∃ p, builtins.reserved_shape x = Result.ok (some p) := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a reserved shape only
when it is safe. -/
theorem validate_shape_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {p : Usize × builtins.Shape}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names
      (UScalar.cast .Usize d.name) = Result.ok nm)
    (hs : builtins.reserved_shape nm = Result.ok (some p))
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  sorry

theorem validate_rules_frame {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → (∀ inp', res = Sum.inl inp' →
          inp'.env = input.env ∧ inp'.t = input.t ∧ inp'.package_verdicts = input.package_verdicts) ∧
          (∀ q, res = Sum.inr q → q.1 ≠ .Ok ()) := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h
  unwind h using [check_dependencies_frame]
  all_goals first
    | (cases Result.ok_injective h; simp)
    | (obtain ⟨h1, h2⟩ := ih _ _ _ h
       obtain ⟨fe, ft, fc⟩ := ‹_ ∧ _ ∧ _›
       exact ⟨fun inp' hres => (h1 inp' hres).imp (·.trans fe) (fun h => h.imp (·.trans ft) (·.trans fc)), h2⟩)

/-- The term stores `builtins::validate` (`builtins.rs:68-137`) leaves after a sequence of calls. -/
inductive ValidateChain : term.Terms → term.Terms → Prop
  | refl (t : term.Terms) : ValidateChain t t
  | step {t t' t'' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} :
      builtins.validate t ev ctx d = Result.ok (r, t') → ValidateChain t' t'' → ValidateChain t t''

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and the row of every
name it validates exists and is safe when its name is reserved. -/
theorem validate_all_loop_safe {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → ArenaWF inp.env.names →
      res.2.env = inp.env ∧ res.2.package_verdicts = inp.package_verdicts ∧ ValidateChain inp.t res.2.t ∧
      (∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
          d.unsafe_ = false ∧ d.«partial» = false) ∧
      ∀ n ∈ it.remaining, ∃ d, rows n = some d ∧
        ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t inp.env ctx d = Result.ok (.Ok (), t') := by
  sorry

/-- `inductive::validate_all` (`inductive.rs:820-836`) keeps the environment, and every name of
`used` has a row, which is safe when its name is reserved. -/
theorem validate_all_safe {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hnw : ArenaWF inp.env.names) :
    inp'.env = inp.env ∧ inp'.package_verdicts = inp.package_verdicts ∧ ValidateChain inp.t inp'.t ∧
      (∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts →
        d.unsafe_ = false ∧ d.«partial» = false) ∧
      ∀ n ∈ used.map.contents.entries.map Prod.fst, ∃ d, rows n = some d ∧
        ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t inp.env ctx d = Result.ok (.Ok (), t') := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨he, hc, ht, hs, hv⟩ := validate_all_loop_safe _ _ _ h rfl hrows hnw
  exact ⟨he, hc, ht, fun n hn => hs n ((KernelModel.setOrder_perm used).mem_iff.mpr hn),
    fun n hn => hv n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

#print axioms check_dependencies_frame
#print axioms validate_all_safe

end Layered.Check
