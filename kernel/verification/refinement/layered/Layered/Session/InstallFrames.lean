import Layered.Session.Flush
import Layered.Check.InstallFrame

/-!
# The root flag and fingerprint caches across declaration checking

The checking passes inside `install` (dependency marking, string literal support, universe scope, uninterpreted expressions, the context capture) never write the root flag or the fingerprint caches; only `fingerprint_of` writes the caches.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `b` has the root flag and fingerprint caches of `a`. -/
def RootFp (b a : parse.Input) : Prop := b.root = a.root ∧ b.fingerprints = a.fingerprints

theorem RootFp.refl (a : parse.Input) : RootFp a a := ⟨rfl, rfl⟩

theorem RootFp.trans {a b c : parse.Input} (h₁ : RootFp c b) (h₂ : RootFp b a) : RootFp c a :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem string_literal_support_rootFp {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact RootFp.refl _)

theorem mark_dependency_rootFp {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) : RootFp self' self := by
  unfold parse.Input.mark_dependency at h
  unwind h
  all_goals (cases Result.ok_injective h; exact RootFp.refl _)

theorem check_dependencies_loop_rootFp :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok res → RootFp res.2.1 self := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo self res h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact RootFp.refl _ | exact string_literal_support_rootFp ‹_›)
    | (have h1 := ih _ _ _ h
       first
         | exact h1
         | exact h1.trans (string_literal_support_rootFp ‹_›))

theorem check_dependencies_for_loop_rootFp :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res → RootFp res.2.1 self := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self owner job res h
  unwind h using [string_literal_support_rootFp]
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true])
    | (have h1 := ih _ _ _ _ _ h; clear_steps; simp_all only [RootFp, and_true])

theorem check_dependencies_loop_rootFp' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = Result.ok res) : RootFp res.2.1 self :=
  check_dependencies_loop_rootFp _ _ _ h

theorem check_dependencies_for_loop_rootFp' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = Result.ok res) : RootFp res.2.1 self :=
  check_dependencies_for_loop_rootFp _ _ _ _ _ h

theorem check_dependencies_rootFp {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_dependencies parse.Input.check_dependencies_for
    parse.Input.check_dependencies_loop parse.Input.check_dependencies_for_loop at h
  unwind h using [mark_dependency_rootFp, check_dependencies_loop_rootFp', check_dependencies_for_loop_rootFp']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true, not_true_eq_false])

theorem check_dependencies_for_rootFp {self self' : parse.Input} {e job_idx : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e job_idx = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_dependencies_for parse.Input.check_dependencies_for_loop at h
  unwind h using [check_dependencies_for_loop_rootFp']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true, not_true_eq_false])

theorem check_uninterpreted_expr_loop0_rootFp (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = Result.ok res →
      RootFp (litOut res) self := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  unwind h using [string_literal_support_rootFp, check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h; clear_steps; simp_all only [litOut, ueOut, RootFp, and_true])
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [litOut, ueOut, RootFp, and_true])

theorem check_uninterpreted_expr_rootFp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_uninterpreted_expr self root params scope rejects_unsafe = Result.ok (r, self')) :
    RootFp self' self := by
  unfold parse.Input.check_uninterpreted_expr at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact RootFp.refl _)
    | (cases Result.ok_injective h
       exact check_uninterpreted_expr_loop0_rootFp params scope root rejects_unsafe _ _ _ _ _ ‹_›)

theorem params_within_fast_rootFp {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = Result.ok (b, self')) : RootFp self' self := by
  have hr := params_within_fast_frame h
  exact ⟨by rw [← hr]; rfl, by rw [← hr]; rfl⟩

theorem check_universe_scope_rootFp {self self' : parse.Input}
    {root : U32} {params : Slice U32} {nm : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_universe_scope self root params nm = Result.ok (r, self')) : RootFp self' self := by
  unfold parse.Input.check_universe_scope at h
  unwind h using [params_within_fast_rootFp, check_uninterpreted_expr_rootFp]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; clear_steps; simp_all only [RootFp, and_true])

theorem input_context_rootFp {inp out : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok (ctx, out)) : RootFp out inp := by
  obtain ⟨shape, -⟩ := input_context_progress h
  exact ⟨by rw [shape], by rw [shape]⟩

end Layered.Session
