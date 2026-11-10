import Proof.Reader.IndexUpdates
import Proof.Reader.FastPaths

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Dependency traversal changes only its visited-expression bitmap and transactional undo log. -/
def DependencyLoopFrame (before : parse.Input) :
    (parse.Input ⊕ ((core.result.Result Unit error_ast.Error) × parse.Input ×
      alloc.vec.Vec U32 × (alloc.vec.Vec U32 → alloc.vec.Vec U32))) → Prop
  | .inl after => after = { before with dependencies := after.dependencies, dependency_undo := after.dependency_undo }
  | .inr (_, after, _, _) => after = { before with dependencies := after.dependencies, dependency_undo := after.dependency_undo }

macro "dependency_step" h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
  | split at $h:ident
  | (guard_cursor_bind $h
     have hs := bind_eq_ok $h
     clear $h
     obtain ⟨value, hr, $h⟩ := hs))

/-- Every returning dependency-loop branch preserves the complete parsing snapshot. -/
theorem check_dependencies_loop_frame :
    ∀ todo before result,
      parse.Input.check_dependencies_loop todo before = ok result →
      DependencyLoopFrame before result := by
  partial_induct parse.Input.check_dependencies_loop
  intro f ih todo before result h
  dsimp only at h
  repeat' dependency_step h
  all_goals first
  | (have hs := ih _ _ _ h
     cases result <;> simpa only [DependencyLoopFrame] using hs)
  | (cases Result.ok_injective h
     rfl)

/-- Marking a visited expression preserves all state outside dependency bookkeeping. -/
theorem mark_dependency_frame {before : parse.Input} {id : U32} {visited after}
    (h : parse.Input.mark_dependency before id = ok (visited, after)) :
    after = { before with dependencies := after.dependencies, dependency_undo := after.dependency_undo } := by
  unfold parse.Input.mark_dependency at h
  repeat' dependency_step h
  all_goals
    cases Result.ok_injective h
    rfl

/-- Dependency checks preserve terms, names, declarations and queued jobs on success and failure. -/
theorem check_dependencies_frame {before : parse.Input} {id : U32} {result after}
    (h : parse.Input.check_dependencies before id = ok (result, after)) :
    after = { before with dependencies := after.dependencies, dependency_undo := after.dependency_undo } := by
  unfold parse.Input.check_dependencies at h
  repeat' (first
    | (guard_cursor_call h parse.Input.check_dependencies_loop
       have hs := bind_eq_ok h
       clear h
       obtain ⟨out, hr, h⟩ := hs
       have hf := check_dependencies_loop_frame _ _ _ hr
       cases out <;> dsimp only [DependencyLoopFrame] at hf)
    | (guard_cursor_call h parse.Input.mark_dependency
       have hs := bind_eq_ok h
       clear h
       obtain ⟨⟨visited, state⟩, hr, h⟩ := hs
       have hm := mark_dependency_frame hr
       rw [hm] at h)
    | dependency_step h)
  all_goals
    cases Result.ok_injective h
    first | rfl | simpa using hf

/-- Cloning a vector with an identity clone preserves its complete contents. -/
theorem vec_clone_result {α : Type} {clone : core.clone.Clone α}
    (hc : ∀ x, clone.clone x = ok x) {v out : alloc.vec.Vec α}
    (h : alloc.vec.CloneVec.clone clone v = ok out) : out = v := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hp := Slice.clone_spec (s := v.slice) (fun x _ => hc x)
  rw [hs] at hp
  simp only [spec_ok] at hp
  subst s
  cases Result.ok_injective h
  rfl

/-- Cloning a declaration kind preserves every parameter, body handle and recursor rule. -/
theorem kind_clone_result {kind out : env.Kind}
    (h : env.Kind.Insts.CoreCloneClone.clone kind = ok out) : out = kind := by
  unfold env.Kind.Insts.CoreCloneClone.clone at h
  cases kind <;> simp only [lift, bind_ok, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone,
    env.Hints.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone] at h
  all_goals try exact (Result.ok_injective h).symm
  case Inductive np ni ctors recursive reflexive nested all =>
    obtain ⟨ctors', hc, h⟩ := bind_eq_ok h
    have he := vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hc
    subst ctors'
    obtain ⟨all', ha, h⟩ := bind_eq_ok h
    have he := vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) ha
    subst all'
    exact (Result.ok_injective h).symm
  case Recursor np ni nm minors rules k parent =>
    obtain ⟨rules', hr, h⟩ := bind_eq_ok h
    have he := vec_clone_result (clone := env.Rule.Insts.CoreCloneClone) (by
      intro x
      simp [env.Rule.Insts.CoreCloneClone.clone, lift, bind_ok]) hr
    subst rules'
    exact (Result.ok_injective h).symm

/-- The queued declaration clone retains the complete signature, kind and flags. -/
theorem declaration_clone_result {decl out : env.Decl}
    (h : env.Decl.Insts.CoreCloneClone.clone decl = ok out) : out = decl := by
  unfold env.Decl.Insts.CoreCloneClone.clone at h
  simp only [lift, core.clone.impls.CloneU32.clone, bind_ok] at h
  obtain ⟨params, hp, h⟩ := bind_eq_ok h
  have he := vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hp
  subst params
  obtain ⟨kind, hk, h⟩ := bind_eq_ok h
  have he := kind_clone_result hk
  subst kind
  simp only [core.clone.impls.CloneBool.clone] at h
  have hi : core.option.Option.Insts.CoreCloneClone.clone
      (core.clone.CloneArc env.Identity) decl.identity = ok decl.identity := by
    cases decl.identity <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
      core.clone.CloneArc, alloc.sync.Arc.clone, bind_ok]
  rw [hi] at h
  simp only [bind_ok] at h
  exact (Result.ok_injective h).symm

/-- A successful declaration call enqueues the original job with its stored identity in the same term and environment snapshot, before a possible batch submission. -/
theorem declaration_captures {before after : parse.Input} {decl : env.Decl}
    {value : Option U32} {theoremFlag : Bool}
    (safe : decl.unsafe_ = false) (total : decl.partial = false)
    (h : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)) :
    ∃ captured : parse.Input, ∃ queued : alloc.vec.Vec parse.Job, ∃ identity,
      captured.t = before.t ∧ captured.env = before.env ∧
      alloc.vec.Vec.push captured.jobs ⟨{decl with identity}, value, theoremFlag⟩ = ok queued ∧
      ⟨{decl with identity}, value, theoremFlag⟩ ∈ queued.val := by
  cases value <;> cases hk : decl.kind <;> unfold parse.Input.declaration at h
  all_goals simp only [hk, safe, total, Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals repeat' (first
    | contradiction
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | (guard_cursor_call h parse.Input.check_dependencies
       have hs := bind_eq_ok h
       clear h
       obtain ⟨⟨result, state⟩, hr, h⟩ := hs
       have hf := check_dependencies_frame hr
       rw [hf] at h)
    | (guard_cursor_call h env.Decl.Insts.CoreCloneClone.clone
       have hs := bind_eq_ok h
       clear h
       obtain ⟨copy, hr, h⟩ := hs
       have he := declaration_clone_result hr
       subst copy)
    | (guard_cursor_call h alloc.vec.Vec.push
       have hs := bind_eq_ok h
       clear h
       obtain ⟨queued, hp, h⟩ := hs
       refine ⟨_, queued, _, rfl, rfl, hp, ?_⟩
       rw [Levels.vec_push_val hp]
       exact List.mem_append_right _ (by simp))
    | dependency_step h)

/-- The captured generated job retains the resolved source signature and original value even when submission empties the returned queue. -/
theorem declaration_captures_reads {before after : parse.Input} {decl : env.Decl}
    {value : Option U32} {theoremFlag : Bool} {source : SourceDecl}
    (hr : JobReads before.t before.env ⟨decl, value, theoremFlag⟩ source)
    (h : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)) :
    ∃ captured : parse.Input, ∃ queued : alloc.vec.Vec parse.Job, ∃ identity,
      captured.t = before.t ∧ captured.env = before.env ∧
      alloc.vec.Vec.push captured.jobs ⟨{decl with identity}, value, theoremFlag⟩ = ok queued ∧
      ⟨{decl with identity}, value, theoremFlag⟩ ∈ queued.val ∧
      JobReads captured.t captured.env ⟨{decl with identity}, value, theoremFlag⟩ source := by
  obtain ⟨captured, queued, identity, ht, he, hp, hm⟩ := declaration_captures hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 h
  exact ⟨captured, queued, identity, ht, he, hp, hm, by simpa [JobReads, ht, he] using hr⟩

/-- Fast declarations have safe flags and retain the exact association between the theorem bit, stored kind and definition body. -/
theorem fast_declaration_flags {before : parse.Input} {rest : Slice U8}
    {decl : env.Decl} {value : U32} {theoremFlag : Bool} {len : Usize}
    (h : parse.Input.fast_declaration before rest = ok (some (decl, value, theoremFlag, len))) :
    decl.unsafe_ = false ∧ decl.partial = false ∧
      ((theoremFlag = true ∧ decl.kind = .Opaque) ∨
        (theoremFlag = false ∧ ∃ hint, decl.kind = .Definition value hint)) := by
  unfold parse.Input.fast_declaration at h
  repeat' (first
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, false_and] at h; done)
    | dependency_step h)
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective h)
    simp_all only [Bool.not_eq_true, Bool.false_eq_true, false_and, true_and,
      or_false, false_or, Bool.true_eq_false]
  all_goals exact ⟨_, rfl⟩

end

end Kernel.Proof.Reader
