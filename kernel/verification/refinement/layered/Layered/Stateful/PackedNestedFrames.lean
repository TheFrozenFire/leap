import Layered.Stateful.PackedTermFrames
import Layered.Stateful.InductiveZeroRank
import Layered.Stateful.CheckerFrames
import Layered.Check.Declarations
import Layered.Check.BuiltinsValidateFrame
import Layered.Check.NestedRestore
import Layered.Check.NestedPrefix
import Layered.Check.MapFlat

/-! Packed term backing through nested parameter instantiation and binder abstraction. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Check.ModuleCodec

namespace Layered.Stateful

private theorem recordFree_strs {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.strs = s.strs :=
  (record_free_bound_arenas call).2.2.2.2.2.1

private def StrArenaStep (arena : verified_arena.Arena (alloc.sync.Arc String)) (node : expr_ast.Node)
    (after : verified_arena.Arena (alloc.sync.Arc String)) : Prop :=
  after = arena ∨ ∃ str, node = .Str str ∧ arena.push str = .ok after

set_option maxHeartbeats 4000000 in
-- The branch proof exposes storage reads and the exact writing step.
private theorem tryPushInline_strs {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (call : s.try_push_inline node leaf = .ok r) : StrArenaStep s.strs node r.2.strs := by
  cases node <;> unfold scope_backend.Storage.try_push_inline at call
  all_goals
    simp only [alloc.sync.Arc.clone, lift, bind_ok] at call
    wind_using call [recordFree_strs, storage_push_binary_inline_strs]
  all_goals
    cases Result.ok_injective call
    first | exact .inl rfl | exact .inl (by assumption) | exact .inr ⟨_, rfl, by assumption⟩

private theorem freeVariable_strs {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem tryPushInline_nonstr {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {out : Option (Option U32) × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.try_push_inline node leaf = .ok out) : out.2.strs = s.strs := by
  rcases tryPushInline_strs call with same | ⟨str, kind, _⟩
  · exact same
  · exact (other str kind).elim

set_option hygiene false in
local macro "strs_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all [foundStore, stepStore]))

private theorem storage_node_nonstr {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf useHints : Bool} {out : Option U32 × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.node node leaf useHints = .ok out) : out.2.strs = s.strs := by
  have inline {st : scope_backend.Storage} {ret} (run : st.try_push_inline node leaf = .ok ret) :
      ret.2.strs = st.strs := tryPushInline_nonstr other run
  have slow {st : scope_backend.Storage} {ret} (run : st.push_node_slow node leaf = .ok ret) :
      ret.2.strs = st.strs := storage_push_node_slow_strs other run
  unfold scope_backend.Storage.node at call
  wind_using call [inline, slow]
  all_goals first | exact freeVariable_strs call | strs_return call

private theorem makeNoStr {shape : scope_store.Shape} {str : alloc.sync.Arc String}
    (h : scope_backend.make_node shape = .ok (some (.Str str))) : False := by
  cases shape <;> simp [scope_backend.make_node] at h
  split at h <;> simp_all

private theorem pushSlowBound_strs {s : scope_backend.Storage} {i : U32}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow (.Bound i) leaf = .ok out) : out.2.strs = s.strs :=
  storage_push_node_slow_strs (by intro _ eq; cases eq) call

private theorem pushSlowApp_strs {s : scope_backend.Storage} {i j : U32}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow (.App i j) leaf = .ok out) : out.2.strs = s.strs :=
  storage_push_node_slow_strs (by intro _ eq; cases eq) call

private theorem pushSlowLam_strs {s : scope_backend.Storage} {i j : U32}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow (.Lam i j) leaf = .ok out) : out.2.strs = s.strs :=
  storage_push_node_slow_strs (by intro _ eq; cases eq) call

private theorem pushSlowPi_strs {s : scope_backend.Storage} {i j : U32}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow (.Pi i j) leaf = .ok out) : out.2.strs = s.strs :=
  storage_push_node_slow_strs (by intro _ eq; cases eq) call

private theorem boundCandidates_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → (foundStore s out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | strs_return h

private theorem boundCandidates_strs' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {i1 : U32} {hi : hint_index.HintIndex} {iter} {out}
    (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = Result.ok out) :
    (foundStore s out).strs = s.strs :=
  boundCandidates_strs s i hash tag ph i1 hi iter out h

private theorem binaryCandidates_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out → (foundStore s out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | strs_return h

private theorem binaryCandidates_strs' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {ph : alloc.sync.Arc hint_index.HintIndex} {nd : expr_ast.Node} {hi : hint_index.HintIndex} {iter}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out) : (foundStore s out).strs = s.strs :=
  binaryCandidates_strs s kind binder tw a b len hash tag ib ph nd hi iter out h

set_option maxHeartbeats 4000000 in
-- The bound interner unfolds the packed hint and append paths.
private theorem internBoundLoop_strs (s : scope_backend.Storage) (i : U32) (hash : U64)
    (tag : U32) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok r →
      r.2.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  wind_using h [pushSlowBound_strs, boundCandidates_strs']
  all_goals first | exact ih _ _ h | strs_return h

set_option maxHeartbeats 4000000 in
-- The binary interner unfolds both packed and inline node writes.
private theorem internBinaryLoop_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out → (stepStore out).strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  wind_using h [storage_push_binary_inline_strs, pushSlowApp_strs, pushSlowLam_strs, pushSlowPi_strs, binaryCandidates_strs']
  all_goals first
    | exact ih _ _ h
    | (strs_return h; done)
    | (obtain ⟨opened, pushed, h⟩ := bind_eq_ok h
       have kept := storage_push_node_slow_strs (by intro _ eq; cases eq) pushed
       wind_using h []
       all_goals first | exact ih _ _ h | strs_return h)

private theorem internBinaryLoop_strs' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool} {next}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out) : (stepStore out).strs = s.strs :=
  internBinaryLoop_strs s kind binder tw a b len hash tag ib next out h

private theorem internBound_strs {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_bound s i = Result.ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_bound at h
  wind_using h []
  all_goals exact internBoundLoop_strs _ _ _ _ _ _ h

set_option maxHeartbeats 1500000 in
-- The branch proof exposes storage reads and the exact writing step.
private theorem internBinary_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = Result.ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_binary at h
  wind_using h [internBinaryLoop_strs']
  all_goals strs_return h

private theorem scopeIntern_strs {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  wind_using h []
  all_goals first
    | exact internBound_strs h
    | exact internBinary_strs h
    | exact storage_node_nonstr (by intro str eq; cases eq; exact makeNoStr (by assumption)) h
    | strs_return h

private theorem save_subst_strs {s s' : scope_backend.Storage} {e v d r : U32}
    (run : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at run
  wind_using run []
  all_goals strs_return run

set_option maxHeartbeats 4000000 in
-- The scope traversal unfolds every node shape and its recursive returns.
private theorem scope_shift_strs (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok out →
        out.2.strs = s.strs := by
  partial_induct verified_scope_engine.shift
  intro go ih s e cutoff out h
  wind_using h [scopeIntern_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals strs_return h

private theorem scope_shift_strs' {s : scope_backend.Storage} {e cutoff amount : U32}
    {out : Option U32 × scope_backend.Storage}
    (h : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount = .ok out) :
    out.2.strs = s.strs :=
  scope_shift_strs amount s e cutoff out h

set_option maxHeartbeats 4000000 in
-- Single substitution unfolds each node shape and its memo updates.
private theorem scope_subst_strs (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d = .ok out →
        out.2.strs = s.strs := by
  partial_induct verified_scope_engine.subst
  intro go ih s e d out h
  wind_using h [scope_shift_strs', scopeIntern_strs, save_subst_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals strs_return h

private theorem scope_single_strs {s s' : scope_backend.Storage} {e v d : U32}
    {o : Option U32} (run : scope_backend.Storage.single s e v d = .ok (o, s')) :
    s'.strs = s.strs :=
  scope_subst_strs v s e d (o, s') run

private theorem save_abstract_strs {s s' : scope_backend.Storage} {e target depth v : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  wind_using h []
  all_goals strs_return h

set_option maxHeartbeats 4000000 in
-- Abstraction unfolds each node shape and its memo updates.
private theorem scope_close_strs (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = .ok out →
        out.2.strs = s.strs := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth out h
  wind_using h [scopeIntern_strs, save_abstract_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals strs_return h

private theorem terms_subst_strs {t t' : term.Terms} {e v result : U32}
    (call : term.Terms.subst t e v = .ok (result, t')) : t'.scope.strs = t.scope.strs := by
  unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at call
  obtain ⟨⟨read, sc⟩, step, call⟩ := bind_eq_ok call
  obtain ⟨r, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact scope_single_strs step

private theorem termsNodeNonstr {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (other : ∀ str, node ≠ .Str str) (call : term.Terms.node t node = .ok (out, t')) :
    t'.scope.strs = t.scope.strs := by
  obtain ⟨_, made⟩ := terms_node_storage_call call
  exact storage_node_nonstr other made

private theorem scopePageBases_trans {a b c : scope_backend.Storage}
    (ab : ScopePageBasesKept a b) (bc : ScopePageBasesKept b c) : ScopePageBasesKept a c :=
  ⟨bc.packed.trans ab.packed, bc.extra.trans ab.extra, bc.levelArgs.trans ab.levelArgs,
    bc.wideMasks.trans ab.wideMasks, bc.nats.trans ab.nats, bc.strs.trans ab.strs,
    bc.freeBounds.trans ab.freeBounds, bc.packedHints.trans ab.packedHints⟩

private theorem termsAbstractFreeBases {t t' : term.Terms} {e var depth r : U32}
    (run : term.Terms.abstract_free t e var depth = .ok (r, t')) :
    ScopePageBasesKept t.scope t'.scope ∧ t'.scope.strs = t.scope.strs := by
  unfold term.Terms.abstract_free at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · unfold term.scope_adapter.close scope_backend.Storage.close at run
    obtain ⟨⟨idx, t1⟩, node, run⟩ := bind_eq_ok run
    obtain ⟨⟨v, sc⟩, close, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨scopePageBases_trans (terms_node_page_bases node) (scope_close_page_bases close),
      (scope_close_strs idx t1.scope e depth _ close).trans
        (termsNodeNonstr (by intro _ eq; cases eq) node)⟩

private abbrev AbstractEdit (a b : term.Terms) : Prop :=
  ScopePageBasesKept a.scope b.scope ∧ b.scope.strs = a.scope.strs

private theorem abstractEditNode {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    (other : ∀ str, node ≠ .Str str) (run : term.Terms.node t node = .ok out) :
    AbstractEdit t out.2 :=
  ⟨terms_node_page_bases run, termsNodeNonstr other run⟩

private theorem abstractEditBound {t : term.Terms} {n : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Bound n) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditApp {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.App a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditLam {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Lam a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditPi {t : term.Terms} {a b : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Pi a b) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditLet {t : term.Terms} {a b c : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Let a b c) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private theorem abstractEditProj {t : term.Terms} {n i a : U32} {out : U32 × term.Terms}
    (run : term.Terms.node t (.Proj n i a) = .ok out) : AbstractEdit t out.2 :=
  abstractEditNode (by intro _ eq; cases eq) run

private abbrev RangeMemo := std.collections.hash.map.HashMap (U32 × U32) U32
  rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem abstractEditRefl (t : term.Terms) : AbstractEdit t t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem abstractEditTrans {a b c : term.Terms} (ab : AbstractEdit a b) (bc : AbstractEdit b c) :
    AbstractEdit a c :=
  ⟨scopePageBases_trans ab.1 bc.1, bc.2.trans ab.2⟩

set_option maxHeartbeats 3000000 in
-- Range abstraction rebuilds only binders, applications, projections and bound variables.
private theorem abstractRangeEdit (bounds : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMemo) (out : U32 × term.Terms × RangeMemo),
      term.Terms.abstract_range.go t e bounds depth cache = .ok out → AbstractEdit t out.2.1 := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  wind_using h []
  all_goals steps_with (ih _ _ _ _ _)
  all_goals steps_with abstractEditBound
  all_goals steps_with abstractEditPi
  all_goals steps_with abstractEditLam
  all_goals steps_with abstractEditApp
  all_goals steps_with abstractEditLet
  all_goals steps_with abstractEditProj
  all_goals subst_pairs
  all_goals cases Result.ok_injective h
  all_goals
    first
      | exact abstractEditRefl _
      | assumption
      | (apply abstractEditTrans <;> first | assumption | (apply abstractEditTrans <;>
          first | assumption | (apply abstractEditTrans <;> assumption)))

private theorem termsAbstractRangeBases {t t' : term.Terms} {e lo hi r : U32}
    (run : term.Terms.abstract_range t e lo hi = .ok (r, t')) : AbstractEdit t t' := by
  unfold term.Terms.abstract_range at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _, _⟩, step, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact abstractRangeEdit _ _ _ _ _ _ step
private theorem abstractEdit_binder {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {lambda : Bool} {domain body : U32}
    (made : (if lambda = true then Result.ok (expr_ast.Node.Lam domain body) else Result.ok (expr_ast.Node.Pi domain body)) = Result.ok node)
    (run : term.Terms.node t node = .ok out) :
    AbstractEdit t out.2 := by
  apply abstractEditNode _ run
  intro str eq
  cases eq
  cases lambda <;> simp at made

private theorem bind_loop0_abstractEdit {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      AbstractEdit t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact abstractEditRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : AbstractEdit t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact termsAbstractRangeBases abstract
      · cases Result.ok_injective openDomain
        exact abstractEditRefl _
    obtain ⟨nd, node, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact abstractEditTrans domainBacking (abstractEditTrans (abstractEdit_binder node built) (ih h))

private theorem bind_loop1_abstractEdit {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 body lambda = Result.ok out) →
      AbstractEdit t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact abstractEditRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, node, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact abstractEditTrans (termsAbstractFreeBases opened) (abstractEditTrans (abstractEdit_binder node built) (ih h))
    | _ => simp at h

private theorem checker_bind_abstractEdit {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : AbstractEdit ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_abstractEdit
  all_goals steps_with bind_loop1_abstractEdit
  all_goals steps_with (fun h => termsAbstractRangeBases h)
  all_goals
    subst_pairs
    cases Result.ok_injective h
    first | exact abstractEditRefl _ | assumption | apply abstractEditTrans <;> assumption

theorem nested_bind_packed_frame {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e value : U32} {lambda : Bool}
    (phys : RepStoreCore s rows)
    (bounds : NestedTermsWF nst s.t) (body : e.val < termLen s.t.scope)
    (run : inductive.Nested.bind nst s e lambda = .ok (value, s')) :
    RepStoreCore s' rows ∧ ArenasExtend s s' ∧ BlockPackedFrame s s' ∧
      value.val < termLen s'.t.scope := by
  unfold inductive.Nested.bind at run
  obtain ⟨context, captured, run⟩ := bind_eq_ok run
  have eq := input_context_eq captured
  subst context
  obtain ⟨⟨t, _⟩, take, run⟩ := bind_eq_ok run
  cases Layered.Session.mem_take_terms take
  simp only [lift, bind_ok] at run
  obtain ⟨st, fresh, run⟩ := bind_eq_ok run
  obtain ⟨ps, clone, run⟩ := bind_eq_ok run
  rw [vec_clone_ok (fun _ => rfl)] at clone
  cases Result.ok_injective clone
  obtain ⟨ck, started, run⟩ := bind_eq_ok run
  unfold check.Checker.new at started
  have freshPhys : StorePhysOK st s.t.scope s.env.names := storePhysOK_default fresh
  obtain ⟨start, sameTerms, _⟩ := checker_with_safety_terms_phys_ok phys.terms freshPhys.termsIn started
  obtain ⟨_, clone, run⟩ := bind_eq_ok run
  rw [vec_clone_ok (fun _ => rfl)] at clone
  cases Result.ok_injective clone
  obtain ⟨en, initialized, run⟩ := bind_eq_ok run
  unfold nbe.Engine.initialize_locals at initialized
  obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
  obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
  cases Result.ok_injective initialized
  obtain ⟨binders, _, run⟩ := bind_eq_ok run
  let next := { ck with en := { ck.en with locals := nst.locals, local_binders := binders } }
  have initial : EngineTermsPhysOK next.en :=
    { start with locals := sameTerms.symm ▸ bounds.locals }
  obtain ⟨⟨result, finish⟩, bindRun, run⟩ := bind_eq_ok run
  change check.Checker.bind next (alloc.vec.Vec.deref nst.params) e lambda = .ok (result, finish) at bindRun
  obtain ⟨step, extension, _, valueBound, keptNames⟩ := checker_bind_frame initial
    (by simpa only [next, vec_deref_val, sameTerms] using bounds.params)
    (sameTerms.symm ▸ body) bindRun
  have termPrefix : TermsPrefix s.t finish.en.t := sameTerms ▸ extension
  have bindKept := checker_bind_backing bindRun
  have kept : TermsBackingKept s.t finish.en.t := sameTerms ▸ bindKept
  have names : TermNamesIn finish.en.t s.env.names := keptNames (sameTerms.symm ▸ phys.termNames)
  have sameU : finish.en.t.u = s.t.u :=
    (checker_bind_scopeOnly bindRun).u.trans (congrArg term.Terms.u sameTerms)
  have post := phys.of_terms_growth step.terms names termPrefix kept (by rw [sameU])
  have shape : finish.en.t = { s.t with scope := finish.en.t.scope } :=
    sameTerms ▸ checker_bind_scopeOnly (ck := next) bindRun
  have edit : AbstractEdit s.t finish.en.t := sameTerms ▸ checker_bind_abstractEdit (ck := next) bindRun
  have utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := finish.en.t.scope } := by
    intro keep
    change ∀ i value, arenaCell finish.en.t.scope.strs i = some value → _
    rw [edit.2]
    exact keep
  have hints := step.terms.store.hints
  have frame := BlockPackedFrame.of_scope_growth phys (shape ▸ step.terms) (shape ▸ termPrefix)
    (shape ▸ kept) edit.1 utf8 (fun _ => ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj,
      hints.headNotPrev, hints.headsInj, hints.headsListed⟩)
  rw [← shape] at frame
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases Result.ok_injective run
  exact ⟨post, arenasExtend_terms_of_prefix phys.terms step.terms termPrefix, frame, valueBound⟩

private theorem termsSubstOneCore {s : parse.Input} {t' : term.Terms} {body arg value : U32}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bodyIn : body.val < termLen s.t.scope) (argIn : arg.val < termLen s.t.scope)
    (call : term.Terms.subst s.t body arg = .ok (value, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ value.val < termLen t'.scope := by
  let singleton : Slice U32 := { leng := 1, list := .cons arg .nil, bound := by scalar_tac }
  have many : term.Terms.subst_many s.t body singleton = .ok (value, t') := by
    have len : Slice.len singleton = 1#usize := by
      apply UScalar.eq_of_val_eq
      rfl
    have index : Slice.index_usize singleton 0#usize = .ok arg := by
      rfl
    unfold term.Terms.subst_many term.scope_adapter.many
    rw [len, ite_eq_left rfl, index, bind_ok]
    exact call
  obtain ⟨terms, names, pre, bound⟩ :=
    terms_subst_phys_frame core.terms core.termNames bodyIn argIn call
  obtain ⟨nodes, extra, levels, masks, nats, strs, bounds, u⟩ := terms_subst_many_bases many
  have kept := terms_subst_many_backing many
  have hints := terms.store.hints
  have packedHints : t'.scope.hints.packed = s.t.scope.hints.packed := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq, _, _, _, _, _, _⟩ := kept
    exact eq
  have bases : ScopePageBasesKept s.t.scope t'.scope :=
    ⟨nodes, extra, levels, masks, nats, strs, bounds, packedHints⟩
  have shape : t' = { s.t with scope := t'.scope } := by
    unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  have utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := t'.scope } := by
    intro h
    change ∀ i value, arenaCell t'.scope.strs i = some value → _
    rw [terms_subst_strs call]
    exact h
  have frame := BlockPackedFrame.of_scope_growth core (shape ▸ terms) (shape ▸ pre) (shape ▸ kept) bases
    utf8 (fun _ => ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj, hints.headNotPrev,
      hints.headsInj, hints.headsListed⟩)
  rw [← shape] at frame
  exact ⟨arenasExtend_terms_of_prefix core.terms terms pre,
    core.of_terms_growth terms names pre kept (by rw [u]), frame, bound⟩

private abbrev InstantiateParamsOut :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input

private theorem instantiateParamsLoopCore (rows : U32 → Option env.Decl) :
    ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32) (out : InstantiateParamsOut),
      inductive.Nested.instantiate_params_loop it s e = .ok out →
      RepStoreCore s rows → e.val < termLen s.t.scope →
      (∀ arg ∈ sliceRest it, arg.val < termLen s.t.scope) →
      ArenasExtend s out.2 ∧ RepStoreCore out.2 rows ∧ BlockPackedFrame s out.2 ∧
        ∀ value, out.1 = .Ok value → value.val < termLen out.2.t.scope := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro loop ih it s e out call phys eIn argsIn
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases step with
  | none =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, fun _ accepted => by cases accepted; exact eIn⟩
  | some arg =>
    obtain ⟨sc, deref, call⟩ := bind_eq_ok call
    cases Result.ok_injective deref
    obtain ⟨view, read, call⟩ := bind_eq_ok call
    cases view with
    | Pi domain body =>
      obtain ⟨⟨value, next⟩, subst, call⟩ := bind_eq_ok call
      have bodyIn : body.val < termLen s.t.scope :=
        (children_lt_of_storeOK phys.terms.store (view_node_spec read)).2
      have argMem : arg ∈ sliceRest it := List.mem_of_mem_head? head.symm
      obtain ⟨grow, phys', frame, valueIn⟩ := termsSubstOneCore phys bodyIn (argsIn arg argMem) subst
      have termsLe := arenaLen_le_of_extends phys.terms.store.terms.store.packed
        phys'.terms.store.terms.store.packed grow.2.2.1.packed
      obtain ⟨grow', core, kept, good⟩ := ih _ _ _ _ call phys' valueIn
        (fun p member => (argsIn p (sliceRest_tail_mem tail member)).trans_le termsLe)
      exact ⟨grow.trans grow', core, frame.trans kept, good⟩
    | _ =>
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, fun _ impossible => by cases impossible⟩

theorem nested_instantiate_params_core {self : inductive.Nested} {s s' : parse.Input} {e : U32}
    {params : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows) (eIn : e.val < termLen s.t.scope)
    (paramsIn : ∀ arg ∈ params.val, arg.val < termLen s.t.scope)
    (call : inductive.Nested.instantiate_params self s e params = .ok (r, s')) :
    ArenasExtend s s' ∧ RepStoreCore s' rows ∧ BlockPackedFrame s s' ∧
      ∀ value, r = .Ok value → value.val < termLen s'.t.scope := by
  unfold inductive.Nested.instantiate_params at call
  obtain ⟨it, iter, call⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  exact instantiateParamsLoopCore rows _ _ _ _ call core eIn (by simpa [sliceRest] using paramsIn)

private theorem terms_level_store_core {s : parse.Input} {t' : term.Terms}
    {rows : U32 → Option env.Decl} {u : level_ast.Univ} {l : U32}
    (phys : RepStoreCore s rows) (names : UnivNamesIn (arenaLen s.env.names) u)
    (call : term.Terms.level s.t u = .ok (l, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } := by
  obtain ⟨terms, names', pre, _⟩ := terms_level_phys_frame phys.terms phys.termNames names call
  obtain ⟨scope, backing⟩ := terms_level_backing call
  have levelBases : t'.u.levels.base.flat = s.t.u.levels.base.flat ∧ t'.u.map.base.flat = s.t.u.map.base.flat := by
    unfold term.Terms.level at call
    obtain ⟨⟨_, u'⟩, made, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨?_, universes_level_flat arcGetMutLaw made⟩
    unfold term.Universes.level at made
    obtain ⟨⟨_, _, _⟩, intern, made⟩ := bind_eq_ok made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    cases Result.ok_injective made
    rw [(level_intern_backing intern).2.1]
  have grow := arenasExtend_terms_of_prefix phys.terms terms pre
  have post := phys.of_terms_growth terms names' pre backing levelBases.2
  have refl := BlockPackedFrame.refl s
  refine ⟨grow, post, backing, ?_, refl.envBases, ?_, refl.displayUtf8, ?_, ?_, ?_⟩
  · exact ⟨congrArg (·.packed.base.flat) scope, congrArg (·.extra.base.flat) scope,
      congrArg (·.level_args.base.flat) scope, congrArg (·.wide_masks.base.flat) scope,
      congrArg (·.nats.base.flat) scope, congrArg (·.strs.base.flat) scope,
      congrArg (·.free_bounds.base.flat) scope, levelBases.1, levelBases.2⟩
  · intro utf8
    change ∀ i value, arenaCell t'.scope.strs i = some value → _
    rw [scope]
    exact utf8
  · change HintIndexOK s.t.scope.hints s.t.scope s.env.names → HintIndexOK t'.scope.hints t'.scope s.env.names
    rw [scope]
    exact id
  · change Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK t'.scope
    rw [scope]
    exact id
  · intro img base
    exact extendingBase_of_arena_growth phys.terms.store.terms.store terms.store.terms.store
      grow.2.2.1 grow.2.2.2.1 (ArenaExtends.refl _) (ArenaExtends.refl _)
      (arenaLen_le_of_extends phys.terms.levels.mem terms.levels.mem grow.2.2.2.1) le_rfl rfl base

private def CopyGrowth (a b : term.Terms) : Prop :=
  ∀ s : parse.Input, s.t = a → ∀ rows, RepStoreCore s rows →
    ArenasExtend s { s with t := b } ∧ RepStoreCore { s with t := b } rows ∧
      BlockPackedFrame s { s with t := b }

private theorem CopyGrowth.refl (a : term.Terms) : CopyGrowth a a := by
  intro s eq rows phys
  cases eq
  exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _⟩

private theorem CopyGrowth.trans {a b c : term.Terms} (ab : CopyGrowth a b)
    (bc : CopyGrowth b c) : CopyGrowth a c := by
  intro s eq rows phys
  obtain ⟨grow, core, kept⟩ := ab s eq rows phys
  obtain ⟨grow', core', kept'⟩ := bc { s with t := b } rfl rows core
  exact ⟨grow.trans grow', core', kept.trans kept'⟩

private theorem copyLevelWrite {t t' : term.Terms} {node : level_ast.Univ} {l : U32}
    (call : term.Terms.level t node = .ok (l, t'))
    (names : ∀ bound, UnivNamesIn bound node) : CopyGrowth t t' := by
  intro s eq rows phys
  exact terms_level_store_core phys (names _) (eq.symm ▸ call)

private theorem copySuccWrite {t t' : term.Terms} {a l : U32}
    (call : term.Terms.level t (.Succ a) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyMaxWrite {t t' : term.Terms} {a b l : U32}
    (call : term.Terms.level t (.Max a b) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyIMaxWrite {t t' : term.Terms} {a b l : U32}
    (call : term.Terms.level t (.IMax a b) = .ok (l, t')) : CopyGrowth t t' :=
  copyLevelWrite call (fun _ => trivial)

private theorem copyMakeMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_max self t a b = .ok out) :
    CopyGrowth t out.2.2 := by
  unfold inductive.LevelCopy.mk_max at h
  unwind h using [copyMaxWrite]
  all_goals
    cases Result.ok_injective h
    first
    | exact CopyGrowth.refl _
    | apply copyMaxWrite; assumption

private theorem copyMakeIMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_imax self t a b = .ok out) :
    CopyGrowth t out.2.2 := by
  unfold inductive.LevelCopy.mk_imax at h
  unwind h using [copyIMaxWrite]
  all_goals
    first | exact copyMakeMax h |
      (cases Result.ok_injective h; first | exact CopyGrowth.refl _ | apply copyIMaxWrite; assumption)

private theorem copyLevelGrowth :
    ∀ self t l (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out → CopyGrowth t out.2.2 := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h
  unwind h
  all_goals
    cases Result.ok_injective h
    steps_with (ih _ _ _ _)
    subst_pairs
    steps_with copySuccWrite
    steps_with copyMakeMax
    steps_with copyMakeIMax
    dsimp only at *
    first
    | exact CopyGrowth.refl _
    | assumption
    | apply CopyGrowth.trans <;> assumption
    | (apply CopyGrowth.trans
       · apply CopyGrowth.trans <;> assumption
       · assumption)

private theorem copyLevelStep {self : inductive.LevelCopy} {t : term.Terms} {l : U32}
    {out : (U32 × Bool) × inductive.LevelCopy × term.Terms}
    (call : inductive.LevelCopy.level self t l = .ok out) :
    CopyGrowth t out.2.2 :=
  copyLevelGrowth _ _ _ _ call

private abbrev CopyCache :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem copyLevelArgsGrowth (e c c' : U32) (empty empty' : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (memo : CopyCache) :
    ∀ iter t copy acc (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop iter t e copy memo c empty c' empty' us acc = .ok out →
        CopyGrowth t out.1 := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih iter t copy acc out call
  obtain ⟨⟨item, it⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨⟨value, changed⟩, next, t'⟩, level, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    exact (copyLevelStep level).trans (ih _ _ _ _ _ call)

private theorem copyArgsGrowth {e c c' : U32} {empty empty' : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {memo : CopyCache}
    {iter t copy acc out}
    (call : inductive.copy_levels.go_loop iter t e copy memo c empty c' empty' us acc = .ok out) :
    CopyGrowth t out.1 :=
  copyLevelArgsGrowth _ _ _ _ _ _ _ _ _ _ _ _ call

private theorem copyConstNameIn {s : parse.Input} {rows : U32 → Option env.Decl} {e c : U32}
    {empty : Bool} (phys : RepStoreCore s rows)
    (read : scope_backend.Storage.view_node s.t.scope e = .ok (.Const c empty)) :
    c.val < arenaLen s.env.names := by
  have inside : e.val < termLen s.t.scope := by
    unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed at read
    simp only [lift, bind_ok] at read
    obtain ⟨p, index, _⟩ := bind_eq_ok read
    have cell := arenaCell_of_index index
    rw [cast_usize_val] at cell
    exact phys.terms.store.terms.store.packed.some_lt cell
  obtain ⟨raw, decoded⟩ := phys.terms.store.terms.decodes e inside
  obtain ⟨node, readCell⟩ := rawTermDenotes_cell decoded
  obtain ⟨_, _, us, _, _, _, rfl, _⟩ := view_node_cell read readCell
  exact phys.termNames.nodes e.val (.Const c us) readCell

private theorem copyExprGrowth :
    ∀ t e copy memo (out : U32 × term.Terms × inductive.LevelCopy × CopyCache),
      inductive.copy_levels.go t e copy memo = .ok out → CopyGrowth t out.2.1 := by
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out run
  obtain ⟨hit, _, run⟩ := bind_eq_ok run
  cases hit with
  | some v => cases Result.ok_injective run; exact .refl _
  | none =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    obtain ⟨stage, select, run⟩ := bind_eq_ok run
    have beforeNode : match stage with
        | .inr reused => CopyGrowth t reused.2.1
        | .inl built => CopyGrowth t built.1 ∧ ∀ s rows, s.t = t → RepStoreCore s rows →
            NodeNamesIn (arenaLen s.env.names) built.2.2.2 := by
      cases view with
      | «Sort» level =>
        obtain ⟨⟨⟨_, _⟩, _, _⟩, levelStep, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨copyLevelStep levelStep, fun _ _ _ _ => trivial⟩
      | Const c empty =>
        obtain ⟨⟨t1, _, _⟩, levels, select⟩ := bind_eq_ok select
        have growth : CopyGrowth t t1 := by
          split at levels
          · obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            cases Result.ok_injective levels
            exact .refl _
          · iterate 3 obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            obtain ⟨⟨_, _, _⟩, copied, levels⟩ := bind_eq_ok levels
            obtain ⟨_, _, levels⟩ := bind_eq_ok levels
            cases Result.ok_injective levels
            exact copyArgsGrowth copied
        cases Result.ok_injective select
        exact ⟨growth, fun s rows eq phys => copyConstNameIn phys (eq.symm ▸ read)⟩
      | App a b | Lam a b | Pi a b =>
        obtain ⟨⟨_, _, _, _⟩, left, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, right, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨(ih _ _ _ _ _ left).trans (ih _ _ _ _ _ right), fun _ _ _ _ => trivial⟩
      | Let a b c =>
        obtain ⟨⟨_, _, _, _⟩, type, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, value, select⟩ := bind_eq_ok select
        obtain ⟨⟨_, _, _, _⟩, body, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact ⟨((ih _ _ _ _ _ type).trans (ih _ _ _ _ _ value)).trans (ih _ _ _ _ _ body),
          fun _ _ _ _ => trivial⟩
      | Proj n i a =>
        obtain ⟨⟨_, _, _, _⟩, arg, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        refine ⟨ih _ _ _ _ _ arg, ?_⟩
        intro s rows eq phys
        rw [← eq] at read
        exact phys.termNames.nodes e.val (.Proj n i a) (view_node_spec read)
      | _ =>
        all_goals
          cases Result.ok_injective select
          exact CopyGrowth.refl _
    cases stage with
    | inr reused => cases Result.ok_injective run; exact beforeNode
    | inl built =>
      obtain ⟨stageTerms, stageCopy, stageMemo, node⟩ := built
      obtain ⟨before, names⟩ := beforeNode
      obtain ⟨same, _, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact before
      · obtain ⟨⟨value, after⟩, build, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        intro s eq rows phys
        obtain ⟨grow, core, kept⟩ := before s eq rows phys
        obtain ⟨grown, post, frame, _⟩ := terms_node_store_core core (names s rows eq phys) build
        exact ⟨grow.trans grown, post, kept.trans frame⟩

private theorem copyLevelsGrowth {t t' : term.Terms} {e : U32} {ps ls : Slice U32} {verdict}
    (call : inductive.copy_levels t e ps ls = .ok (verdict, t')) :
    CopyGrowth t t' := by
  unfold inductive.copy_levels at call
  unwind call
  all_goals
    cases Result.ok_injective call
    first | exact CopyGrowth.refl _ | exact copyExprGrowth _ _ _ _ _ (by assumption) | assumption

/-- Level copying preserves the common store and packed backing, including on refusal. -/
theorem nested_copy_levels_store_core {s : parse.Input} {t' : term.Terms} {e : U32}
    {rows : U32 → Option env.Decl} {ps ls : Slice U32} {verdict}
    (phys : RepStoreCore s rows) (eIn : e.val < termLen s.t.scope)
    (lsIn : ∀ l ∈ ls.val, l.val < arenaLen s.t.u.levels)
    (call : inductive.copy_levels s.t e ps ls = .ok (verdict, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ ∀ value, verdict = .Ok value → value.val < termLen t'.scope := by
  obtain ⟨grow, core, kept⟩ := copyLevelsGrowth call s rfl rows phys
  refine ⟨grow, core, kept, ?_⟩
  intro value same
  cases same
  have source : RawScoped s.t.scope e (fun _ => True) := by
    obtain ⟨raw, read⟩ := phys.terms.store.terms.decodes e eIn
    exact ⟨raw, read, fun _ _ => trivial⟩
  obtain ⟨_, _, read, _⟩ :=
    copyLevelsScoped phys.terms.store phys.terms.levels phys.terms.inst lsIn source call
  exact rawTermDenotes_lt core.terms.store.terms.store read

private theorem nestedRootStoreCore {s : parse.Input} {ev : env.Environment} {resultName : U32}
    {rows : U32 → Option env.Decl} (phys : RepStoreCore s rows)
    (call : env.Environment.name s.env (toStr "_nested") = .ok (resultName, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧ resultName.val < arenaLen ev.names := by
  let text := toStr "_nested"
  have encoded : StdModel.strOfString "_nested" = .ok text :=
    strOfString_toStr (lit_fits "_nested" (by decide))
  have bytes := bv_strOfString encoded
  unfold env.Environment.name at call
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at call
  obtain ⟨lookup, lookupRun, call⟩ := bind_eq_ok call
  cases lookup with
  | some _ =>
    cases Result.ok_injective call
    have read := phys.keys.tables.2.2.2.2.2.1 text resultName lookupRun
    exact ⟨ArenasExtend.refl _, phys, BlockPackedFrame.refl _, phys.keys.tables.1.some_lt read⟩
  | none =>
    have literal : bv text = [95, 110, 101, 115, 116, 101, 100] := by
      rw [bytes, Layered.Session.sbv_eq_encode]
      decide
    have hlen : 0 < text.val.length := by
      have := congrArg List.length literal
      simp [bv] at this
      omega
    have clean : ∀ b ∈ text.val, b.val ≠ 46 := by
      intro b hb
      have hm : b.val ∈ bv text := List.mem_map_of_mem hb
      rw [literal] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    obtain ⟨_, byteRun, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at byteRun
    cases Result.ok_injective byteRun
    have step := (name_loop_plain text text s.env 0#u32 0#usize 0#usize (resultName, ev) call rfl clean hlen).2
      (Nat.zero_le _) rfl rfl
    have rootIn : (0#u32).val < arenaLen s.env.names :=
      phys.keys.tables.1.some_lt phys.keys.tables.2.2.2.2.1
    obtain ⟨grow, core, kept, _, nameIn⟩ := str_name_store_core phys rootIn ⟨_, strToUTF8_of_bytes bytes⟩ step
    exact ⟨grow, core, kept, nameIn⟩

private theorem appendAfterStoreCore {s : parse.Input} {ev : env.Environment} {n resultName : U32} {suffix : Str}
    {rows : U32 → Option env.Decl} (phys : RepStoreCore s rows)
    (utf : ∃ str, strToUTF8? suffix = some str)
    (call : env.Environment.append_after s.env n suffix = .ok (resultName, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepStoreCore { s with env := ev } rows ∧
      BlockPackedFrame s { s with env := ev } ∧ resultName.val < arenaLen ev.names := by
  unfold env.Environment.append_after at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨key, read, call⟩ := bind_eq_ok call
  obtain ⟨shape, clone, call⟩ := bind_eq_ok call
  rw [nameKey_clone] at clone
  cases Result.ok_injective clone
  obtain ⟨⟨mid, value⟩, append, call⟩ := bind_eq_ok call
  have cell := Layered.Session.name_key_cell_of phys.keys.tables.2.1 read
  have baseIn : base.val < arenaLen s.env.names := by
    rw [phys.keys.tables.2.2.1]
    exact phys.keys.tables.2.1.some_lt cell
  have update : ArenasExtend s { s with env := mid } ∧ RepStoreCore { s with env := mid } rows ∧
      BlockPackedFrame s { s with env := mid } ∧ value.val < arenaLen mid.names := by
    cases key with
    | Root | Num =>
      obtain ⟨⟨_, _⟩, step, append⟩ := bind_eq_ok append
      cases Result.ok_injective append
      obtain ⟨grow, core, frame, _, bound⟩ := str_name_store_core phys baseIn utf step
      exact ⟨grow, core, frame, bound⟩
    | Str parent component =>
      simp only [lift, bind_ok, alloc.sync.Arc.deref,
        alloc.string.String.push_str, Aeneas.Std.bind_assoc] at append
      iterate 5 obtain ⟨_, _, append⟩ := bind_eq_ok append
      obtain ⟨part, encoded, append⟩ := bind_eq_ok append
      obtain ⟨⟨_, _⟩, step, append⟩ := bind_eq_ok append
      cases Result.ok_injective append
      have parentIn := (phys.keys.strParent base.val parent component cell).trans baseIn
      obtain ⟨grow, core, frame, _, bound⟩ :=
        str_name_store_core phys parentIn ⟨_, strToUTF8_of_bytes (bv_strOfString encoded)⟩ step
      exact ⟨grow, core, frame, bound⟩
  obtain ⟨grow, midCore, frame, valueIn⟩ := update
  split at call
  · cases Result.ok_injective call
    exact ⟨grow, midCore, frame, valueIn⟩
  · split at call
    · cases Result.ok_injective call
      exact ⟨grow, midCore, frame, valueIn⟩
    · obtain ⟨⟨renamed, last⟩, replace, call⟩ := bind_eq_ok call
      obtain ⟨grown, post, kept, renamedIn⟩ := replace_prefix_store_core midCore valueIn replace
      cases renamed with
      | none => simp [core.option.Option.expect, Result.ofOption] at call
      | some found =>
        obtain ⟨selected, select, call⟩ := bind_eq_ok call
        simp [core.option.Option.expect, Result.ofOption] at select
        subst selected
        cases Result.ok_injective call
        exact ⟨grow.trans grown, post, frame.trans kept, renamedIn _ rfl⟩

/-- Preserve packed name storage across rejected candidates until the allocator finds a fresh name. -/
theorem auxiliaryNameLoopStoreCore (rows : U32 → Option env.Decl) (j : U32) :
    ∀ (nst : inductive.Nested) (s : parse.Input) (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop nst s j = .ok out → RepStoreCore s rows →
      ArenasExtend s out.2.1 ∧ RepStoreCore out.2.1 rows ∧ BlockPackedFrame s out.2.1 ∧
        out.2.2.val < arenaLen out.2.1.env.names := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih nst s out call phys
  obtain ⟨⟨root, ev1⟩, make, call⟩ := bind_eq_ok call
  obtain ⟨grow1, core1, frame1, rootIn⟩ := nestedRootStoreCore phys make
  obtain ⟨⟨named, ev2⟩, rename, call⟩ := bind_eq_ok call
  obtain ⟨grow2, core2, frame2, namedIn⟩ := replace_prefix_store_core core1 rootIn rename
  cases named with
  | none => simp [core.option.Option.unwrap, Result.ofOption] at call
  | some base =>
    obtain ⟨val, unwrap, call⟩ := bind_eq_ok call
    change Result.ok base = .ok val at unwrap
    cases Result.ok_injective unwrap
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨suffix, encode, call⟩ := bind_eq_ok call
    obtain ⟨⟨aux, ev3⟩, append, call⟩ := bind_eq_ok call
    obtain ⟨grow3, core3, frame3, auxIn⟩ :=
      appendAfterStoreCore core2 ⟨_, strToUTF8_of_bytes (bv_strOfString encode)⟩ append
    have grow := (grow1.trans grow2).trans grow3
    have frame := (frame1.trans frame2).trans frame3
    iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨later, post, kept, last⟩ := ih _ _ _ call core3
      exact ⟨grow.trans later, post, frame.trans kept, last⟩
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      split at call
      · obtain ⟨later, post, kept, last⟩ := ih _ _ _ call core3
        exact ⟨grow.trans later, post, frame.trans kept, last⟩
      · cases Result.ok_injective call
        exact ⟨grow, core3, frame, auxIn⟩

end Layered.Stateful
