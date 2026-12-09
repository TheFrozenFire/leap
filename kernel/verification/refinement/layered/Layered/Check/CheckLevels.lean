import Layered.Check.HasOcc
import Layered.Check.QuoteMotive
import Layered.Nbe.Physical.InvBatchD

/-!
# Level Checks of Query Results

`parse::query::check_levels` (`parse/query.rs:90-132`) walks a query's result and checks every `Sort` level
and every constant's universe argument with `Universes::level_allowed` against the checker's parameters. An
accepted walk over a well-formed store certifies `TermLevelsIn` of the result in the checker's world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every in-range handle of a well-formed level arena matches itself as a source level of the world
reading that arena. -/
theorem lvlMatchesSrc_self {en : nbe.Engine} (hw : LevelArenaWF en.t.u.levels) :
    ∀ (n : Nat) (l : U32), l.val = n → l.val < arenaLen en.t.u.levels →
      LvlMatchesSrc (engineWorld en) en.t.u.levels l l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hlt
    obtain ⟨node, hnode⟩ : ∃ node, arenaCell en.t.u.levels l.val = some node := by
      rw [arenaCell_eq_append hw.mem]
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      unfold arenaLen at hlt
      simp only [List.length_append, ← hw.mem.baseLen]
      exact hlt
    have hsrc : (engineWorld en).srcLevel l = some node := hnode
    have hear := hw.earlier _ _ hnode
    cases node with
    | Zero => exact .zero hnode hsrc
    | Param p => exact .param hnode hsrc
    | Succ a =>
      have ha : a.val < l.val := hear
      exact .succ hnode hsrc (ih a.val (by omega) a rfl (by omega))
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .max hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      exact .imax hnode hsrc (ih a.val (by omega) a rfl (by omega)) (ih b.val (by omega) b rfl (by omega))

/-- `Universes::level_allowed` accepting an in-range level certifies that its source tree uses only the
given parameters. -/
theorem level_allowed_usesOnly {en : nbe.Engine} {l : U32} {ps : alloc.vec.Vec U32}
    (hw : LevelArenaWF en.t.u.levels) (hl : l.val < arenaLen en.t.u.levels)
    (h : term.Universes.level_allowed en.t.u l (alloc.vec.Vec.deref ps) = Result.ok true) :
    (engineWorld en).LevelUsesOnly l ps.val := by
  have hps : (alloc.vec.Vec.deref ps).val = ps.val := by simp only [alloc.vec.Vec.deref, Slice.from_val]
  exact hps ▸ (verified_level_scope_allowed_sound (W := engineWorld en) hw.mem h).2 l (lvlMatchesSrc_self hw _ l rfl hl)

/-- A set of nodes closed under children whose levels use only `ps` holds terms whose levels use only `ps`. -/
theorem closedClean_termLevelsIn {en : nbe.Engine} {ps : List U32} {F : U32 → Prop}
    (hF : ClosedClean (termCell en.t.scope) (NodeLevelsOK (fun l => (engineWorld en).LevelUsesOnly l ps)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (termCell en.t.scope) x raw → F x →
      TermLevelsIn (engineWorld en) ps x := by
  intro x raw hr
  induction hr with
  | bound hc => exact fun _ => .bound hc
  | free hc => exact fun _ => .free hc
  | natLit hc => exact fun _ => .natLit hc
  | strLit hc => exact fun _ => .strLit hc
  | sort hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .sort hc hcl
  | const hc =>
    intro hx
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .const hc hcl
  | app hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .app hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | lam hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .lam hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | pi hc _ _ ih1 ih2 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .pi hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .letE hc (ih1 (hch _ (by simp [nodeChildren]))) (ih2 (hch _ (by simp [nodeChildren])))
      (ih3 (hch _ (by simp [nodeChildren])))
  | proj hc _ ih =>
    intro hx
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    exact .proj hc (ih (hch _ (by simp [nodeChildren])))

theorem TermLevelsIn.mono_world {W W' : Nbe.World} (hX : WorldExtends W W') {ps : List U32} {e : U32}
    (h : TermLevelsIn W ps e) : TermLevelsIn W' ps e := by
  induction h with
  | bound hc => exact .bound (hX.node _ _ hc)
  | free hc => exact .free (hX.node _ _ hc)
  | natLit hc => exact .natLit (hX.node _ _ hc)
  | strLit hc => exact .strLit (hX.node _ _ hc)
  | sort hc hl => exact .sort (hX.node _ _ hc) (hl.mono_world hX)
  | const hc hl => exact .const (hX.node _ _ hc) fun j hj => (hl j hj).mono_world hX
  | app hc _ _ ih1 ih2 => exact .app (hX.node _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hX.node _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hX.node _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hX.node _ _ hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (hX.node _ _ hc) ih

/-- The universe-argument loop of `check_levels` returning the terms certifies every remaining argument
and returns the terms unchanged. -/
theorem check_levels_args_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
    {o : Option Bool} {b1 : Bool} {native : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool}
    {fl : Option nbe.Failure} {o2 : Option inductive.Gadgets} {root : U32} {t3 : term.Terms}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {expr expr1 i5 : U32} {empty empty1 : Bool}
    {s1 : scope_backend.Storage} {ls : smallvec.SmallVec (Array U32 4#usize) U32} :
    ∀ (i6 : Usize) (t4 : term.Terms),
      parse.query.check_levels_loop0_loop0 ck t s params v v1 t1 t2 v2 i b k o b1 native wanted i1 i2 i3 b2 a b3 i4 v3 o1 b4
        fl o2 root t3 seen todo expr expr1 i5 empty s1 empty1 ls i6 = Result.ok (Sum.inr t4) →
      t4 = t3 ∧ ∀ (j : Nat) (hj : j < ls.data.val.length), i6.val ≤ j →
        term.Universes.level_allowed t3.u ls.data.val[j] (alloc.vec.Vec.deref ck.en.params) = Result.ok true := by
  sorry

/-- The walk's clean nodes: every `Sort` level and constant argument is allowed. -/
abbrev LevelsAllowed (u : term.Universes) (ps : Slice U32) : expr_ast.Node → Prop :=
  NodeLevelsOK (fun l => term.Universes.level_allowed u l ps = Result.ok true)

private theorem check_levels_loop_ok {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {v : alloc.vec.Vec (U32 × Option U32)} {v1 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v2 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
    {o : Option Bool} {b1 : Bool} {native : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v3 : alloc.vec.Vec nbe.reduction.Evaluation} {o1 : Option U32} {b4 : Bool}
    {fl : Option nbe.Failure} {o2 : Option inductive.Gadgets} {root : U32} :
    ∀ (todo : alloc.vec.Vec U32) (t3 : term.Terms)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      parse.query.check_levels_loop0 ck todo t s params v v1 t1 t2 v2 i b k o b1 native wanted i1 i2 i3 b2 a b3 i4 v3 o1 b4
        fl o2 root t3 seen = Result.ok r → r = .Ok () → TermStoreWF t3.scope →
      WalkOK (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell t3.scope) (LevelsAllowed t3.u (alloc.vec.Vec.deref ck.en.params)) F := by
  sorry

/-- `parse::query::check_levels` (`parse/query.rs:90-132`): an accepted walk over a well-formed store
certifies that every level in the decoded `root` uses only the checker's parameters. -/
theorem check_levels_sound {ck : check.Checker} {root : U32}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels)
    (h : parse.query.check_levels ck root = Result.ok (.Ok ())) :
    TermLevelsIn (engineWorld ck.en) ck.en.params.val root := by
  sorry

#print axioms check_levels_sound

end Layered.Check
