import Layered.Check.Local

/-!
# Binding Checker Locals (`check.rs`: `bind`)

`Checker::bind vars body lambda` closes the locals `vars` over `body`, innermost last, into a
`λ`- or `Π`-telescope whose binder types are the locals' recorded types.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- One binder of `bind`'s telescope. -/
def binderRaw : Bool → RawTerm → RawTerm → RawTerm
  | true, T, b => .lam T b
  | false, T, b => .pi T b

/-- The raw effect of `bind`: each `(x, T)` becomes a binder of type `T`, closing `x` in
everything to its right. -/
def bindRaw (lam : Bool) (xs : List (U32 × RawTerm)) (b : RawTerm) : RawTerm :=
  xs.foldr (fun p acc => binderRaw lam p.2 (acc.close p.1 0)) b

theorem bindRaw_last (lam : Bool) (xs : List (U32 × RawTerm)) (b : RawTerm) (h : 0 < xs.length) :
    bindRaw lam xs b = bindRaw lam (xs.take (xs.length - 1))
      (binderRaw lam (xs[xs.length - 1]'(by omega)).2 (b.close (xs[xs.length - 1]'(by omega)).1 0)) := by
  obtain ⟨ys, p, rfl⟩ : ∃ ys p, xs = ys ++ [p] :=
    ⟨xs.dropLast, xs.getLast (List.ne_nil_of_length_pos h), (List.dropLast_append_getLast _).symm⟩
  simp [bindRaw, List.foldr_append]

/-- A bound variable handle: a `Free` node whose local has a recorded type denoting `p.2`. -/
def VarOK (nodes : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (h : U32) (p : U32 × RawTerm) : Prop :=
  ∃ ty val, arenaCell nodes h.val = some (.Free p.1) ∧ locals.val[p.1.val]? = some (ty, val) ∧
    RawTermDenotes (arenaCell nodes) ty p.2

theorem VarOK.mono {a b : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {h : U32} {p : U32 × RawTerm} (hv : VarOK a locals h p) (hx : ArenaExtends a b) :
    VarOK b locals h p := by
  obtain ⟨ty, val, hc, hl, hr⟩ := hv
  exact ⟨ty, val, hx _ _ hc, hl, hr.mono hx⟩

private theorem slice_index_usize_eq' {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

/-- `bind`'s general loop (`check.rs:289-300`): abstracts each variable in turn, last first. -/
theorem bind_loop1_ok (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4
        v4 o1 b4 body lambda = ok out →
      iter.iter.i = 0 → StoreOK t.scope →
      ∀ xs, List.Forall₂ (VarOK t.scope.nodes v1) iter.iter.slice.val xs →
      ∀ rb, RawTermDenotes (arenaCell t.scope.nodes) body rb →
      StoreOK out.1.scope ∧ ArenaExtends t.scope.nodes out.1.scope.nodes ∧ out.1.u = t.u ∧
        RawTermDenotes (arenaCell out.1.scope.nodes) out.2 (bindRaw lambda xs rb) := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h hi0 hok xs hfor rb hrb
  obtain ⟨⟨o2, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnext
  dsimp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnext
  obtain ⟨⟨o3, it1⟩, hnb, hnext⟩ := bind_eq_ok hnext
  cases Result.ok_injective hnext
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  have hlen : iter.iter.slice.val.length = xs.length := hfor.length_eq
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    have hpos : 0 < xs.length := by omega
    have hlast : VarOK t.scope.nodes v1
        (iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega))
        (xs[xs.length - 1]'(by omega)) := by
      have := hfor.get (i := xs.length - 1) (by omega) (by omega)
      simpa [hlen] using this
    obtain ⟨ty0, val0, hc0, hloc, hty⟩ := hlast
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    simp only [lift, bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    have hcell := arena_index_cell hok.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    obtain rfl := Option.some.inj (hcell.symm.trans hc0)
    obtain ⟨⟨body1, t3⟩, haf, h⟩ := bind_eq_ok h
    obtain ⟨hok3, hx3, hu3, hr3⟩ := abstract_free_ok hok haf
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs2
    cases Result.ok_injective hs2
    obtain ⟨⟨ty, val⟩, hix, h⟩ := bind_eq_ok h
    have hix' := slice_index_usize_eq' hix
    rw [cast_usize_val] at hix'
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hix'
    rw [hloc] at hix'
    cases hix'
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
    have hro : RawOfNode (arenaCell t3.scope.nodes) n1
        (binderRaw lambda (xs[xs.length - 1]'(by omega)).2
          (rb.close (xs[xs.length - 1]'(by omega)).1 0)) := by
      cases lambda <;> cases Result.ok_injective hn1 <;>
        exact ⟨_, _, rfl, hty.mono hx3, hr3 rb hrb⟩
    obtain ⟨hok4, hx4, hu4, hr4⟩ := terms_node_store_ok hok3 hro hnode
    have hfor' : List.Forall₂ (VarOK t4.scope.nodes v1)
        (iter.iter.slice.val.take (iter.iter.slice.val.length - 1)) (xs.take (xs.length - 1)) := by
      rw [hlen]
      exact (List.forall₂_take (xs.length - 1) hfor).imp (fun _ _ hv => hv.mono (hx3.trans hx4))
    obtain ⟨hok5, hx5, hu5, hr5⟩ := ih _ _ _ _ h hi0 hok4 _ (by simpa [Slice.from_val] using hfor') _ hr4
    refine ⟨hok5, (hx3.trans hx4).trans hx5, hu5.trans (hu4.trans hu3), ?_⟩
    rw [bindRaw_last lambda xs rb hpos]
    exact hr5
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    cases Result.ok_injective h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨hok, ArenaExtends.refl _, rfl, hrb⟩

end Layered.Check
