import Layered.Check.Local

/-!
# Binding Checker Locals (`check.rs`: `bind`)

`Checker::bind vars body lambda` closes the locals `vars` over `body`, innermost last, into a
`λ`- or `Π`-telescope whose binder types are the locals' recorded types.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models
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
def VarOK (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (h : U32) (p : U32 × RawTerm) : Prop :=
  ∃ ty val, termCell nodes h.val = some (.Free p.1) ∧ locals.val[p.1.val]? = some (ty, val) ∧
    RawTermDenotes (termCell nodes) ty p.2

theorem VarOK.mono {a b : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {h : U32} {p : U32 × RawTerm} (hv : VarOK a locals h p) (hx : TermArenasExtend a b) :
    VarOK b locals h p := by
  obtain ⟨ty, val, hc, hl, hr⟩ := hv
  exact ⟨ty, val, hx.cells _ _ hc, hl, hr.mono hx.cells⟩

private theorem slice_index_usize_eq' {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

private theorem free_index_lt {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} {e v : U32}
    (h : TermStoreOK L s) (hcell : termCell s e.val = some (.Free v)) :
    v.val < 2 ^ 32 - 1 := by
  obtain ⟨p, hp⟩ := termCell_packed hcell
  have hm := h.cells e p (.free v) hp (.free hcell)
  by_cases hs : inlineFree p < scope_backend.FREE_SAT
  · have h1 := hm.freeInline hs
    have h2 : (inlineFree p).val < 256 := by scalar_tac
    simp only [RawTerm.freeBound] at h1
    omega
  · obtain ⟨f, -, hf, -⟩ := hm.freeSat hs
    simp only [RawTerm.freeBound] at hf
    have := U32.le_max f
    omega

/-- `bind`'s general loop (`check.rs:289-300`): abstracts each variable in turn, last first. -/
theorem bind_loop1_ok (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (nx : U32) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 : Bool) (fl : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 nx mode wanted i1 i2 i3 b2 a b3 i4
        v4 o1 b4 fl body lambda = Result.ok out →
      iter.iter.i = 0 → StoreOK t.u.levels t.scope →
      ∀ xs, List.Forall₂ (VarOK t.scope v1) iter.iter.slice.val xs →
      ∀ rb, RawTermDenotes (termCell t.scope) body rb →
      StoreOK out.1.u.levels out.1.scope ∧ TermArenasExtend t.scope out.1.scope ∧ out.1.u = t.u ∧
        RawTermDenotes (termCell out.1.scope) out.2 (bindRaw lambda xs rb) := by
  sorry

theorem binderRaw_absRange (lam : Bool) (T b : RawTerm) (lo hi d : Nat) :
    (binderRaw lam T b).absRange lo hi d = binderRaw lam (T.absRange lo hi d) (b.absRange lo hi (d + 1)) := by
  cases lam <;> rfl

theorem range_rev_next {r : core.ops.range.Range U32} {o : Option U32}
    {it : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) ⟨r⟩ = Result.ok (o, it)) :
    (r.start.val < r.«end».val → ∃ e' : U32, e'.val = r.«end».val - 1 ∧ o = some e' ∧
      it = ⟨{ r with «end» := e' }⟩) ∧ (¬ r.start.val < r.«end».val → o = none) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  obtain ⟨⟨o1, r1⟩, hnb, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked] at hnb
  obtain ⟨lt, hlt, hnb⟩ := bind_eq_ok hnb
  have hltv : lt = decide (r.start.val < r.«end».val) := by
    simp only [liftFun2, core.cmp.impls.PartialOrdU32.lt] at hlt
    exact (Result.ok_injective hlt).symm
  subst hltv
  by_cases hc : r.start.val < r.«end».val
  · simp only [hc, decide_true, ↓reduceIte] at hnb
    simp only [show (1#usize).val ≤ r.«end».val from by simp; omega, ↓reduceDIte, bind_ok] at hnb
    cases Result.ok_injective hnb
    exact ⟨fun _ => ⟨_, by simp, rfl, rfl⟩, fun h' => absurd hc h'⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hnb
    cases Result.ok_injective hnb
    exact ⟨fun h' => absurd h' hc, fun _ => rfl⟩

/-- The consecutive variables `lo, lo + 1, …` of `bind`'s fast path, with their recorded types. -/
def RangeVarsOK (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (lo : Nat) (xs : List (U32 × RawTerm)) : Prop :=
  ∀ j (hj : j < xs.length), (xs[j]).1.val = lo + j ∧
    ∃ ty val, locals.val[lo + j]? = some (ty, val) ∧ RawTermDenotes (termCell nodes) ty (xs[j]).2

theorem RangeVarsOK.mono {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lo : Nat} {xs : List (U32 × RawTerm)}
    (h : RangeVarsOK a locals lo xs) (hx : TermArenasExtend a b) : RangeVarsOK b locals lo xs := by
  intro j hj
  obtain ⟨h1, ty, val, h2, h3⟩ := h j hj
  exact ⟨h1, ty, val, h2, h3.mono hx.cells⟩

/-- `bind`'s consecutive loop (`check.rs:274-286`): binds the locals `lo, …, end - 1`, last first,
abstracting each binder type over the locals before it. -/
theorem bind_loop0_ok (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (nx : U32) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 : Bool)
    (fl : Option nbe.Failure) (o2 : Option inductive.Gadgets) (lambda : Bool) (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 nx mode wanted i1 i2 i3 b2 a b3 i4
        v4 o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok out →
      iter.iter.start = lo → lo.val ≤ iter.iter.«end».val → StoreOK t.u.levels t.scope →
      ∀ xs, xs.length = iter.iter.«end».val - lo.val → RangeVarsOK t.scope v1 lo.val xs →
      ∀ S, RawTermDenotes (termCell t.scope) body (S.absRange lo.val iter.iter.«end».val 0) →
      StoreOK out.1.u.levels out.1.scope ∧ TermArenasExtend t.scope out.1.scope ∧ out.1.u = t.u ∧
        RawTermDenotes (termCell out.1.scope) out.2 (bindRaw lambda xs S) := by
  sorry

private theorem cast_usize_u32_val' {x : Usize} (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

/-- `consecutive`'s loop (`check.rs:258-265`): `true` means each variable from position `i5` on is
one above its predecessor. -/
theorem consecutive_loop_ok (self : check.Checker) (vars : Slice U32) (t : term.Terms) (s : nbe.Store)
    (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (nx : U32) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 : Bool)
    (fl : Option nbe.Failure) (o2 : Option inductive.Gadgets) (L : alloc.vec.Vec (U32 × Option U32))
    (xs : List (U32 × RawTerm)) (hok : StoreOK t.u.levels t.scope)
    (hfor : List.Forall₂ (VarOK t.scope L) vars.val xs) :
    ∀ (i5 : Usize),
      check.Checker.consecutive_loop self vars t s v v1 v2 t1 t2 v3 i b k o b1 nx mode wanted i1 i2 i3 b2 a b3 i4
        v4 o1 b4 fl o2 i5 = Result.ok true →
      1 ≤ i5.val → ∀ j (hj : j < xs.length), i5.val ≤ j →
        (xs[j]).1.val = (xs[j - 1]'(by omega)).1.val + 1 := by
  sorry

/-- `Checker::bind` (`check.rs:266-302`): both the consecutive fast path and the general path build
`bindRaw`. -/
theorem checker_bind_ok {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    {xs : List (U32 × RawTerm)} {rb : RawTerm} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hfor : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) vars.val xs)
    (hsmall : vars.val.length < 2 ^ 32)
    (hrb : RawTermDenotes (termCell ck.en.t.scope) body rb)
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    ∃ t' : term.Terms, ck' = { ck with en := { ck.en with t := t' } } ∧ StoreOK t'.u.levels t'.scope ∧
      TermArenasExtend ck.en.t.scope t'.scope ∧ t'.u = ck.en.t.u ∧
      RawTermDenotes (termCell t'.scope) r (bindRaw lambda xs rb) := by
  sorry

end Layered.Check
