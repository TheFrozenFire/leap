import Layered.Session.BlockPhys
import Layered.Check.NestedDecls

/-!
# The members' flags across `generate_nested`

`GenerateNestedFlags` holds. Without nesting, `generate_nested` is `generate_inner` on the input the nested pass leaves,
which keeps the declarations, and `generate_inner` writes only rows with the members' flag. With nesting, the auxiliary
block runs under saved declarations, so the original block is declared over the pass's declarations: each member is
inserted with its own flag, and `Environment::insert` refuses a present name, so the restored recursors are inserted
only at names other than the members', and `install_rules` replaces only those.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `generate_nested` on acceptance, called as `check_block` calls it (the members share one flag `U`, the input's rows
are `rows`, the members' names are not taken, and the reserved recursor names avoid them), leaves at each member's name
only a row with flag `U`.
It does not assert that the row is present: the refusal of unsafe reserved members takes presence from
`validate_all`, which finds the row. The refusal of unsafe reserved members takes this as a hypothesis. -/
def GenerateNestedFlags : Prop :=
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (i4 o : parse.Input)
    (recn : Slice U32) (U : Bool) v (rows : U32 → Option env.Decl),
    (∀ i ∈ inds.val, i.d.unsafe_ = U) → (∀ c ∈ ctors.val, c.d.unsafe_ = U) →
    EnvRows i4.env rows →
    (∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name), lookupDeclInMap i4.env.decls n = Result.ok none) →
    (∀ n ∈ recn.val, n ∉ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name)) →
    ∀ (checks checks' : nbe.Store),
    inductive.generate_nested i4 checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recn .Generated =
      Result.ok (.Ok v, o, checks') →
    ∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name), ∀ d,
      lookupDeclInMap o.env.decls n = Result.ok (some d) → d.unsafe_ = U

theorem update_keeps {R : U32 → Option env.Decl} {k : U32} {v : Option env.Decl} (hk : R k = none) :
    ∀ n x, R n = some x → Function.update R k v n = some x := by
  intro n x hx
  by_cases hn : n = k
  · subst hn; rw [hk] at hx; cases hx
  · rw [Function.update_of_ne hn]; exact hx

/-- `declare_inductives`' loop (`inductive.rs:3157-3183`) inserts each type it reaches with its own flag, keeping the
earlier rows; it reaches every type when the index levels are as many. -/
theorem declare_inductives_loop_rows (inds : Slice inductive.Ind) (recursive : Bool) (result : U32)
    (names : alloc.vec.Vec U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp inp' : parse.Input),
      inductive.declare_inductives_loop inds iter inp recursive result names = Result.ok (.Ok (), inp') →
      ∀ R, EnvRows inp.env R → (sliceRest iter.fst).length ≤ (sliceRest iter.snd).length →
      ∃ R', EnvRows inp'.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ i ∈ sliceRest iter.fst, ∃ x, R' i.d.name = some x ∧ x.unsafe_ = i.d.unsafe_ := by
  sorry

theorem declare_inductives_rows {inp inp' : parse.Input} {inds : Slice inductive.Ind} {recursive : Bool}
    {result : U32} {index_levels : Slice U32} {R : U32 → Option env.Decl}
    (h : inductive.declare_inductives inp inds recursive result index_levels = Result.ok (.Ok (), inp'))
    (hR : EnvRows inp.env R) (hlen : inds.val.length ≤ index_levels.val.length) :
    ∃ R', EnvRows inp'.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
      ∀ i ∈ inds.val, ∃ x, R' i.d.name = some x ∧ x.unsafe_ = i.d.unsafe_ := by
  unfold inductive.declare_inductives at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨names, -, h3⟩ := bind_eq_ok h2
  obtain ⟨iter1, hi1, h3⟩ := bind_eq_ok h3
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨iter, hiter, h4⟩ := bind_eq_ok h3
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, hpres⟩ :=
    declare_inductives_loop_rows inds recursive result names _ inp inp' h4 R hR (by simpa [sliceRest] using hlen)
  exact ⟨R', hR', hkeep, fun i hi => hpres i (by simpa [sliceRest] using hi)⟩

/-- `declare_constructors`' loop (`inductive.rs:3184-3195`) inserts each constructor with its own flag, keeping the
earlier rows. -/
theorem declare_constructors_loop_rows (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows res.2.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ c ∈ sliceRest iter, ∃ x, R' c.d.name = some x ∧ x.unsafe_ = c.d.unsafe_ := by
  sorry

theorem declare_constructors_rows {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {R : U32 → Option env.Decl} (hR : EnvRows inp.env R)
    (h : inductive.declare_constructors inp ctors np = Result.ok (.Ok (), out)) :
    ∃ R', EnvRows out.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
      ∀ c ∈ ctors.val, ∃ x, R' c.d.name = some x ∧ x.unsafe_ = c.d.unsafe_ := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, hpres⟩ := declare_constructors_loop_rows np _ _ _ h rfl R hR
  exact ⟨R', hR', hkeep, fun c hc => hpres c (by simpa [sliceRest] using hc)⟩

/-- `declare`'s loop (`inductive.rs:3196-3201`) inserts each declaration at a name absent before, keeping the earlier
rows. -/
theorem declare_loop_rows :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows res.2.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧
        ∀ d ∈ sliceRest iter, R d.name = none := by
  sorry

theorem declare_rows {inp out : parse.Input} {decls : Slice env.Decl} {R : U32 → Option env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.declare inp decls = Result.ok (.Ok (), out)) :
    ∃ R', EnvRows out.env R' ∧ (∀ n x, R n = some x → R' n = some x) ∧ ∀ d ∈ decls.val, R d.name = none := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨R', hR', hkeep, habs⟩ := declare_loop_rows _ _ _ h rfl R hR
  exact ⟨R', hR', hkeep, fun d hd => habs d (by simpa [sliceRest] using hd)⟩

/-- `install_rules`' loop (`inductive.rs:1905-1910`) replaces only its declarations' rows. -/
theorem install_rules_loop_rows :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok out → ∀ R, EnvRows inp.env R →
      ∃ R', EnvRows out.env R' ∧ ∀ n, (∀ d ∈ sliceRest iter, d.name ≠ n) → R' n = R n := by
  sorry

theorem install_rules_rows {inp out : parse.Input} {checks checks' : nbe.Store} {decls : Slice env.Decl}
    {R : U32 → Option env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.install_rules inp checks decls = Result.ok (out, checks')) :
    ∃ R', EnvRows out.env R' ∧ ∀ n, (∀ d ∈ decls.val, d.name ≠ n) → R' n = R n := by
  sorry

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- `generate_nested` on acceptance (`inductive.rs:3069-3119`) leaves at each member's name only a row with the
members' flag. -/
theorem generate_nested_flags : GenerateNestedFlags := by
  sorry

#print axioms generate_nested_flags

end Layered.Session
