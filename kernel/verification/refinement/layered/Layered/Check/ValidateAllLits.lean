import Layered.Check.QuotientDecls
import Layered.Check.ValidateAllDeps

/-!
# The Literals `validate_all` Checks (`inductive.rs:981-1000`)

`validate_all` runs the dependency walk over the type of every name of the block and over the right-hand side of
every rule of a recursor among them. The walk checks the literal support of every literal below each root, so the
roots' literals are spelled, and the marks keep their literal support.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `check_dependencies` (`parse.rs:1529-1545`) in either mode: the marks keep their literal support and every
literal below the root has its support spelled. -/
theorem dep_literals {self self' : parse.Input} {root : U32} (hnt : NameTablesOK self.env)
    (hwf : TermStoreWF self.t.scope) (hdc : DepClosed self) (hlit : LiteralAdmission self)
    (h : parse.Input.check_dependencies self root = Result.ok (.Ok (), self')) :
    LiteralAdmission self' ∧ ∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm := by
  sorry

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:988-992`): every rule right-hand side has the
support of its literals spelled. -/
theorem validate_rules_lits {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → TermStoreWF input.t.scope → NameTablesOK input.env →
        DepClosed input → LiteralAdmission input →
        DepClosed inp' ∧ LiteralAdmission inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧
        inp'.views = input.views ∧
        ∀ r ∈ sliceRest iter, ∀ nm, LiteralAt (termCell input.t.scope) r.rhs nm → Spelled input.env nm := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hnt hdc hlit
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, hlit, rfl, rfl, rfl, by rw [hnil]; intro r hr; cases hr⟩
  | some rule =>
    simp only at h1
    have hcons : sliceRest iter = rule :: sliceRest iter2 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      cases hres
    | Ok u =>
      cases u
      obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hwf hdc hcd
      obtain ⟨hlit1, hroot⟩ := dep_literals hnt hwf hdc hlit hcd
      obtain ⟨hdc', hlit', ht', he', hv', hall⟩ :=
        ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) (by rw [h1e]; exact hnt) hdc1 hlit1
      refine ⟨hdc', hlit', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, fun r hr nm hl => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hroot nm hl
      · rw [← h1e]
        exact hall r hr nm (by rw [h1t]; exact hl)

/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`): the type of every name it revisits, and every rule
right-hand side of a recursor among them, has the support of its literals spelled, and the marks keep their literal
support. -/
theorem validate_all_loop_lits (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      NameTablesOK inp.env → DepClosed inp → LiteralAdmission inp →
      LiteralAdmission res.2 ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        (∀ nm, LiteralAt (termCell inp.t.scope) d.ty nm → Spelled inp.env nm) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ lnm,
          LiteralAt (termCell inp.t.scope) r.rhs lnm → Spelled inp.env lnm := by
  sorry

/-- `inductive::validate_all` (`inductive.rs:981-1000`): the type of every name of `used`, and every rule right-hand
side of a recursor among them, has the support of its literals spelled, and the marks keep their literal support. -/
theorem validate_all_lits (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hdc : DepClosed inp) (hlit : LiteralAdmission inp) :
    LiteralAdmission inp' ∧ ∀ n, SetMem used n → ∀ d, rows n = some d →
      (∀ nm, LiteralAt (termCell inp.t.scope) d.ty nm → Spelled inp.env nm) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ lnm,
        LiteralAt (termCell inp.t.scope) r.rhs lnm → Spelled inp.env lnm := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨hlit', hall⟩ := validate_all_loop_lits hbv _ _ _ h rfl hrows hok hlw hinst hnt hdc hlit
  exact ⟨hlit', fun n hn => hall n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

end Layered.Check
