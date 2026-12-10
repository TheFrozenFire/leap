import Layered.Check.MinorPremise
import Layered.Check.RecursorRule

/-!
# Recursor Declarations (`inductive.rs`: `Recursors::rules`, `Recursors::declarations`)

Each family's recursor type binds the parameters, motives, minor premises, indices and major premise
over the motive applied to the indices and the major premise. Its computation rules are those of the
constructors of the family, in order, the `k`-th using the minor premise after the minor premises of
the earlier families' constructors.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A recursive field decoded for `Recursors::rule`. -/
abbrev RecDec := U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)

/-- A constructor's fields and recursive fields, as `minor_premises` returns them. -/
abbrev CtorArgsT := alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)

theorem RecDecoded.of_names {self self' : inductive.Recursors} {N : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {dec : RecDec} (hn : self'.names = self.names) (h : RecDecoded self N locals elem dec) :
    RecDecoded self' N locals elem dec := by
  unfold RecDecoded at *
  rw [hn]
  exact h

/-- A constructor's arguments decoded for `Recursors::rule`: its fields' readings and locals, and its
recursive fields. -/
def RuleIn (self : inductive.Recursors) (N : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32)) (x : inductive.Ctor × CtorArgsT)
    (y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) : Prop :=
  y.1 = x.1 ∧ List.Forall₂ (RawTermDenotes (termCell N)) x.2.1.val y.2.1 ∧
    List.Forall₂ (VarOK N locals) x.2.1.val y.2.2.1 ∧ x.2.1.val.length < 2 ^ 32 ∧
    List.Forall₂ (RecDecoded self N locals) x.2.2.val y.2.2.2

theorem RuleIn.mono {self : inductive.Recursors} {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {x : inductive.Ctor × CtorArgsT}
    {y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec} (h : RuleIn self a locals x y)
    (hx : TermArenasExtend a b) : RuleIn self b locals x y :=
  ⟨h.1, h.2.1.imp fun _ _ hr => hr.mono hx.cells, h.2.2.1.imp fun _ _ hv => hv.mono hx, h.2.2.2.1,
    h.2.2.2.2.imp fun _ _ hd => hd.mono hx⟩
/-- The computation rule `row` built for the decoded constructor `yk.1` with the minor premise at
position `yk.2`. -/
def RuleOut (us : List U32) (N : scope_backend.Storage)
    (Pv Mv Miv : List (U32 × RawTerm)) (P M Mi : List RawTerm) (row : env.Rule)
    (yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat) : Prop :=
  row.ctor = yk.1.1.d.name ∧ row.nfields.val = yk.1.2.1.length ∧
    ∃ m, Mi[yk.2]? = some m ∧
      RawTermDenotes (termCell N) row.rhs (ruleRaw us Pv Mv Miv P M Mi yk.1.2.2.1 yk.1.2.1 m yk.1.2.2.2)

theorem RuleOut.mono {us : List U32} {a b : scope_backend.Storage}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm} {row : env.Rule}
    {yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat}
    (h : RuleOut us a Pv Mv Miv P M Mi row yk) (hx : TermArenasExtend a b) : RuleOut us b Pv Mv Miv P M Mi row yk := by
  obtain ⟨h1, h2, m, hm, hr⟩ := h
  exact ⟨h1, h2, m, hm, hr.mono hx.cells⟩
theorem checker_bind_scopeOnly {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  obtain ⟨t', rfl, hs⟩ := checker_bind_scope h
  exact hs

theorem app_scope {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.app at h
  exact terms_node_scopeOnly h

/-- `Recursors::rule`'s loop writes only the checker's term scope. -/
theorem rule_loop_scope (self : inductive.Recursors) :
    ∀ (iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (ck : check.Checker) (ihs : alloc.vec.Vec U32) (res : check.Checker × alloc.vec.Vec U32),
      inductive.Recursors.rule_loop self iter ck ihs = Result.ok res → ScopeOnly ck.en.t res.1.en.t := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    exact ScopeOnly.refl _
  | some e =>
    obtain ⟨f, j, is, xs⟩ := e
    simp only at h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, t1⟩, h1, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r1, t2⟩, h2, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r2, t3⟩, h3, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, t4⟩, h4, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r4, t5⟩, h5, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨fx, t6⟩, h6, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r5, t7⟩, h7, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨i1, ck1⟩, h8, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ihs1, -, h⟩ := bind_eq_ok h
    have hs7 : ScopeOnly ck.en.t t7 :=
      ((((((constant_scope h1).trans (apps_scope h2)).trans (apps_scope h3)).trans (apps_scope h4)).trans
        (apps_scope h5)).trans (apps_scope h6)).trans (app_scope h7)
    exact (hs7.trans (checker_bind_scopeOnly h8)).trans (ih iter1 ck1 ihs1 res h)

/-- `Recursors::rule` writes only the checker's term scope. -/
theorem rule_scope {self : inductive.Recursors} {ck ck' : check.Checker} {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)} {row : env.Rule}
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = Result.ok (row, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  unfold inductive.Recursors.rule at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨c, ihs⟩, hl, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs, t⟩, h1, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs1, t1⟩, h2, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs2, ck1⟩, h3, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs3, ck2⟩, h4, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs4, ck3⟩, h5, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rhs5, ck4⟩, h6, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  exact (((((rule_loop_scope self _ ck _ _ hl).trans (apps_scope h1)).trans (apps_scope h2)).trans
    (checker_bind_scopeOnly h3)).trans ((checker_bind_scopeOnly h4).trans
      ((checker_bind_scopeOnly h5).trans (checker_bind_scopeOnly h6))))

/-- `Recursors::rules` loop (`inductive.rs:1680-1686`): the constructors of `induct`, in order, get
their computation rules, the `k`-th with the minor premise at `first` plus the rules before it. -/
theorem rules_loop_ok (self : inductive.Recursors) (b : Bool) (induct : U32) (first : Usize)
    (N0 : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32) :
    ∀ iter ck rules out, inductive.Recursors.rules_loop self iter b ck induct first rules = Result.ok out →
      ∀ Rs, List.Forall₂ (RuleIn self N0 locals) ((sliceRest iter.fst).zip (sliceRest iter.snd)) Rs →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      first.val + rules.val.length ≤ self.minors.val.length →
      ∃ new, out.1.val = rules.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ TermArenasExtend ck.en.t.scope out.2.en.t.scope ∧
        ScopeOnly ck.en.t out.2.en.t ∧
        first.val + out.1.val.length ≤ self.minors.val.length ∧
        List.Forall₂ (RuleOut self.levels.val out.2.en.t.scope Pv Mv Miv P M Mi) new
          ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx (first.val + rules.val.length)) := by
  sorry

/-- `Recursors::rules` (`inductive.rs:1670-1687`). -/
theorem rules_ok {self : inductive.Recursors} {ck ck' : check.Checker} {induct : U32}
    {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (N0 : scope_backend.Storage) {locals : alloc.vec.Vec (U32 × Option U32)}
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 locals) (ctors.val.zip ctor_args.val) Rs)
    (hloc : ck.en.locals = locals) (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (hfirst : first.val ≤ self.minors.val.length)
    (h : inductive.Recursors.rules self ck induct ctors ctor_args first = Result.ok (rules, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧ ScopeOnly ck.en.t ck'.en.t ∧
      first.val + rules.val.length ≤ self.minors.val.length ∧
      List.Forall₂ (RuleOut self.levels.val ck'.en.t.scope Pv Mv Miv P M Mi) rules.val
        ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx first.val) := by
  unfold inductive.Recursors.rules at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, hnew, hck, hok', hx', hu', hbound, hall⟩ :=
    rules_loop_ok self self.k induct first N0 locals hP hM hMi hPv hMv hMiv hsmall _ ck _ _ h Rs
      (by simpa [sliceRest] using hR) hok hx0 hloc (by simpa [alloc.vec.Vec.new] using hfirst)
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', hbound, ?_⟩
  rw [hnew]
  simpa [alloc.vec.Vec.new] using hall

/-- A family's info decoded: its index locals, its major premise local and its motive local. -/
def InfoIn (N : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (info : inductive.Info) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK N locals) info.indices.val iq.1 ∧ info.indices.val.length < 2 ^ 32 ∧
    VarOK N locals info.major iq.2.1 ∧ VarOK N locals info.motive iq.2.2

/-- The raw type of a recursor: the parameters, motives, minor premises, indices and major premise
bound over the motive applied to the indices and the major premise. -/
def recTyRaw (Pv Mv Miv : List (U32 × RawTerm)) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) :
    RawTerm :=
  bindRaw false Pv (bindRaw false Mv (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1])
    (.app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1))))))

/-- The number of constructors of the families before position `k`: the position of the first minor
premise of family `k`. -/
def prevCtorCount (inds : List inductive.Ind)
    (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)) (k : Nat) : Nat :=
  ((inds.take k).map fun ind => (Rs.filter fun y => decide (y.1.induct = ind.d.name)).length).sum

theorem prevCtorCount_succ {inds : List inductive.Ind}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)} {k : Nat} {x : inductive.Ind}
    (hx : inds[k]? = some x) :
    prevCtorCount inds Rs (k + 1) = prevCtorCount inds Rs k + (Rs.filter fun y => decide (y.1.induct = x.d.name)).length := by
  unfold prevCtorCount
  rw [List.take_add_one, hx]
  simp [List.map_append, List.sum_append]

/-- A generated recursor declaration `d` of the family `ik.1` at position `ik.2` of the block `inds`. -/
def DeclOut (self : inductive.Recursors) (inds : List inductive.Ind) (N : scope_backend.Storage)
    (Pv Mv Miv : List (U32 × RawTerm))
    (P M Mi : List RawTerm) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (np nInds : Usize) (k : Bool)
    (d : env.Decl) (ik : inductive.Ind × Nat) : Prop :=
  ∃ iq, Is[ik.2]? = some iq ∧ self.names.val[ik.2]? = some d.name ∧ d.params.val = self.universes.val ∧
    d.unsafe_ = ik.1.d.unsafe_ ∧ d.«partial» = false ∧ RawTermDenotes (termCell N) d.ty (recTyRaw Pv Mv Miv iq) ∧
    ∃ rules : alloc.vec.Vec env.Rule,
      d.kind = .Recursor np ik.1.indices nInds (Slice.len self.minors) rules k ik.1.d.name ∧
      List.Forall₂ (RuleOut self.levels.val N Pv Mv Miv P M Mi) rules.val
        ((Rs.filter fun y => decide (y.1.induct = ik.1.d.name)).zipIdx (prevCtorCount inds Rs ik.2))

theorem DeclOut.mono {self : inductive.Recursors} {inds : List inductive.Ind} {a b : scope_backend.Storage}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize} {k : Bool}
    {d : env.Decl} {ik : inductive.Ind × Nat} (h : DeclOut self inds a Pv Mv Miv P M Mi Rs Is np nInds k d ik)
    (hx : TermArenasExtend a b) : DeclOut self inds b Pv Mv Miv P M Mi Rs Is np nInds k d ik := by
  obtain ⟨iq, h1, h2, h3, h4, h5, h6, rules, h7, h8⟩ := h
  exact ⟨iq, h1, h2, h3, h4, h5, h6.mono hx.cells, rules, h7, h8.imp fun _ _ hr => hr.mono hx⟩
/-- `Recursors::declarations` loop (`inductive.rs:1636-1666`): each remaining family gets its recursor
declaration. -/
theorem declarations_loop_ok (self : inductive.Recursors) (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (ctor_args : Slice CtorArgsT) (b : Bool)
    (N0 : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    (hI : List.Forall₂ (InfoIn N0 locals) infos.val Is)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 locals) (ctors.val.zip ctor_args.val) Rs)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0) :
    ∀ iter ck generated minor_idx out,
      inductive.Recursors.declarations_loop self inds infos ctors ctor_args iter b ck generated minor_idx = Result.ok out →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      iter.iter.slice = inds → iter.iter.i = iter.count.val → minor_idx.val = prevCtorCount inds.val Rs iter.count.val → minor_idx.val ≤ self.minors.val.length →
      ∃ new, out.1.val = generated.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ TermArenasExtend ck.en.t.scope out.2.en.t.scope ∧
        ScopeOnly ck.en.t out.2.en.t ∧
        List.Forall₂ (DeclOut self inds.val out.2.en.t.scope Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) b) new
          ((sliceRest iter.iter).zipIdx iter.count.val) := by
  sorry

/-- `Recursors::declarations` (`inductive.rs:1627-1667`): every family of the block gets its recursor
declaration, in order. -/
theorem declarations_ok {self : inductive.Recursors} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT}
    {decls : alloc.vec.Vec env.Decl} (N0 : scope_backend.Storage)
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 ck.en.locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 ck.en.locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 ck.en.locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    (hI : List.Forall₂ (InfoIn N0 ck.en.locals) infos.val Is)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 ck.en.locals) (ctors.val.zip ctor_args.val) Rs)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (h : inductive.Recursors.declarations self ck inds infos ctors ctor_args = Result.ok (decls, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧ ScopeOnly ck.en.t ck'.en.t ∧
      List.Forall₂ (DeclOut self inds.val ck'.en.t.scope Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) self.k)
        decls.val (inds.val.zipIdx 0) := by
  unfold inductive.Recursors.declarations at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, hnew, hck, hok', hx', hu', hall⟩ :=
    declarations_loop_ok self inds infos ctors ctor_args self.k N0 ck.en.locals hP hM hMi hPv hMv hMiv hsmall hI hR
      hi0 _ ck _ _ _ h hok hx0 rfl rfl rfl (by simp [prevCtorCount]) (Nat.zero_le _)
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', ?_⟩
  rw [hnew]
  simpa [sliceRest] using hall

#print axioms rules_loop_ok
#print axioms rules_ok
#print axioms declarations_loop_ok
#print axioms declarations_ok

end Layered.Check
