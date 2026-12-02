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

theorem RecDecoded.of_names {self self' : inductive.Recursors} {N : verified_arena.Arena expr_ast.Node}
    {locals : alloc.vec.Vec (U32 × Option U32)} {elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {dec : RecDec} (hn : self'.names = self.names) (h : RecDecoded self N locals elem dec) :
    RecDecoded self' N locals elem dec := by
  unfold RecDecoded at *
  rw [hn]
  exact h

/-- A constructor's arguments decoded for `Recursors::rule`: its fields' readings and locals, and its
recursive fields. -/
def RuleIn (self : inductive.Recursors) (N : verified_arena.Arena expr_ast.Node)
    (locals : alloc.vec.Vec (U32 × Option U32)) (x : inductive.Ctor × CtorArgsT)
    (y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) : Prop :=
  y.1 = x.1 ∧ List.Forall₂ (RawTermDenotes (arenaCell N)) x.2.1.val y.2.1 ∧
    List.Forall₂ (VarOK N locals) x.2.1.val y.2.2.1 ∧ x.2.1.val.length < 2 ^ 32 ∧
    List.Forall₂ (RecDecoded self N locals) x.2.2.val y.2.2.2

theorem RuleIn.mono {self : inductive.Recursors} {a b : verified_arena.Arena expr_ast.Node}
    {locals : alloc.vec.Vec (U32 × Option U32)} {x : inductive.Ctor × CtorArgsT}
    {y : inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec} (h : RuleIn self a locals x y)
    (hx : ArenaExtends a b) : RuleIn self b locals x y :=
  ⟨h.1, h.2.1.imp fun _ _ hr => hr.mono hx, h.2.2.1.imp fun _ _ hv => hv.mono hx, h.2.2.2.1,
    h.2.2.2.2.imp fun _ _ hd => hd.mono hx⟩

/-- The computation rule `row` built for the decoded constructor `yk.1` with the minor premise at
position `yk.2`. -/
def RuleOut (us : List U32) (N : verified_arena.Arena expr_ast.Node)
    (Pv Mv Miv : List (U32 × RawTerm)) (P M Mi : List RawTerm) (row : env.Rule)
    (yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat) : Prop :=
  row.ctor = yk.1.1.d.name ∧ row.nfields.val = yk.1.2.1.length ∧
    ∃ m, Mi[yk.2]? = some m ∧
      RawTermDenotes (arenaCell N) row.rhs (ruleRaw us Pv Mv Miv P M Mi yk.1.2.2.1 yk.1.2.1 m yk.1.2.2.2)

theorem RuleOut.mono {us : List U32} {a b : verified_arena.Arena expr_ast.Node}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm} {row : env.Rule}
    {yk : (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec) × Nat}
    (h : RuleOut us a Pv Mv Miv P M Mi row yk) (hx : ArenaExtends a b) : RuleOut us b Pv Mv Miv P M Mi row yk := by
  obtain ⟨h1, h2, m, hm, hr⟩ := h
  exact ⟨h1, h2, m, hm, hr.mono hx⟩

/-- `Recursors::rules` loop (`inductive.rs:1680-1686`): the constructors of `induct`, in order, get
their computation rules, the `k`-th with the minor premise at `first` plus the rules before it. -/
theorem rules_loop_ok (self : inductive.Recursors) (b : Bool) (induct : U32) (first : Usize)
    (N0 : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32) :
    ∀ iter ck rules out, inductive.Recursors.rules_loop self iter b ck induct first rules = ok out →
      ∀ Rs, List.Forall₂ (RuleIn self N0 locals) ((sliceRest iter.fst).zip (sliceRest iter.snd)) Rs →
      StoreOK ck.en.t.u.levels ck.en.t.scope → ArenaExtends N0 ck.en.t.scope.nodes → ck.en.locals = locals →
      ∃ new, out.1.val = rules.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ ArenaExtends ck.en.t.scope.nodes out.2.en.t.scope.nodes ∧
        out.2.en.t.u = ck.en.t.u ∧
        List.Forall₂ (RuleOut self.levels.val out.2.en.t.scope.nodes Pv Mv Miv P M Mi) new
          ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx (first.val + rules.val.length)) := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h Rs hR hok hx0 hloc
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨c, a, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz] at hR
    cases hR
    exact ⟨[], by simp, rfl, hok, ArenaExtends.refl _, rfl, by simp⟩
  · rw [hfst, hsnd, List.zip_cons_cons] at hR
    obtain ⟨y, Rs', rfl, hy, hR'⟩ : ∃ y Rs', Rs = y :: Rs' ∧ RuleIn self N0 locals (c, a) y ∧
        List.Forall₂ (RuleIn self N0 locals) ((sliceRest iter1.fst).zip (sliceRest iter1.snd)) Rs' := by
      cases hR with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    obtain ⟨fields, recursive⟩ := a
    obtain ⟨hyc, hFr, hFv, hFs, hD⟩ := hy
    change (if (c.induct != induct) = true then _ else _) = _ at h
    split at h
    · rename_i hne
      have hne' : c.induct ≠ induct := by simpa using hne
      obtain ⟨new, hnew, hck, hok', hx', hu', hall⟩ := ih iter1 ck rules out h Rs' hR' hok hx0 hloc
      refine ⟨new, hnew, hck, hok', hx', hu', ?_⟩
      have : (y :: Rs').filter (fun y => decide (y.1.induct = induct)) = Rs'.filter fun y => decide (y.1.induct = induct) := by
        rw [List.filter_cons_of_neg]; rw [hyc]; simpa using hne'
      rw [this]
      exact hall
    · rename_i heq
      have heq' : c.induct = induct := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using heq
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v : i1.val = first.val + rules.val.length := by
        have := UScalar.add_equiv first (alloc.vec.Vec.len rules)
        rw [hi1] at this
        simpa [alloc.vec.Vec.len] using this.2.1
      obtain ⟨minor, hmin, h⟩ := bind_eq_ok h
      have hminv := Layered.Nbe.slice_index_usize_eq hmin
      obtain ⟨m, hmi, hrm⟩ := forall₂_getElem?_some hMi hminv
      obtain ⟨⟨r, ck1⟩, hrule, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨rules1, hr1, h⟩ := bind_eq_ok h
      subst hloc
      have hD' : List.Forall₂ (RecDecoded { self with k := b } N0 ck.en.locals) (alloc.vec.Vec.deref recursive).val
          y.2.2.2 := by
        simpa [alloc.vec.Vec.deref] using hD.imp fun _ _ hd => RecDecoded.of_names (self' := { self with k := b }) rfl hd
      obtain ⟨hctor, hnf, hck1, hok1, hx1, hu1, hrhs⟩ :=
        rule_ok (self := { self with k := b }) N0 hP hM hMi hPv hMv hMiv (by simpa [alloc.vec.Vec.deref] using hFr)
          (by simpa [alloc.vec.Vec.deref] using hFv) hrm hD'
          ⟨hsmall.1, hsmall.2.1, hsmall.2.2, by simpa [alloc.vec.Vec.deref] using hFs⟩ hok hx0 hrule
      have hloc1 : ck1.en.locals = ck.en.locals := by rw [hck1]
      obtain ⟨new, hnew, hck', hok', hx', hu', hall⟩ :=
        ih iter1 ck1 rules1 out h Rs' hR' hok1 (hx0.trans hx1) hloc1
      have hr1v := Layered.Nbe.vec_push hr1
      refine ⟨r :: new, by rw [hnew, hr1v]; simp, by rw [hck', hck1], hok', hx1.trans hx', by rw [hu', hu1], ?_⟩
      have hf : (y :: Rs').filter (fun y => decide (y.1.induct = induct)) =
          y :: Rs'.filter fun y => decide (y.1.induct = induct) := by
        rw [List.filter_cons_of_pos]; rw [hyc]; simpa using heq'
      rw [hf, List.zipIdx_cons]
      rw [hr1v] at hall
      simp only [List.length_append, List.length_singleton] at hall
      refine .cons ⟨by rw [hctor, hyc], ?_, m, by rw [← hi1v]; exact hmi, hrhs.mono hx'⟩ (by simpa [Nat.add_assoc] using hall)
      rw [hnf]
      simp [Slice.len, alloc.vec.Vec.deref, hFr.length_eq]

/-- `Recursors::rules` (`inductive.rs:1670-1687`). -/
theorem rules_ok {self : inductive.Recursors} {ck ck' : check.Checker} {induct : U32}
    {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (N0 : verified_arena.Arena expr_ast.Node) {locals : alloc.vec.Vec (U32 × Option U32)}
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 locals) self.minors.val Miv)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32)
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    (hR : List.Forall₂ (RuleIn self N0 locals) (ctors.val.zip ctor_args.val) Rs)
    (hloc : ck.en.locals = locals) (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : ArenaExtends N0 ck.en.t.scope.nodes)
    (h : inductive.Recursors.rules self ck induct ctors ctor_args first = ok (rules, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ck'.en.t.u = ck.en.t.u ∧
      List.Forall₂ (RuleOut self.levels.val ck'.en.t.scope.nodes Pv Mv Miv P M Mi) rules.val
        ((Rs.filter fun y => decide (y.1.induct = induct)).zipIdx first.val) := by
  unfold inductive.Recursors.rules at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, hnew, hck, hok', hx', hu', hall⟩ :=
    rules_loop_ok self self.k induct first N0 locals hP hM hMi hPv hMv hMiv hsmall _ ck _ _ h Rs
      (by simpa [sliceRest] using hR) hok hx0 hloc
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', ?_⟩
  rw [hnew]
  simpa [alloc.vec.Vec.new] using hall

/-- A family's info decoded: its index locals, its major premise local and its motive local. -/
def InfoIn (N : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (info : inductive.Info) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK N locals) info.indices.val iq.1 ∧ info.indices.val.length < 2 ^ 32 ∧
    VarOK N locals info.major iq.2.1 ∧ VarOK N locals info.motive iq.2.2

/-- The raw type of a recursor: the parameters, motives, minor premises, indices and major premise
bound over the motive applied to the indices and the major premise. -/
def recTyRaw (Pv Mv Miv : List (U32 × RawTerm)) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) :
    RawTerm :=
  bindRaw false Pv (bindRaw false Mv (bindRaw false Miv (bindRaw false iq.1 (bindRaw false [iq.2.1]
    (.app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1))))))

/-- A generated recursor declaration `d` of the family `ik.1` at position `ik.2`. -/
def DeclOut (self : inductive.Recursors) (N : verified_arena.Arena expr_ast.Node) (Pv Mv Miv : List (U32 × RawTerm))
    (P M Mi : List RawTerm) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (np nInds : Usize) (k : Bool)
    (d : env.Decl) (ik : inductive.Ind × Nat) : Prop :=
  ∃ iq, Is[ik.2]? = some iq ∧ self.names.val[ik.2]? = some d.name ∧ d.params.val = self.universes.val ∧
    d.unsafe_ = ik.1.d.unsafe_ ∧ d.«partial» = false ∧ RawTermDenotes (arenaCell N) d.ty (recTyRaw Pv Mv Miv iq) ∧
    ∃ (rules : alloc.vec.Vec env.Rule) (s : Nat),
      d.kind = .Recursor np ik.1.indices nInds (Slice.len self.minors) rules k ik.1.d.name ∧
      List.Forall₂ (RuleOut self.levels.val N Pv Mv Miv P M Mi) rules.val
        ((Rs.filter fun y => decide (y.1.induct = ik.1.d.name)).zipIdx s)

theorem DeclOut.mono {self : inductive.Recursors} {a b : verified_arena.Arena expr_ast.Node}
    {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize} {k : Bool}
    {d : env.Decl} {ik : inductive.Ind × Nat} (h : DeclOut self a Pv Mv Miv P M Mi Rs Is np nInds k d ik)
    (hx : ArenaExtends a b) : DeclOut self b Pv Mv Miv P M Mi Rs Is np nInds k d ik := by
  obtain ⟨iq, h1, h2, h3, h4, h5, h6, rules, s, h7, h8⟩ := h
  exact ⟨iq, h1, h2, h3, h4, h5, h6.mono hx, rules, s, h7, h8.imp fun _ _ hr => hr.mono hx⟩


/-- `Recursors::declarations` loop (`inductive.rs:1636-1666`): each remaining family gets its recursor
declaration. -/
theorem declarations_loop_ok (self : inductive.Recursors) (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (ctor_args : Slice CtorArgsT) (b : Bool)
    (N0 : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.minors.val Mi)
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
      inductive.Recursors.declarations_loop self inds infos ctors ctor_args iter b ck generated minor_idx = ok out →
      StoreOK ck.en.t.u.levels ck.en.t.scope → ArenaExtends N0 ck.en.t.scope.nodes → ck.en.locals = locals →
      ∃ new, out.1.val = generated.val ++ new ∧ out.2 = { ck with en := { ck.en with t := out.2.en.t } } ∧
        StoreOK out.2.en.t.u.levels out.2.en.t.scope ∧ ArenaExtends ck.en.t.scope.nodes out.2.en.t.scope.nodes ∧
        out.2.en.t.u = ck.en.t.u ∧
        List.Forall₂ (DeclOut self out.2.en.t.scope.nodes Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) b) new
          ((sliceRest iter.iter).zipIdx iter.count.val) := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck generated minor_idx out h hok hx0 hloc
  subst hloc
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, hc⟩
  · simp only at h
    cases Result.ok_injective h
    have : sliceRest iter.iter = [] := by simp [sliceRest]; omega
    rw [this]
    exact ⟨[], by simp, rfl, hok, ArenaExtends.refl _, rfl, by simp⟩
  · have hrest : sliceRest iter.iter = iter.iter.slice.val[iter.iter.i] :: sliceRest iter1.iter := by
      simp only [sliceRest, hsl, hi]
      exact List.drop_eq_getElem_cons hlt
    set x := iter.iter.slice.val[iter.iter.i]
    dsimp only at h
    obtain ⟨info, hinfo, h⟩ := bind_eq_ok h
    obtain ⟨iq, hiq, hiI⟩ := forall₂_getElem?_some hI (Layered.Nbe.slice_index_usize_eq hinfo)
    obtain ⟨hidx, hilen, hmaj, hmot⟩ := hiI
    obtain ⟨⟨ret, t⟩, hret, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, -, hcm, -, -⟩ := hmot
    obtain ⟨hokR, hxR, huR, hrR⟩ := apps_store_ok hok ((RawTermDenotes.free hcm).mono hx0)
      (by rw [show (alloc.vec.Vec.deref info.indices).val = info.indices.val by simp [alloc.vec.Vec.deref]]
          exact (varOK_args hidx).imp fun _ _ h => h.mono hx0) hret
    obtain ⟨⟨ret1, t1⟩, hret1, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hmaj' := hmaj
    obtain ⟨-, -, hcj, -, -⟩ := hmaj'
    obtain ⟨hok1, hx1, hu1, hr1⟩ := app_store_ok hokR hrR ((RawTermDenotes.free hcj).mono (hx0.trans hxR)) hret1
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v : s1.val = [info.major] := by
      simp only [lift] at hs1
      cases Result.ok_injective hs1
      rfl
    have hx01 := (hx0.trans hxR).trans hx1
    obtain ⟨⟨ty, ck1⟩, hb1, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨u1, rfl, hokB1, hxB1, huB1, hrB1⟩ := checker_bind_ok (ck := { ck with en := { ck.en with t := t1 } })
      hok1 (xs := [iq.2.1]) (by rw [hs1v]; exact .cons (hmaj.mono hx01) .nil) (by rw [hs1v]; simp) hr1 hb1
    obtain ⟨⟨ty1, ck2⟩, hb2, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hx02 := hx01.trans hxB1
    obtain ⟨u2, rfl, hokB2, hxB2, huB2, hrB2⟩ := checker_bind_ok hokB1 (xs := iq.1)
      (by simpa [alloc.vec.Vec.deref] using hidx.imp fun _ _ hv => hv.mono hx02)
      (by simpa [alloc.vec.Vec.deref] using hilen) hrB1 hb2
    obtain ⟨⟨ty2, ck3⟩, hb3, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hx03 := hx02.trans hxB2
    obtain ⟨u3, rfl, hokB3, hxB3, huB3, hrB3⟩ := checker_bind_ok hokB2 (xs := Miv)
      (hMiv.imp fun _ _ hv => hv.mono hx03) hsmall.2.2 hrB2 hb3
    obtain ⟨⟨ty3, ck4⟩, hb4, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hx04 := hx03.trans hxB3
    obtain ⟨u4, rfl, hokB4, hxB4, huB4, hrB4⟩ := checker_bind_ok hokB3 (xs := Mv)
      (hMv.imp fun _ _ hv => hv.mono hx04) hsmall.2.1 hrB3 hb4
    obtain ⟨⟨ty4, ck5⟩, hb5, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hx05 := hx04.trans hxB4
    obtain ⟨u5, rfl, hokB5, hxB5, huB5, hrB5⟩ := checker_bind_ok hokB4 (xs := Pv)
      (hPv.imp fun _ _ hv => hv.mono hx05) hsmall.1 hrB4 hb5
    have hx06 := hx05.trans hxB5
    obtain ⟨⟨rules, ck6⟩, hrules, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hck6, hok6, hx6, hu6, hrulesR⟩ := rules_ok (self := { self with k := b }) N0 hP hM hMi hPv hMv hMiv hsmall
      (hR.imp fun _ _ hr => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
        hr.2.2.2.2.imp fun _ _ hd => RecDecoded.of_names (self' := { self with k := b }) rfl hd⟩)
      (by rfl) hokB5 hx06 hrules
    obtain ⟨mi1, hmi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨gen1, hg1, h⟩ := bind_eq_ok h
    have hi3' : i3 = i0 := by
      have := Layered.Nbe.slice_index_usize_eq hi3
      rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
      exact (Option.some.inj this).symm
    subst hi3'
    have hvv : v.val = self.universes.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 self.universes (fun _ _ => rfl)
      rw [hv, WP.spec_ok] at hsp
      exact (congrArg Slice.val hsp).symm
    have hi2v := Layered.Nbe.slice_index_usize_eq hi2
    obtain ⟨new, hnew, hck', hok', hx', hu', hall⟩ := ih iter1 ck6 gen1 mi1 out h hok6 (hx06.trans hx6)
      (by rw [hck6])
    refine ⟨_ :: new, by rw [hnew, Layered.Nbe.vec_push hg1, List.append_assoc]; rfl, by rw [hck', hck6], hok',
      ((((hxR.trans hx1).trans hxB1).trans hxB2).trans hxB3 |>.trans hxB4 |>.trans hxB5 |>.trans hx6).trans hx',
      by rw [hu', hu6, huB5, huB4, huB3, huB2, huB1, hu1, huR], ?_⟩
    rw [hrest, List.zipIdx_cons, ← hc]
    refine .cons ⟨iq, hiq, hi2v, hvv, rfl, rfl, ?_, rules, minor_idx.val, rfl,
      hrulesR.imp fun _ _ hr => hr.mono hx'⟩ hall
    exact (by simpa [recTyRaw] using hrB5.mono (hx6.trans hx'))


/-- `Recursors::declarations` (`inductive.rs:1627-1667`): every family of the block gets its recursor
declaration, in order. -/
theorem declarations_ok {self : inductive.Recursors} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor} {ctor_args : Slice CtorArgsT}
    {decls : alloc.vec.Vec env.Decl} (N0 : verified_arena.Arena expr_ast.Node)
    {P M Mi : List RawTerm} {Pv Mv Miv : List (U32 × RawTerm)}
    (hP : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (arenaCell N0)) self.minors.val Mi)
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
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : ArenaExtends N0 ck.en.t.scope.nodes)
    (h : inductive.Recursors.declarations self ck inds infos ctors ctor_args = ok (decls, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ck'.en.t.u = ck.en.t.u ∧
      List.Forall₂ (DeclOut self ck'.en.t.scope.nodes Pv Mv Miv P M Mi Rs Is i0.params (Slice.len inds) self.k)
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
      hi0 _ ck _ _ _ h hok hx0 rfl
  simp [alloc.vec.Vec.new] at hnew
  refine ⟨hck, hok', hx', hu', ?_⟩
  rw [hnew]
  simpa [sliceRest] using hall

#print axioms rules_loop_ok
#print axioms rules_ok
#print axioms declarations_loop_ok
#print axioms declarations_ok

end Layered.Check
