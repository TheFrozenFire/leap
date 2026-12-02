import Layered.Check.TypeFormers

/-!
# Constructors of an Inductive Block (`inductive.rs`: `check_ctors`)

`check_ctor_loop` checks a constructor's return type after its telescope: every index argument is
independent of the recursive fields, and the constructor's metadata names its family, its arity and
its position.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

theorem opt_ne_false {o : Option U32} {x : U32}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU32)) o
      (some x) = ok false) : o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

theorem core_slice_get_eq {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) : o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- `inductive::check_ctor` loop (`inductive.rs:1361-1375`): an accepted walk over the index arguments
leaves the checker unchanged; each index is independent of the recursive fields, and the family at
`idx` owns the constructor at its position with the declared number of fields. -/
theorem check_ctor_loop_ok (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice expr_ast.Node)
      (s1 : Slice scope_backend.Meta) (e : env.Environment) (c1 : synthetic.Context)
      (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta) (e1 : env.Environment)
      (c2 : synthetic.Context)
      (out : _root_.Sum ((core.result.Result (Bool × (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic)) × check.Checker) (Bool × check.Checker)),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 e c1 s2 s3 e1 c2 = ok out →
      TermStoreOK ck.en.t.u.levels ck.en.t.scope →
      (∀ x ∈ sliceRest iter, x.val < arenaLen ck.en.t.scope.nodes) →
      ∀ b ck', out = .inr (b, ck') →
        ck' = ck ∧ b = reflexive ∧
        (∀ x ∈ sliceRest iter, ∀ raw, RawTermDenotes (arenaCell ck.en.t.scope.nodes) x raw →
          ∀ y ∈ rf.val, ∀ j, arenaCell ck.en.t.scope.nodes y.val = some (.Free j) → ¬ FreeIn j raw) ∧
        ∃ i1, inds.val[idx.val]? = some i1 ∧ i1.d.name = c.induct ∧ np.val ≤ count.val ∧
          count.val - np.val = c.fields.val ∧ i1.ctors.val[c.index.val]? = some c.d.name := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 e c1
    s2 s3 e1 c2 out h0 hok hlt b ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  obtain ⟨s4, hs4, hB⟩ := bind_eq_ok hA
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    obtain ⟨i1, hi1, hC⟩ := bind_eq_ok hs4
    obtain ⟨s5, hs5, hD⟩ := bind_eq_ok hC
    cases s5 with
    | inl _ =>
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | inr p =>
      cases Result.ok_injective hD
      cases Result.ok_injective hB
      cases hout
      split at hs5
      · cases Result.ok_injective hs5
      · rename_i hname
        obtain ⟨s6, hs6, hE⟩ := bind_eq_ok hs5
        cases s6 with
        | inl _ => cases Result.ok_injective hE
        | inr p' =>
          cases Result.ok_injective hE
          split at hs6
          · cases Result.ok_injective hs6
          · rename_i hcnt
            obtain ⟨i2, hi2, hF⟩ := bind_eq_ok hs6
            obtain ⟨s7, hs7, hG⟩ := bind_eq_ok hF
            cases s7 with
            | inl _ => cases Result.ok_injective hG
            | inr p'' =>
              cases Result.ok_injective hG
              split at hs7
              · cases Result.ok_injective hs7
              · rename_i hfld
                obtain ⟨o1, ho1, hH⟩ := bind_eq_ok hs7
                obtain ⟨bb, hbb, hI⟩ := bind_eq_ok hH
                cases bb with
                | true => cases Result.ok_injective hI
                | false =>
                  cases Result.ok_injective hI
                  have hge : np.val ≤ count.val := Nat.le_of_not_lt hcnt
                  have hi2v := usize_sub_val hi2 hge
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hname hfld
                  refine ⟨rfl, rfl, fun x hx => (by rw [hnil] at hx; cases hx), i1, ?_, hname, hge, ?_, ?_⟩
                  · rw [← slice_index_usize_eq hi1]
                  · rw [← hi2v, hfld]
                  · rw [← opt_ne_false hbb]
                    rw [core_slice_get_eq ho1]
                    simp [alloc.vec.Vec.deref]
  | some index =>
    have hrest' : sliceRest iter = index :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys => rw [hr] at ho hrest; simp at ho hrest; rw [ho, hrest]
    obtain ⟨r, hr, hC⟩ := bind_eq_ok hs4
    obtain ⟨r1, hr1, hD⟩ := bind_eq_ok hC
    unfold core.result.Result.map_err at hr1
    cases r with
    | Err _ =>
      obtain ⟨_, _, hr1'⟩ := bind_eq_ok hr1
      cases Result.ok_injective hr1'
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | Ok u =>
      cases Result.ok_injective hr1
      cases Result.ok_injective hD
      have hlt0 : index.val < arenaLen ck.en.t.scope.nodes := hlt index (by rw [hrest']; exact List.mem_cons_self)
      obtain ⟨rawi, hrawi⟩ := hok.decodes index hlt0
      have hind := independent_sound hok hrawi hr
      obtain ⟨rfl, rfl, hall, hmeta⟩ := ih ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter1 i s s1 e c1 s2 s3 e1 c2 out hB hok
        (fun x hx => hlt x (by rw [hrest']; exact List.mem_cons_of_mem _ hx)) b ck' hout
      refine ⟨rfl, rfl, fun x hx raw hraw => ?_, hmeta⟩
      rw [hrest'] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := RawTermDenotes.functional hraw hrawi
        subst this
        simpa [alloc.vec.Vec.deref] using hind
      · exact hall x hx raw hraw


/-! ### The telescope step -/

/-- Handles of checker locals in the order they were opened: `Free` nodes of recorded locals whose
indices strictly increase. -/
def OpenedRun (nodes : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (vs : List U32) (qs : List (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK nodes locals) vs qs ∧ qs.Pairwise (fun a b => a.1.val < b.1.val)

theorem VarOK.lt_len {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK nodes locals v q) : q.1.val < locals.val.length := by
  obtain ⟨_, _, _, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hl).1

theorem VarOK.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK a locals v q) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : VarOK b locals' v q := by
  obtain ⟨added, hl⟩ := hl
  have hlt := h.lt_len
  obtain ⟨ty, val, hc, hloc, hr⟩ := h
  exact ⟨ty, val, hx _ _ hc, by rw [hl, List.getElem?_append_left hlt]; exact hloc, hr.mono hx⟩

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 m1 : List α} {l2 m2 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) : List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem OpenedRun.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun a locals vs qs) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : OpenedRun b locals' vs qs :=
  ⟨h.1.imp (fun _ _ hv => hv.grow hx hl), h.2⟩

theorem OpenedRun.push {a : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} {v : U32} {q : U32 × RawTerm} (h : OpenedRun a locals vs qs)
    (hv : VarOK a locals v q) (hgt : ∀ p ∈ qs, p.1.val < q.1.val) :
    OpenedRun a locals (vs ++ [v]) (qs ++ [q]) :=
  ⟨forall₂_append' h.1 (.cons hv .nil), List.pairwise_append.mpr ⟨h.2, by simp, fun p hp b hb => by
    simp only [List.mem_singleton] at hb
    subst hb
    exact hgt p hp⟩⟩

theorem pairwise_lt_length_le {l : List Nat} {N : Nat} (h : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < N) :
    l.length ≤ N := by
  have hk : ∀ k (hk : k < l.length), k ≤ l[k] := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := List.pairwise_iff_getElem.mp h k (k + 1) (by omega) hk (by omega)
      have h2 := ih (by omega)
      omega
  cases hl : l.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h1 := hk n (by omega)
    have h2 := hb (l[n]'(by omega)) (List.getElem_mem (by omega : n < l.length))
    omega

/-- Field domains avoid the block's names, literal occurrences included. -/
def PosAvoid (ev : env.Environment) (cx : synthetic.Context) (nm : alloc.vec.Vec U32) (a : RawTerm) : Prop :=
  ¬ Occ (alloc.vec.Vec.deref nm).val
    (inductive.literal_has_occ ev cx (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref nm) = ok true)
    (inductive.literal_has_occ ev cx (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref nm) = ok true) a

/-- A term independent of the locals of the earlier fields. -/
def PosIndep (nodes : verified_arena.Arena expr_ast.Node) (earlier : Slice U32) (a : RawTerm) : Prop :=
  ∀ x ∈ earlier.val, ∀ i, arenaCell nodes x.val = some (.Free i) → ¬ FreeIn i a

/-- A constructor's parameter domain `d` converts with the type of the block's parameter `p`, a checker
local. -/
def ParamCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (d p : U32) : Prop :=
  ∃ (i pt : U32) (o : Option U32) (va vb : CVal), arenaCell en.t.scope.nodes p.val = some (.Free i) ∧
    en.locals.val[i.val]? = some (pt, o) ∧ Replays W T Δ (.eval CEnv.empty d va) ∧
    Replays W T Δ (.eval CEnv.empty pt vb) ∧ ConvReplays W T Δ va vb

/-- A constructor field's domain `d` is a type whose sort lies below the block's level `ul`, or the
block is a proposition. -/
def FieldCert (W : World) (T : LocalTable) (Δ : Ctx) (d : U32) (ul : Lvl) : Prop :=
  ∃ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    (ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ)

theorem subst_many_nil {t t' : term.Terms} {e r : U32} {values : Slice U32} (hvs : values.val = [])
    (h : term.Terms.subst_many t e values = ok (r, t')) : t' = t := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    rw [hvs] at hlen
    cases hlen
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]; rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.many at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hs
    · cases Result.ok_injective hs
      rfl
    · rename_i hne
      simp [hvval, hvs] at hne

include hF in
/-- `Terms::subst_many` on the engine's terms as a checker step: with no values the store is unchanged,
so the checker needs locals only when there are values. -/
theorem subst_many_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e r : U32} {values : Slice U32}
    {t' : term.Terms} {te : RawTerm} {args : List RawTerm} (hinv : Inv (engineWorld en) G Δ en)
    (ho : OuterOK rows en) (hmeta : en.«meta».val = []) (hloc : values.val ≠ [] → en.locals.val ≠ [])
    (he : RawTermDenotes (arenaCell en.t.scope.nodes) e te)
    (hv : List.Forall₂ (RawTermDenotes (arenaCell en.t.scope.nodes)) values.val args)
    (h : term.Terms.subst_many en.t e values = ok (r, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substBlock args 0) := by
  obtain ⟨hso, hok', hx, hr⟩ := terms_subst_many_ok ho.store he hv h
  have hu : t'.u = en.t.u := by rw [hso]
  have hsc : ScopeOnly en.t t' := hso
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx
    (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => by
      by_cases hvs : values.val = []
      · rw [subst_many_nil hvs h]
        exact ho.pin hnil
      · exact absurd hnil (hloc hvs))
  exact ⟨⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩, hr⟩

include hF in
/-- `Checker::bind` as a checker step, while the checker has locals. -/
theorem checker_bind_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {vars : Slice U32} {body r : U32}
    {lambda : Bool} {xs : List (U32 × RawTerm)} {rb : RawTerm}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hloc : ck.en.locals.val ≠ [])
    (hfor : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) vars.val xs) (hsmall : vars.val.length < 2 ^ 32)
    (hrb : RawTermDenotes (arenaCell ck.en.t.scope.nodes) body rb)
    (h : check.Checker.bind ck vars body lambda = ok (r, ck')) :
    QuotePost rows G Δ ck.en ck'.en G ∧ ck'.en.«meta».val = [] ∧
      RawTermDenotes (arenaCell ck'.en.t.scope.nodes) r (bindRaw lambda xs rb) := by
  obtain ⟨tb, hck, hsc⟩ := checker_bind_scope h
  obtain ⟨t', rfl, hok', hx, hu, hr⟩ := checker_bind_ok ho.store hfor hsmall hrb h
  have htb : tb = t' := (congrArg (fun c : check.Checker => c.en.t) hck).symm
  subst htb
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := ck.en.locals) (lb := ck.en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx
    (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => absurd hnil hloc)
  exact ⟨⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩, hmeta, hr⟩

/-- The binder list of a recursive field (`inductive.rs:1347-1349`): the opened handles, then the
handles the field's positivity walk peeled. -/
theorem ctor_binders_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (binders out : alloc.vec.Vec U32),
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut_loop iter binders = ok out → out.val = binders.val ++ sliceRest iter := by
  partial_induct inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut_loop
  intro loop ih iter binders out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hr : sliceRest iter with
    | nil => simp
    | cons _ _ => rw [hr] at ho; simp at ho
  | some y =>
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, Layered.Nbe.vec_push hb1, hrest]
    cases hr : sliceRest iter with
    | nil => rw [hr] at ho; simp at ho
    | cons z zs => rw [hr] at ho; simp at ho; subst ho; simp

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, hr⟩
    · exact ih hb

/-- The backward functions of `check_ctor`'s telescope step each replace one field of the closure
state. -/
def StepBacks (np : Usize) (ps : Slice U32) (ctor : inductive.Ctor) (opened : alloc.vec.Vec U32) (rl : U32)
    (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32) (rf : alloc.vec.Vec U32)
    (names : Slice U32) (refl : Bool) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
    (k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure) : Prop :=
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k0 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, a3, rl, f, inds, lvls, rf, names, refl, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k1 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, a8, names, refl, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k2 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, a10, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k3 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, a11))

macro "ctor_err " h:ident hro:ident : tactic => `(tactic| (
  have hbad := (Prod.mk.inj (Result.ok_injective $h:ident)).1
  cases hbad.trans $hro:ident))

include hF in
/-- `inductive::check_ctor`'s telescope step (`inductive.rs:1309-1357`) on a safe constructor: at a
parameter position it binds the block's parameter, whose type converts with the domain; at a field
position it checks that the domain is a type whose sort lies below the block's level (or the block is a
proposition), walks a `Positive` field positively, opens a fresh local for the field and, for a
recursive field, records its shape. -/
theorem ctor_step_ok (hEH : ExposeHeadPreservesHpin)
    {np : Usize} {ps : Slice U32} {ctor : inductive.Ctor} {opened : alloc.vec.Vec U32} {rl : U32}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {rf : alloc.vec.Vec U32}
    {names : Slice U32} {refl : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)} {c' : inductive.check_ctor.closure}
    {k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    (h : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) (ck, count, a, binder) =
      ok (r, ck', c', k0, k1, k2, k3))
    {o : Option U32} (hro : r = .Ok o) (hsafe : ctor.d.unsafe_ = false)
    {G : Ghost} {Δ : Ctx} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hmeta : ck.en.«meta».val = []) {ra : RawTerm} (ha : RawTermDenotes (arenaCell ck.en.t.scope.nodes) a ra)
    {ul : Lvl} (hrl : LvlEval (arenaCell ck.en.t.u.levels) rl ul) {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope.nodes ck.en.locals opened.val qs)
    (hpar : count.val < np.val → ∀ p, ps.val[count.val]? = some p →
      ∃ q, VarOK ck.en.t.scope.nodes ck.en.locals p q ∧ ∀ t ∈ qs, t.1.val < q.1.val) :
    ∃ x G' q, o = some x ∧ QuotePost rows G Δ ck.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
      OpenedRun ck'.en.t.scope.nodes ck'.en.locals (opened.val ++ [x]) (qs ++ [q]) ∧
      ∃ opened' rf' refl' shapes', c' = (np, ps, ctor, opened', rl, f, inds, lvls, rf', names, refl', shapes') ∧
        opened'.val = opened.val ++ [x] ∧
        (count.val < np.val → ps.val[count.val]? = some x ∧ rf' = rf ∧ shapes' = shapes ∧
          ParamCert (engineWorld ck'.en) G'.locals Δ ck'.en a x) ∧
        (np.val ≤ count.val → FieldCert (engineWorld ck'.en) G'.locals Δ a ul ∧
          ck.en.locals.val.length ≤ q.1.val ∧ (∃ a1, ck'.en.locals.val[q.1.val]? = some (a1, none)) ∧
          (∃ un bin, Unannotates un bin ra q.2) ∧
          (f = .Restored → shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∧
          (f = .Positive → ∃ (cA cB : check.Checker) (nm : alloc.vec.Vec U32)
              (po : Option (U32 × alloc.vec.Vec U32)),
            nm.val = inds.val.map (·.d.name) ∧ PosState cA cB rows ∧
            RawTermDenotes (arenaCell cA.en.t.scope.nodes) a ra ∧
            (∃ added, cA.en.locals.val = ck.en.locals.val ++ added) ∧
            ArenaExtends cB.en.t.scope.nodes ck'.en.t.scope.nodes ∧
            ArenaExtends cB.en.t.u.levels ck'.en.t.u.levels ∧
            (∃ added, ck'.en.locals.val = cB.en.locals.val ++ added) ∧
            PosOutcome cA cB rows (PosAvoid cA.en.env cA.en.context nm)
              (PosIndep cA.en.t.scope.nodes (alloc.vec.Vec.deref rf)) inds ps lvls ra (alloc.vec.Vec.new U32) po ∧
            ((po = none ∧ shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∨
              ∃ fam xs i3 pps rfam, po = some (fam, xs) ∧
                shapes'.val = shapes.val ++ [some (i3, alloc.vec.Vec.len xs)] ∧ rf'.val = rf.val ++ [x] ∧
                List.Forall₂ (VarOK ck'.en.t.scope.nodes ck'.en.locals) xs.val pps ∧
                RawTermDenotes (arenaCell ck'.en.t.scope.nodes) fam rfam ∧
                RawTermDenotes (arenaCell ck'.en.t.scope.nodes) i3 (bindRaw false (qs ++ pps) rfam)))) ∧
        StepBacks np ps ctor opened rl f inds lvls rf names refl shapes k0 k1 k2 k3 := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h
  change (if count < np then _ else _) = _ at h
  split at h
  · -- a parameter
    rename_i hlt
    have hlt' : count.val < np.val := hlt
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨pt, hpt, h⟩ := bind_eq_ok h
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    cases s4 with
    | inr t =>
      split at hs4
      · obtain ⟨⟨r0, ck1⟩, hi, hs4⟩ := bind_eq_ok hs4
        cases r0 with
        | Ok _ => cases Result.ok_injective hs4
        | Err _ =>
          cases Result.ok_injective hs4
          ctor_err h hro
      · cases Result.ok_injective hs4
    | inl ckA =>
      have hA : ∃ GA, QuotePost rows G Δ ck.en ckA.en GA := by
        split at hs4
        · obtain ⟨⟨r0, ck1⟩, hi, hs4⟩ := bind_eq_ok hs4
          cases r0 with
          | Ok l =>
            cases Result.ok_injective hs4
            obtain ⟨G1, hq, -⟩ := infer_sort_post hF hinv ho hi
            exact ⟨G1, hq⟩
          | Err _ => cases Result.ok_injective hs4
        · cases Result.ok_injective hs4
          exact ⟨G, QuotePost.refl hinv ho⟩
      obtain ⟨GA, hqA⟩ := hA
      obtain ⟨⟨rd, ckB⟩, hd, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases rd with
      | Err _ => ctor_err h hro
      | Ok val =>
        cases val with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unwind h
          all_goals ctor_err h hro
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
          cases hro
          obtain ⟨G2, va, vb, hpB, -, hRa, hRb, hconv⟩ :=
            checker_defeq_true (engineWorld ckA.en) hqA.outer.pinD2 hqA.inv hd
          have hqAB := QuotePost.of_engine hqA.outer hpB
          have hqB := hqA.trans hqAB
          have hpv := slice_index_usize_eq hp
          obtain ⟨i, o', hcellp, hlocp⟩ := annotation_ok ho.store.terms.nodesWF hpt
          obtain ⟨q, hvq, hgt⟩ := hpar hlt' p hpv
          obtain ⟨added, hadd⟩ := hqB.locals
          refine ⟨p, G2, q, rfl, hqB, by rw [hqB.meta]; exact hmeta,
            (hopen.push hvq hgt).grow hqB.xN hqB.locals, _, rf, refl, shapes, rfl, Layered.Nbe.vec_push hv3,
            fun _ => ⟨hpv, rfl, rfl, i, pt, o', va, vb, hqB.xN _ _ hcellp, ?_,
              hRa.mono hqAB.wx (fun _ _ _ h => h), hRb.mono hqAB.wx (fun _ _ _ h => h),
              hconv.mono hqAB.wx (fun _ _ _ h => h)⟩,
            fun hge => absurd hge (Nat.not_le.mpr hlt'),
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
          rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocp).1]
          exact hlocp
  · -- a field
    rename_i hlt
    have hge : np.val ≤ count.val := Nat.le_of_not_lt hlt
    obtain ⟨⟨r0, ckA⟩, hi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r0 with
    | Err _ => ctor_err h hro
    | Ok val =>
      obtain ⟨GA, hqA, -, τ, u, hlu, hRinf, hRwh⟩ := infer_sort_post hF hinv ho hi
      have hmA : ckA.en.«meta».val = [] := by rw [hqA.meta]; exact hmeta
      have hulA := hqA.lvl hrl
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
      cases s4 with
      | inr t =>
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hs4
          cases Result.ok_injective hs4
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          obtain ⟨b2, hb2, hs4⟩ := bind_eq_ok hs4
          cases b2 with
          | true =>
            simp only [↓reduceIte] at hs4
            cases Result.ok_injective hs4
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs4
            unwind hs4
            all_goals
              cases Result.ok_injective hs4
              ctor_err h hro
      | inl _ =>
        have hL : ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ := by
          cases b1 with
          | true =>
            left
            unfold universe.Terms.level_eq term.Universes.level_eq at hb1
            exact verified_universe_equivalent_sound_lvlEval hqA.outer.levels.mem hulA
              (LvlEval.zero (l := 0#u32) (by simpa using hqA.outer.levels.zeroAt0)) hb1
          | false =>
            right
            simp only [Bool.false_eq_true, ↓reduceIte] at hs4
            obtain ⟨b2, hb2, hs4⟩ := bind_eq_ok hs4
            cases b2 with
            | true =>
              unfold universe.Terms.level_le term.Universes.level_le at hb2
              exact verified_universe_less_or_equal_sound_lvlEval hqA.outer.levels.mem hlu hulA hb2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs4
              unwind hs4
              all_goals cases Result.ok_injective hs4
        obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
        have hS5 : ∀ c3 f1 (ckB : check.Checker) shape, s5 = .inl (c3, f1, ckB, shape) → c3 = ctor ∧ f1 = f ∧
            ∃ GB, QuotePost rows GA Δ ckA.en ckB.en GB ∧ ckB.en.«meta».val = [] ∧ (f = .Restored → shape = none) ∧
            (f = .Positive → ∃ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) ∧
              PosOutcome ckA ckB rows (PosAvoid ckA.en.env ckA.en.context nm)
                (PosIndep ckA.en.t.scope.nodes (alloc.vec.Vec.deref rf)) inds ps lvls ra (alloc.vec.Vec.new U32)
                shape ∧
              PosState ckA ckB rows) := by
          intro c3 f1 ckB shape hs
          subst hs
          cases f with
          | Positive =>
            simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at hs5
            obtain ⟨⟨r1, ckB'⟩, hpos, hs5⟩ := bind_eq_ok hs5
            cases r1 with
            | Err _ => cases Result.ok_injective hs5
            | Ok po =>
              cases Result.ok_injective hs5
              obtain ⟨⟨GB, hqB, hmB⟩, hst, nm, hnm, hout⟩ := positive_ok hF hEH hpos rfl hqA.outer.store
                hqA.outer.levels hqA.outer.inst hqA.outer.env hqA.inv hqA.outer hmA (ha.mono hqA.xN)
              exact ⟨rfl, rfl, GB, hqB, hmB, fun hf => (by cases hf), fun _ => ⟨nm, hnm, hout, hst⟩⟩
          | Restored =>
            cases Result.ok_injective hs5
            exact ⟨rfl, rfl, GA, QuotePost.refl hqA.inv hqA.outer, hmA, fun _ => rfl, fun hf => by cases hf⟩
        have hS5e : ∀ t, s5 = .inr t → ∃ e, t.1 = .Err e := by
          intro t hs
          subst hs
          cases f with
          | Positive =>
            simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at hs5
            obtain ⟨⟨r1, ckB'⟩, hpos, hs5⟩ := bind_eq_ok hs5
            cases r1 with
            | Err e =>
              cases Result.ok_injective hs5
              exact ⟨e, rfl⟩
            | Ok _ => cases Result.ok_injective hs5
          | Restored => cases Result.ok_injective hs5
        cases s5 with
        | inr t =>
          obtain ⟨e, he⟩ := hS5e t rfl
          have ht := Result.ok_injective h
          subst ht
          rw [show r = .Err e from he] at hro
          cases hro
        | inl p5 =>
          obtain ⟨c3, f1, ckB, shape⟩ := p5
          obtain ⟨hc3, hf1, GB, hqAB, hmB, hRes, hPosC⟩ := hS5 c3 f1 ckB shape rfl
          subst c3 f1
          have hqB := hqA.trans hqAB
          obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          obtain ⟨n, hn, h⟩ := bind_eq_ok h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
          obtain ⟨⟨a1, ckC⟩, hun, h⟩ := bind_eq_ok h
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨g, rfl, hunr⟩ := unannotated_ok hqB.outer.store.terms.nodesWF hun
          obtain ⟨⟨x, ckD⟩, hloc, h⟩ := bind_eq_ok h
          try simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨ra1, hra1, hUn⟩ := hunr ra (ha.mono hqB.xN)
          obtain ⟨xi, hxi, hlocD, hcellx, -, hqD, hmD⟩ :=
            checker_local_post hF (ck := { ckB with gadgets := some g }) hqB.inv hqB.outer hmB hloc
          have hxi' : xi.val = ckB.en.locals.val.length := hxi
          have hlocD' : ckD.en.locals.val = ckB.en.locals.val ++ [(a1, none)] := hlocD
          have hqBD : QuotePost rows GB Δ ckB.en ckD.en GB := hqD
          have hqAD := hqAB.trans hqBD
          have hqCD := hqA.trans hqAD
          have hlA : ck.en.locals.val.length ≤ ckA.en.locals.val.length := by
            obtain ⟨ad, had⟩ := hqA.locals
            rw [had]; simp
          have hlB : ckA.en.locals.val.length ≤ ckB.en.locals.val.length := by
            obtain ⟨ad, had⟩ := hqAB.locals
            rw [had]; simp
          have hqs_lt : ∀ p ∈ qs, p.1.val < ck.en.locals.val.length := fun p hp => by
            obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
            exact hv.lt_len
          have hlocx : ckD.en.locals.val[xi.val]? = some (a1, none) := by rw [hlocD', hxi']; simp
          have hvx : VarOK ckD.en.t.scope.nodes ckD.en.locals x (xi, ra1) :=
            ⟨a1, none, hcellx, hlocx, hra1.mono hqBD.xN⟩
          have hrunD : OpenedRun ckD.en.t.scope.nodes ckD.en.locals (opened.val ++ [x]) (qs ++ [(xi, ra1)]) :=
            (hopen.grow hqCD.xN hqCD.locals).push hvx (fun p hp => by have := hqs_lt p hp; simp only; omega)
          have hlenx : ck.en.locals.val.length ≤ xi.val := by omega
          have hFC : ∀ {en' : nbe.Engine} {G' : Ghost}, QuotePost rows GB Δ ckD.en en' G' →
              FieldCert (engineWorld en') G'.locals Δ a ul := fun hq =>
            ⟨τ, u, hRinf.mono (hqAD.trans hq).wx (hqAD.trans hq).ghost.locals,
              hRwh.mono (hqAD.trans hq).wx (hqAD.trans hq).ghost.locals, hL⟩
          have hT := h
          clear h
          cases shape with
          | none =>
            obtain ⟨v3, hv3, hT⟩ := bind_eq_ok hT
            obtain ⟨v4, hv4, hT⟩ := bind_eq_ok hT
            have h' := Result.ok_injective hT
            simp only [Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
            cases hro
            refine ⟨x, GB, (xi, ra1), rfl, hqCD, hmD, hrunD, v4, rf, b3, v3, rfl, Layered.Nbe.vec_push hv4,
              fun hlt' => absurd hge (Nat.not_le.mpr hlt'),
              fun _ => ⟨hFC (QuotePost.refl hqD.inv hqD.outer), hlenx, ⟨a1, hlocx⟩, ⟨_, _, hUn⟩,
                fun _ => ⟨Layered.Nbe.vec_push hv3, rfl⟩, fun hP => ?_⟩,
              fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
              fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
            obtain ⟨nm, hnm, hout, hst⟩ := hPosC hP
            exact ⟨ckA, ckB, nm, none, hnm, hst, ha.mono hqA.xN, hqA.locals, hqBD.xN, hqBD.xL, hqBD.locals, hout,
              .inl ⟨rfl, Layered.Nbe.vec_push hv3, rfl⟩⟩
          | some pr =>
            obtain ⟨fam, xs⟩ := pr
            cases f with
            | Restored => cases hRes rfl
            | Positive =>
            obtain ⟨nm, hnm, hout, hst⟩ := hPosC rfl
            obtain ⟨rfam, pps, -, hfresh, -, hsome⟩ := id hout
            obtain ⟨hfam, -, -, hfor, -⟩ := hsome fam xs rfl
            have hfor' : List.Forall₂ (VarOK ckB.en.t.scope.nodes ckB.en.locals) xs.val pps := by
              simpa using hfor
            obtain ⟨binders, hbin, hT⟩ := bind_eq_ok hT
            rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hbin
            cases Result.ok_injective hbin
            obtain ⟨iter, hiter, hT⟩ := bind_eq_ok hT
            unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
              core.slice.Slice.iter at hiter
            cases Result.ok_injective hiter
            obtain ⟨binders1, hb1, hT⟩ := bind_eq_ok hT
            have hb1v : (alloc.vec.Vec.deref binders1).val = opened.val ++ xs.val := by
              have := ctor_binders_loop_ok _ _ _ hb1
              simp only [sliceRest, List.drop_zero] at this
              have hsl : xs.slice.val = xs.val := rfl
              rw [← hsl, ← this]
              simp [alloc.vec.Vec.deref]
            obtain ⟨⟨i3, ckE⟩, hbind, hT⟩ := bind_eq_ok hT
            try simp only [Aeneas.Std.uncurry_apply_pair] at hT
            obtain ⟨v3, hv3, hT⟩ := bind_eq_ok hT
            obtain ⟨v4, hv4, hT⟩ := bind_eq_ok hT
            obtain ⟨v5, hv5, hT⟩ := bind_eq_ok hT
            have hvars : List.Forall₂ (VarOK ckD.en.t.scope.nodes ckD.en.locals)
                (alloc.vec.Vec.deref binders1).val (qs ++ pps) := by
              rw [hb1v]
              exact forall₂_append' (hopen.1.imp (fun _ _ hv => hv.grow hqCD.xN hqCD.locals))
                (hfor'.imp (fun _ _ hv => hv.grow hqBD.xN hqBD.locals))
            have hpw : ((qs ++ pps).map (fun p : U32 × RawTerm => p.1.val)).Pairwise (· < ·) := by
              rw [List.pairwise_map, List.pairwise_append]
              refine ⟨hopen.2, ?_, fun p hp p' hp' => ?_⟩
              · rw [List.pairwise_iff_getElem]
                intro i j hi hj hij
                rw [hfresh i hi, hfresh j hj]
                omega
              · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp'
                rw [hfresh k hk]
                have := hqs_lt p hp
                omega
            have hbd : ∀ n ∈ (qs ++ pps).map (fun p : U32 × RawTerm => p.1.val), n < ckB.en.locals.val.length := by
              intro n hn
              simp only [List.map_append, List.mem_append, List.mem_map] at hn
              rcases hn with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
              · have := hqs_lt p hp
                omega
              · obtain ⟨v, hv⟩ := forall₂_mem_right hfor' hp
                exact hv.lt_len
            have hlen := pairwise_lt_length_le hpw hbd
            simp only [List.length_map] at hlen
            have hxb : xi.val < 2 ^ 32 := by scalar_tac
            have hsmall : (alloc.vec.Vec.deref binders1).val.length < 2 ^ 32 := by
              rw [hvars.length_eq]
              omega
            obtain ⟨hqE, hmE, hri3⟩ := checker_bind_post hF hqD.inv hqD.outer hmD (by rw [hlocD']; simp)
              hvars hsmall (hfam.mono hqBD.xN) hbind
            have hqDE := hqCD.trans hqE
            obtain ⟨adE, hadE⟩ := hqE.locals
            have h' := Result.ok_injective hT
            simp only [Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
            cases hro
            refine ⟨x, GB, (xi, ra1), rfl, hqDE, hmE, hrunD.grow hqE.xN hqE.locals, v5, v4, b3, v3, rfl,
              Layered.Nbe.vec_push hv5, fun hlt' => absurd hge (Nat.not_le.mpr hlt'),
              fun _ => ⟨hFC hqE, hlenx, ⟨a1, by rw [hadE, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocx).1]; exact hlocx⟩,
                ⟨_, _, hUn⟩, fun hf => (by cases hf), fun _ => ⟨ckA, ckB, nm, some (fam, xs), hnm, hst,
                  ha.mono hqA.xN, hqA.locals, hqBD.xN.trans hqE.xN, hqBD.xL.trans hqE.xL,
                  (hqBD.trans hqE).locals, hout, .inr ⟨fam, xs, i3, pps, rfam, rfl, Layered.Nbe.vec_push hv3,
                    Layered.Nbe.vec_push hv4, hfor'.imp (fun _ _ hv => hv.grow (hqBD.xN.trans hqE.xN)
                      (hqBD.trans hqE).locals), hfam.mono (hqBD.xN.trans hqE.xN), hri3⟩⟩⟩,
              fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
              fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end Layered.Check
