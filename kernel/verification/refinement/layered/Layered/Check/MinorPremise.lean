import Layered.Check.Recursors
import Layered.Check.IndApp

/-!
# Minor Premises (`inductive.rs`: `minor_premise`)

A constructor's minor premise opens its fields, and for each recursive field reopens the field's
reduced type at the parameters and earlier fields with fresh locals for the field's arguments, giving
an induction hypothesis local. The minor premise binds the hypotheses and then the fields over the
motive applied to the constructor application. The raw shapes are recorded by `MinorWalk`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-- The raw data of a recursive field: the field local, the family index, the index arguments of
its family, and its argument locals. -/
abbrev RecRaw := (U32 × RawTerm) × Nat × List RawTerm × List (U32 × RawTerm)

/-- A recursive field's shape `rsh` with `nargs` arguments, reopened after the opened handles
`oqs`: its telescope peels a binder per opened handle and opens the argument locals, it ends in the
block type `inds[idx]` at the levels, and the induction hypothesis type binds the arguments over the
motive at the indices applied to the field at the arguments. -/
def RecIH (gs : Option inductive.Gadgets) (np : Nat) (inds : List inductive.Ind) (levels : List U32) (pqs mqs oqs : List (U32 × RawTerm))
    (fq : U32 × RawTerm) (rsh : RawTerm) (nargs : Nat) (r : RecRaw) (ihq : U32 × RawTerm) : Prop :=
  r.1 = fq ∧ ∃ rbM rbF ind mq, PeelRaw rsh oqs.length rbM ∧ FieldPeel gs rbM oqs r.2.2.2 rbF ∧
    r.2.2.2.length = nargs ∧ inds[r.2.1]? = some ind ∧ mqs[r.2.1]? = some mq ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).1 =
      .const ind.d.name levels ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.length =
      np + ind.indices.val ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.take np =
      pqs.map (fun q => RawTerm.free q.1) ∧
    (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2.drop np = r.2.2.1 ∧
    ihq.2 = bindRaw false r.2.2.2 (.app (r.2.2.1.foldl .app (.free mq.1))
      ((r.2.2.2.map fun q => RawTerm.free q.1).foldl .app (.free fq.1)))

/-- `minor_premise`'s walk over the fields `fqs` and their shapes after the opened handles `oqs`:
each recursive field contributes its raw data and its induction hypothesis local. -/
inductive MinorWalk (gs : Option inductive.Gadgets) (np : Nat) (inds : List inductive.Ind) (levels : List U32) (pqs mqs : List (U32 × RawTerm)) :
    List (U32 × RawTerm) → List (U32 × RawTerm) → List (Option (RawTerm × Nat)) →
    List (RecRaw × (U32 × RawTerm)) → Prop
  | nil {oqs : List (U32 × RawTerm)} : MinorWalk gs np inds levels pqs mqs oqs ([] : List _) ([] : List _) ([] : List _)
  | skip {oqs fqs : List (U32 × RawTerm)} {fq : U32 × RawTerm} {shs : List (Option (RawTerm × Nat))}
      {w : List (RecRaw × (U32 × RawTerm))} :
      MinorWalk gs np inds levels pqs mqs (oqs ++ [fq]) fqs shs w → MinorWalk gs np inds levels pqs mqs oqs (fq :: fqs) (none :: shs) w
  | recur {oqs fqs : List (U32 × RawTerm)} {fq : U32 × RawTerm} {rsh : RawTerm} {n : Nat}
      {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))} {r : RecRaw}
      {ihq : U32 × RawTerm} :
      RecIH gs np inds levels pqs mqs oqs fq rsh n r ihq → MinorWalk gs np inds levels pqs mqs (oqs ++ [fq]) fqs shs w →
      MinorWalk gs np inds levels pqs mqs oqs (fq :: fqs) (some (rsh, n) :: shs) ((r, ihq) :: w)

theorem MinorWalk.gadgets_mono {gs gs' : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind}
    {levels : List U32} {pqs mqs : List (U32 × RawTerm)} (hgs : ∀ g, gs = some g → gs' = some g) :
    ∀ {oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))},
      MinorWalk gs np inds levels pqs mqs oqs fqs shs w → MinorWalk gs' np inds levels pqs mqs oqs fqs shs w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hw => .skip (MinorWalk.gadgets_mono hgs hw)
  | _, _, _, _, .recur hr hw => by
    obtain ⟨h1, rbM, rbF, ind, mq, h2, h3, h4⟩ := hr
    exact .recur ⟨h1, rbM, rbF, ind, mq, h2, h3.gadgets_mono hgs, h4⟩ (MinorWalk.gadgets_mono hgs hw)

/-- A shape handle of `check_ctor` and its raw reading. -/
def ShapeDen (nodes : scope_backend.Storage) : Option (U32 × Usize) → Option (RawTerm × Nat) → Prop
  | none, none => True
  | some (h, n), some (r, m) => RawTermDenotes (termCell nodes) h r ∧ n.val = m
  | _, _ => False

theorem ShapeDen.mono {a b : scope_backend.Storage} (hx : TermArenasExtend a b) :
    ∀ {s : Option (U32 × Usize)} {r : Option (RawTerm × Nat)}, ShapeDen a s r → ShapeDen b s r
  | none, none, _ => trivial
  | some (_, _), some (_, _), h => ⟨h.1.mono hx.cells, h.2⟩
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem forall₂_rtd_functional {N : Nat → Option expr_ast.Node} :
    ∀ {l : List U32} {r1 r2 : List RawTerm}, List.Forall₂ (RawTermDenotes N) l r1 →
      List.Forall₂ (RawTermDenotes N) l r2 → r1 = r2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [RawTermDenotes.functional h1 h2, forall₂_rtd_functional t1 t2]

/-- A `recursive` entry of `minor_premise` and its raw data. -/
def RecEntry (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (e : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32) (r : RecRaw) : Prop :=
  VarOK nodes locals e.1 r.1 ∧ e.2.1.val = r.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell nodes)) e.2.2.1.val r.2.2.1 ∧ OpenedRun nodes locals e.2.2.2.val r.2.2.2

theorem RecEntry.grow {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {e : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32} {r : RecRaw} (h : RecEntry a locals e r)
    (hx : TermArenasExtend a b) (hl : ∃ added, locals'.val = locals.val ++ added) : RecEntry b locals' e r := by
  exact ⟨h.1.grow hx hl, h.2.1, h.2.2.1.imp (fun _ _ hr => hr.mono hx.cells), h.2.2.2.grow hx hl⟩

/-- The locals a walk over recursive fields opens, in order: each recursive field's argument locals,
then its induction hypothesis. -/
def recOpened (w : List (RecRaw × (U32 × RawTerm))) : List (U32 × RawTerm) :=
  w.flatMap fun p => p.1.2.2.2 ++ [p.2]

/-- The locals `minor_premise` opens, in order: the fields, the recursive fields' argument locals and
induction hypotheses, and the minor premise. -/
def minorOpened (fqs : List (U32 × RawTerm)) (w : List (RecRaw × (U32 × RawTerm))) (zq : U32 × RawTerm) :
    List (U32 × RawTerm) :=
  fqs ++ recOpened w ++ [zq]

theorem recOpened_cons (p : RecRaw × (U32 × RawTerm)) (w : List (RecRaw × (U32 × RawTerm))) (zq : U32 × RawTerm) :
    recOpened (p :: w) ++ [zq] = p.1.2.2.2 ++ p.2 :: (recOpened w ++ [zq]) := by
  simp [recOpened]

theorem zip_slice_next {α β : Type} {z z' : core.iter.adapters.zip.Zip (core.slice.iter.Iter α) (core.slice.iter.Iter β)}
    {o : Option (α × β)}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter α) (core.iter.traits.iterator.IteratorSliceIter β) z = Result.ok (o, z')) :
    (o = none ∧ (sliceRest z.fst = [] ∨ sliceRest z.snd = [])) ∨
      ∃ a b, o = some (a, b) ∧ sliceRest z.fst = a :: sliceRest z'.fst ∧ sliceRest z.snd = b :: sliceRest z'.snd := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
  dsimp only [core.iter.traits.iterator.IteratorSliceIter] at h
  obtain ⟨⟨oa, a'⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨hoa, hra⟩ := slice_next_rest ha
  cases oa with
  | none =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, .inl (List.head?_eq_none_iff.mp hoa.symm)⟩
  | some a =>
    obtain ⟨⟨ob, b'⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨hob, hrb⟩ := slice_next_rest hb
    cases ob with
    | none =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl ⟨rfl, .inr (List.head?_eq_none_iff.mp hob.symm)⟩
    | some b =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine .inr ⟨a, b, rfl, ?_, ?_⟩
      · rw [hra]; exact (List.cons_head?_tail hoa.symm).symm
      · rw [hrb]; exact (List.cons_head?_tail hob.symm).symm

theorem vec_index_from {v : alloc.vec.Vec U32} {a : Usize} {sl : Slice U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := a } = Result.ok sl) :
    sl.val = v.val.drop a.val ∧ a.val ≤ v.val.length :=
  Layered.Nbe.Physical.slice_range_from_val (s := v.slice) h

theorem length_lt_of_pairwise_pos {qs : List (U32 × RawTerm)} (hp : qs.Pairwise (fun a b => a.1.val < b.1.val))
    (hpos : ∀ q ∈ qs, 0 < q.1.val) : qs.length < 2 ^ 32 := by
  have hl := pairwise_lt_length_le (l := qs.map fun q => q.1.val - 1) (N := 2 ^ 32 - 1)
    (by
      rw [List.pairwise_map]
      exact hp.imp_of_mem fun ha hb hab => by have := hpos _ ha; have := hpos _ hb; omega)
    (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      have := hpos q hq
      have : q.1.val < 2 ^ 32 := by scalar_tac
      omega)
  simp only [List.length_map] at hl
  omega

theorem forall₂_getElem?_some {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {i : Nat} {x : α}, l1[i]? = some x →
      ∃ y, l2[i]? = some y ∧ R x y
  | _, _, .nil, _, _, hx => by simp at hx
  | _, _, .cons hr _, 0, _, hx => by simp at hx; subst hx; exact ⟨_, rfl, hr⟩
  | _, _, .cons _ hrest, _ + 1, _, hx => by simpa using forall₂_getElem?_some hrest (by simpa using hx)

include hF in
/-- `Terms::app` on the engine's terms as a checker step. -/
theorem app_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f a i : U32} {t' : term.Terms} {rf ra : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hf : RawTermDenotes (termCell en.t.scope) f rf) (ha : RawTermDenotes (termCell en.t.scope) a ra)
    (h : term.Terms.app en.t f a = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧ RawTermDenotes (termCell t'.scope) i (.app rf ra) := by
  unfold term.Terms.app at h
  obtain ⟨hinv', ho', hX, hxN, hxL, hr⟩ :=
    hinv.node_step hF ho (n := .App f a) (r := .app rf ra) ⟨rf, ra, rfl, hf, ha⟩ h
  exact ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, hr⟩

/-- `inductive.rs:minor_premise`'s loop over the fields and their shapes: each recursive field
reopens its shape after the opened handles, reads its family as the block type `inds[idx]`, and
opens an induction hypothesis local at the motive applied to the field; at the end, the hypotheses
and then the fields are bound over `mt1`, and the result is a fresh checked local. -/
theorem minor_premise_loop_ok (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 out,
      inductive.minor_premise_loop inds params levels motives c c1 fields ret idx is cf cv cv1 mt mt1 ihs
        recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 = Result.ok out →
      ∀ z recs ck', out = .inr (z, recs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.locals.val ≠ [] → GadgetsInv c.en.t rows c.gadgets →
      ∀ mqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) motives.val mqs →
      ∀ pqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) params.val pqs →
      ∀ fqs, OpenedRun c.en.t.scope c.en.locals fields.val fqs → (∀ q ∈ fqs, 0 < q.1.val) →
      ∀ oqs, List.Forall₂ (VarOK c.en.t.scope c.en.locals) opened.val oqs →
      ∀ fqR, List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter.fst) fqR →
      ∀ shR, List.Forall₂ (ShapeDen c.en.t.scope) (sliceRest iter.snd) shR → fqR.length = shR.length →
      ∀ ihqs, OpenedRun c.en.t.scope c.en.locals ihs.val ihqs → (∀ q ∈ ihqs, 0 < q.1.val) →
      ∀ rmt, RawTermDenotes (termCell c.en.t.scope) mt1 rmt →
      ∃ G' w zq new, QuotePost rows G Δ c.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, c.gadgets = some g → ck'.gadgets = some g) ∧
        MinorWalk ck'.gadgets params.val.length inds.val levels.val pqs mqs oqs fqR shR w ∧
        recs.val = recursive.val ++ new ∧ List.Forall₂ (RecEntry ck'.en.t.scope ck'.en.locals) new (w.map Prod.fst) ∧
        VarOK ck'.en.t.scope ck'.en.locals z zq ∧
        zq.2 = bindRaw false fqs (bindRaw false (ihqs ++ w.map Prod.snd) rmt) ∧
        (∃ hs, OpenedRun ck'.en.t.scope ck'.en.locals hs (ihqs ++ w.map Prod.snd)) ∧
        (recOpened w ++ [zq]).Pairwise (fun a b => a.1.val < b.1.val) ∧
        ∀ q ∈ recOpened w ++ [zq], c.en.locals.val.length ≤ q.1.val := by
  sorry

/-- `minor_premise`'s loop stops early only with an error. -/
theorem minor_premise_loop_err (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 out,
      inductive.minor_premise_loop inds params levels motives c c1 fields ret idx is cf cv cv1 mt mt1 ihs
        recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 = Result.ok out →
      ∀ r ck', out = .inl (r, ck') → ∃ err, r = .Err err := by
  partial_induct inductive.minor_premise_loop
  intro loop ih c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 sq6 sq7 e1 c3
    out h0 r ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  try simp only [Aeneas.Std.uncurry_apply_pair] at hA
  obtain ⟨s6, hs6, hB⟩ := bind_eq_ok hA
  cases s6 with
  | inl r0 =>
    cases Result.ok_injective hB
    cases hout
    unwind hs6
    all_goals
      cases Result.ok_injective hs6
      try exact ⟨_, rfl⟩
  | inr s7 =>
    cases s7 with
    | inl t => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB r ck' hout
    | inr p =>
      cases Result.ok_injective hB
      cases hout

include hF in
/-- `inductive.rs:minor_premise`: the constructor's fields are opened after its parameters, its return
type is the block type `inds[idx]` at the levels, and the minor premise is a fresh checked local whose
type binds the fields, then the induction hypotheses of `MinorWalk`, over the motive `motives[idx]` at
the return indices applied to the constructor at the parameters and fields. -/
theorem minor_premise_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {c : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {z : U32} {fields : alloc.vec.Vec U32} {recs : alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    (h : inductive.minor_premise ck c shapes inds params levels motives = Result.ok (.Ok (z, fields, recs), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hne : ck.en.locals.val ≠ [])
    {rc : RawTerm} (hrc : RawTermDenotes (termCell ck.en.t.scope) c.d.ty rc)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    {mqs : List (U32 × RawTerm)} (hmq : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs)
    {shR : List (Option (RawTerm × Nat))} (hsh : List.Forall₂ (ShapeDen ck.en.t.scope) shapes.val shR)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G' rbP fqs rbF w zq, ∃ (idx : Nat) (ind : inductive.Ind) (mq : U32 × RawTerm), QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      PeelRaw rc params.val.length rbP ∧
      (∃ h, RawTermDenotes (termCell ck'.en.t.scope) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
      OpenedRun ck'.en.t.scope ck'.en.locals fields.val fqs ∧
      (∀ q ∈ fqs, ck.en.locals.val.length ≤ q.1.val) ∧
      FieldPeel ck'.gadgets (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) ([] : List _) fqs rbF ∧
      inds.val[idx]? = some ind ∧ mqs[idx]? = some mq ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).1 = .const ind.d.name levels.val ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.length =
        params.val.length + ind.indices.val ∧
      (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.take params.val.length =
        pqs.map (fun q => RawTerm.free q.1) ∧
      MinorWalk ck'.gadgets params.val.length inds.val levels.val pqs mqs pqs fqs shR w ∧
      List.Forall₂ (RecEntry ck'.en.t.scope ck'.en.locals) recs.val (w.map Prod.fst) ∧
      VarOK ck'.en.t.scope ck'.en.locals z zq ∧
      zq.2 = bindRaw false fqs (bindRaw false (w.map Prod.snd)
        (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop
            params.val.length).foldl .app (.free mq.1))
          ((fqs.map fun q => RawTerm.free q.1).foldl .app
            ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const c.d.name levels.val))))) ∧
      (∃ hs, OpenedRun ck'.en.t.scope ck'.en.locals hs (w.map Prod.snd)) ∧
      (∃ hr, RawTermDenotes (termCell ck'.en.t.scope) hr (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)) ∧
      (∃ hb, RawTermDenotes (termCell ck'.en.t.scope) hb
        (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop
            params.val.length).foldl .app (.free mq.1))
          ((fqs.map fun q => RawTerm.free q.1).foldl .app
            ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const c.d.name levels.val))))) ∧
      (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val) ∧
      ∀ q ∈ minorOpened fqs w zq, ck.en.locals.val.length ≤ q.1.val := by
  sorry

/-- What `minor_premise_ok` certifies about a constructor `cr.1` with type reading `cr.2.1` and shape
readings `cr.2.2`, its minor premise `minor` and its arguments `args`, read in the arena `nodes` and the
locals `locals`; its fields are locals at or after `n0`. -/
def MinorCert (nodes : scope_backend.Storage) (locals : alloc.vec.Vec (U32 × Option U32))
    (gs : Option inductive.Gadgets) (n0 np : Nat)
    (inds : List inductive.Ind) (levels : List U32) (pqs mqs : List (U32 × RawTerm))
    (cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))) (minor : U32)
    (args : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
    (op : List (U32 × RawTerm)) : Prop :=
  ∃ rbP fqs rbF w zq, ∃ (idx : Nat) (ind : inductive.Ind) (mq : U32 × RawTerm),
    PeelRaw cr.2.1 np rbP ∧ (∃ h, RawTermDenotes (termCell nodes) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
    OpenedRun nodes locals args.1.val fqs ∧ (∀ q ∈ fqs, n0 ≤ q.1.val) ∧
    FieldPeel gs (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) ([] : List _) fqs rbF ∧
    inds[idx]? = some ind ∧ mqs[idx]? = some mq ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).1 = .const ind.d.name levels ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.length = np + ind.indices.val ∧
    (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.take np =
      pqs.map (fun q => RawTerm.free q.1) ∧
    MinorWalk gs np inds levels pqs mqs pqs fqs cr.2.2 w ∧
    List.Forall₂ (RecEntry nodes locals) args.2.val (w.map Prod.fst) ∧
    VarOK nodes locals minor zq ∧
    zq.2 = bindRaw false fqs (bindRaw false (w.map Prod.snd)
      (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np).foldl .app
          (.free mq.1))
        ((fqs.map fun q => RawTerm.free q.1).foldl .app
          ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const cr.1.d.name levels))))) ∧
    (∃ hs, OpenedRun nodes locals hs (w.map Prod.snd)) ∧
    (∃ hr, RawTermDenotes (termCell nodes) hr (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)) ∧
    (∃ hb, RawTermDenotes (termCell nodes) hb
      (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np).foldl .app
          (.free mq.1))
        ((fqs.map fun q => RawTerm.free q.1).foldl .app
          ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const cr.1.d.name levels))))) ∧
    (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ minorOpened fqs w zq, n0 ≤ q.1.val) ∧
    op = minorOpened fqs w zq

theorem MinorCert.mono {a b : scope_backend.Storage} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {gs gs' : Option inductive.Gadgets} {n0 n0' np : Nat} {inds : List inductive.Ind} {levels : List U32} {pqs mqs : List (U32 × RawTerm)}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} {minor : U32}
    {args : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {op : List (U32 × RawTerm)}
    (h : MinorCert a locals gs n0 np inds levels pqs mqs cr minor args op) (hx : TermArenasExtend a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) (hn : n0' ≤ n0) (hgs : ∀ g, gs = some g → gs' = some g) :
    MinorCert b locals' gs' n0' np inds levels pqs mqs cr minor args op := by
  obtain ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, h1, ⟨hP, hhP⟩, h2, h3, h4, h5, h6, h7, h8, h8', h9, h10, h11, h12, ⟨hs, hhs⟩, ⟨hr, hhr⟩, ⟨hb, hhb⟩, h13, h14, h15⟩ := h
  exact ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, h1, ⟨hP, hhP.mono hx.cells⟩, h2.grow hx hl, fun q hq => le_trans hn (h3 q hq), h4.gadgets_mono hgs,
    h5, h6, h7, h8, h8', MinorWalk.gadgets_mono hgs h9, h10.imp fun _ _ he => he.grow hx hl, h11.grow hx hl, h12, ⟨hs, hhs.grow hx hl⟩, ⟨hr, hhr.mono hx.cells⟩, ⟨hb, hhb.mono hx.cells⟩, h13, fun q hq => le_trans hn (h14 q hq), h15⟩

theorem minorOpened_le_last {fqs : List (U32 × RawTerm)} {w : List (RecRaw × (U32 × RawTerm))} {zq : U32 × RawTerm}
    (h : (minorOpened fqs w zq).Pairwise (fun a b => a.1.val < b.1.val)) :
    ∀ q ∈ minorOpened fqs w zq, q.1.val ≤ zq.1.val := by
  intro q hq
  unfold minorOpened at h hq
  rw [List.pairwise_append] at h
  rcases List.mem_append.mp hq with hq | hq
  · exact le_of_lt (h.2.2 q hq zq (by simp))
  · simp at hq; rw [hq]

/-- A constructor with its shapes, and its type and shape readings. -/
def CtorRaw (nodes : scope_backend.Storage) (x : inductive.Ctor × alloc.vec.Vec (Option (U32 × Usize)))
    (cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))) : Prop :=
  cr.1 = x.1 ∧ RawTermDenotes (termCell nodes) x.1.d.ty cr.2.1 ∧ List.Forall₂ (ShapeDen nodes) x.2.val cr.2.2

theorem CtorRaw.mono {a b : scope_backend.Storage} {x : inductive.Ctor × alloc.vec.Vec (Option (U32 × Usize))}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} (h : CtorRaw a x cr) (hx : TermArenasExtend a b) :
    CtorRaw b x cr := by
  exact ⟨h.1, h.2.1.mono hx.cells, h.2.2.imp (fun _ _ hs => hs.mono hx)⟩

/-- `inductive.rs:minor_premises`' loop over the constructors and their shapes: each constructor's
minor premise and arguments satisfy `MinorCert`. -/
theorem minor_premises_loop_ok (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ iter ck minors ctor_args out,
      inductive.minor_premises_loop inds params levels motives iter ck minors ctor_args = Result.ok out →
      ∀ ms cas ck', out = (.Ok (ms, cas), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → ck.en.locals.val ≠ [] → GadgetsInv ck.en.t rows ck.gadgets →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      ∀ mqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs →
      ∀ crs, List.Forall₂ (CtorRaw ck.en.t.scope) ((sliceRest iter.fst).zip (sliceRest iter.snd)) crs →
        (sliceRest iter.fst).length = (sliceRest iter.snd).length →
      ∃ G' newM newA, QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
        ms.val = minors.val ++ newM ∧ cas.val = ctor_args.val ++ newA ∧ newM.length = newA.length ∧
        ∃ opens : List (List (U32 × RawTerm)), opens.length = newM.length ∧
        List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets ck.en.locals.val.length
          params.val.length inds.val levels.val pqs mqs cr x.1 x.2.1 x.2.2) crs (newM.zip (newA.zip opens)) ∧
        opens.flatten.Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ opens.flatten, ck.en.locals.val.length ≤ q.1.val) ∧
        ∃ Mq, List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) newM Mq ∧
          Mq.Pairwise (fun a b => a.1.val < b.1.val) ∧ ∀ q ∈ Mq, ck.en.locals.val.length ≤ q.1.val := by
  partial_induct inductive.minor_premises_loop
  intro loop ih iter ck minors ctor_args out h ms cas ck' hout G Δ hinv ho hne hgI pqs hps mqs hmq crs hcr hlen
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨c, sv, rfl, hfst, hsnd⟩
  · simp only at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz] at hcr
    cases hcr
    exact ⟨G, [], [], QuotePost.refl hinv ho, hgI, fun _ h => h, by simp, by simp, rfl, [], rfl, .nil, .nil, (fun _ hq => by cases hq),
      [], .nil, .nil, fun _ hq => by cases hq⟩
  · rw [hfst, hsnd, List.zip_cons_cons] at hcr
    obtain ⟨cr, crs', rfl, hc, hcr'⟩ : ∃ cr crs', crs = cr :: crs' ∧ CtorRaw ck.en.t.scope (c, sv) cr ∧
        List.Forall₂ (CtorRaw ck.en.t.scope) ((sliceRest iter1.fst).zip (sliceRest iter1.snd)) crs' := by
      cases hcr with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    obtain ⟨c', rc, shR⟩ := cr
    obtain ⟨hc1, hrc, hsh⟩ := hc
    simp only at hc1 hrc hsh
    subst hc1
    rw [hfst, hsnd] at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only at h
    obtain ⟨⟨r, ck1⟩, hmp, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
    obtain ⟨minor, fields, recursive⟩ := val
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨minors1, hm1v, h⟩ := bind_eq_ok h
    obtain ⟨args1, ha1v, h⟩ := bind_eq_ok h
    obtain ⟨G1, rbP, fqs, rbF, w, zq, idx, ind, mq, hq1, hgI1, hst1, hpeel, hhP, hrun, hfresh, hfp, hind, hmqi, hhead, hlenS, htk,
      hw, hrecs, hz, hzq, hhs, hhr, hhb, hord, hfr⟩ := minor_premise_ok nativeAuthorizedFrame hmp hinv ho hne hrc hps hmq (by simpa [alloc.vec.Vec.deref] using hsh) hgI
    have hne1 : ck1.en.locals.val ≠ [] := by obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp [hne]
    obtain ⟨G', newM, newA, hq', hgR, hstR, hms, has, hlMA, opens, hlo, hcerts, hopw, hopf, Mq, hMq, hMqo, hMqf⟩ :=
      ih iter1 ck1 minors1 args1 _ h ms cas ck' rfl G1 Δ hq1.inv hq1.outer hne1 hgI1 pqs
        (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals) mqs (hmq.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
        crs' (hcr'.imp fun _ _ hc => hc.mono hq1.xN) hlen
    have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
    have hzlt : zq.1.val < ck1.en.locals.val.length := hz.lt_len
    refine ⟨G', minor :: newM, (fields, recursive) :: newA, hq1.trans hq', hgR,
      fun g hg => hstR g (hst1 g hg),
      by rw [hms, Layered.Nbe.vec_push hm1v]; simp, by rw [has, Layered.Nbe.vec_push ha1v]; simp,
      by simp [hlMA], minorOpened fqs w zq :: opens, by simp [hlo],
      .cons ?_ (hcerts.imp fun _ _ hc => hc.mono (TermArenasExtend.refl _) ⟨[], by simp⟩ hl01 fun _ h => h), ?_, ?_,
      zq :: Mq, .cons (hz.grow hq'.xN hq'.locals) hMq, List.Pairwise.cons (fun q hq => ?_) hMqo, fun q hq => ?_⟩
    · exact MinorCert.mono ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, hpeel, hhP, hrun, hfresh, hfp, hind, hmqi, hhead, hlenS,
        htk, hw, hrecs, hz, hzq, hhs, hhr, hhb, hord, hfr, rfl⟩ hq'.xN hq'.locals (le_refl _) hstR
    · rw [List.flatten_cons, List.pairwise_append]
      refine ⟨hord, hopw, fun a ha b hb => ?_⟩
      have h1 := minorOpened_le_last hord a ha
      have h2 := hopf b hb
      omega
    · intro q hq
      rw [List.flatten_cons] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hfr q hq
      · exact le_trans hl01 (hopf q hq)
    · have := hz.lt_len
      have := hMqf q hq
      omega
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hfr _ (by simp [minorOpened])
      · exact le_trans hl01 (hMqf q hq)

include hF in
include hF in
/-- `inductive.rs:minor_premises`: every constructor's minor premise and arguments satisfy `MinorCert`. -/
theorem minor_premises_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} {ms : alloc.vec.Vec U32}
    {cas : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    (h : inductive.minor_premises ck ctors shapes inds params levels motives = Result.ok (.Ok (ms, cas), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hne : ck.en.locals.val ≠ [])
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    {mqs : List (U32 × RawTerm)} (hmq : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) motives.val mqs)
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      ms.val.length = cas.val.length ∧
      ∃ opens : List (List (U32 × RawTerm)), opens.length = ms.val.length ∧
      List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets ck.en.locals.val.length
        params.val.length inds.val levels.val pqs mqs cr x.1 x.2.1 x.2.2) crs (ms.val.zip (cas.val.zip opens)) ∧
      opens.flatten.Pairwise (fun a b => a.1.val < b.1.val) ∧ (∀ q ∈ opens.flatten, ck.en.locals.val.length ≤ q.1.val) ∧
      ∃ Mq, List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) ms.val Mq ∧
        Mq.Pairwise (fun a b => a.1.val < b.1.val) ∧ ∀ q ∈ Mq, ck.en.locals.val.length ≤ q.1.val := by
  unfold inductive.minor_premises at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨G', newM, newA, hq, hgR, hstR, hms, has, hl, opens, hlo, hc, hopw, hopf, Mq, hMq, hMqo, hMqf⟩ :=
    minor_premises_loop_ok inds params levels motives _ _ _ _ _ h ms cas ck' rfl G Δ hinv ho hne hgI pqs hps
      mqs hmq crs (by simpa [sliceRest] using hcr) (by simpa [sliceRest] using hlen)
  simp [alloc.vec.Vec.new] at hms has
  exact ⟨G', hq, hgR, hstR, by rw [hms, has, hl], opens, by rw [hms, hlo], by rw [hms, has]; exact hc, hopw, hopf, Mq,
    by rw [hms]; exact hMq, hMqo, hMqf⟩
#print axioms minor_premise_loop_ok
#print axioms minor_premise_ok
#print axioms minor_premises_ok
#print axioms app_post
#print axioms minor_premise_loop_err

end Layered.Check
