import Layered.Check.GenerateNested
import Layered.Check.InductiveEndToEnd
import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# Bridging Rust Nested Inductive Admission Level Checks to `Metalean`

1. **Level-equality bridge (`level_eval_eq_of_terms_level_eq`):** turns
   `universe.Terms.level_eq` into pointwise `Level.eval` equality (composed with
   `Metalean.levelRel_of_eval_eq` and `Metalean.levelOk_of_eval_eq` in
   `Metalean.Typing.NestedSupported`).
2. **Rust `Nested::check_container_levels` certificate extraction (`check_container_levels_cert`):**
   extracts from `inductive.Nested.check_container_levels` (`inductive.rs:2600-2627`) the exact
   container `Const`, inductive row, substituted universe level, `LevelArenaWF tMid.u.levels`, and
   `universe.Terms.level_eq` acceptance for every `(aux, occurrence) ∈ nst.mapping.val`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Level-Equality Bridge -/

/-- `universe.Terms.level_eq t l₁ l₂ = Result.ok true` certifies pointwise semantic equality of the
denoted `Metalean.Level`s under every level valuation. -/
theorem level_eval_eq_of_terms_level_eq {t : term.Terms} {l₁ l₂ : U32} {ul₁ ul₂ : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv₁ lv₂ : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv₁ : LvlEval (arenaCell t.u.levels) l₁ ul₁)
    (hEv₂ : LvlEval (arenaCell t.u.levels) l₂ ul₂)
    (hDen₁ : LvlDenotes ps ul₁ lv₁)
    (hDen₂ : LvlDenotes ps ul₂ lv₂)
    (hEq : universe.Terms.level_eq t l₁ l₂ = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv₁.eval ν = lv₂.eval ν := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have hu : ul₁ = ul₂ := verified_universe_equivalent_sound_lvlEval hlw.mem hEv₁ hEv₂ hEq
  subst hu
  intro ν
  let φ : U32 → Nat := fun u =>
    if hmem : u ∈ ps then ν ⟨ps.idxOf u, List.idxOf_lt_length_of_mem hmem⟩ else 0
  have hφ : ∀ i : Param ps.length, φ ps[i.val] = ν i := by
    intro i
    have hmem : ps[i.val] ∈ ps := List.getElem_mem i.isLt
    simp only [φ, hmem, ↓reduceDIte]
    congr 1
    exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)
  exact (hDen₁ ν φ hφ).symm.trans (hDen₂ ν φ hφ)

/-! ### 2. Extracting `level_eq` Certificates from Rust `Nested::check_container_levels` -/

/-- Exact container-level check certificate witnessed by `Nested::check_container_levels`
(`inductive.rs:2600-2627`) for one `(aux, occurrence)` entry of `nst.mapping`. -/
def ContainerLevelCert (inp inp' : parse.Input) (res : U32) (p : U32 × U32) : Prop :=
  ∃ (head container : U32) (us : expr_ast.universe_args.UniverseArgs)
    (val : env.Decl) (np ni : Usize) (ctors : alloc.vec.Vec U32) (rc rf : Bool) (ns : Usize)
    (al : alloc.vec.Vec U32) (result1 index level : U32) (tPre tMid : term.Terms),
    tPre.scope = inp.t.scope ∧
    ArenaExtends inp.t.u.levels tPre.u.levels ∧
    ArenaExtends tPre.u.levels tMid.u.levels ∧
    ArenaExtends tMid.u.levels inp'.t.u.levels ∧
    LevelArenaWF tMid.u.levels ∧
    inductive.Nested.check_container_levels_loop0_loop0 { inp with t := tPre } p.2 = Result.ok head ∧
    termCell inp.t.scope head.val = some (.Const container us) ∧
    env.Environment.get inp.env container = Result.ok (.Ok val) ∧
    val.kind = .Inductive np ni ctors rc rf ns al result1 index ∧
    (∃ (params : alloc.vec.Vec U32) (s2 : Slice U32),
      alloc.vec.CloneVec.clone core.clone.CloneU32 val.params = Result.ok params ∧
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok s2 ∧
      term.Terms.subst_level tPre result1 (alloc.vec.Vec.deref params) s2 = Result.ok (level, tMid)) ∧
    universe.Terms.level_eq tMid level res = Result.ok true

private theorem check_container_levels_loop_cert (ils : Slice U32) (nst : inductive.Nested) (res : U32) :
    ∀ (iter : core.slice.iter.Iter (U32 × U32)) (inp inp' : parse.Input),
      inductive.Nested.check_container_levels_loop0 ils iter nst inp res = Result.ok (.Ok (), inp') →
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp' = { inp with t := inp'.t } ∧
      inp'.t.scope = inp.t.scope ∧
      TermsGrow inp.t inp'.t ∧
      ∀ p ∈ sliceRest iter, ContainerLevelCert inp inp' res p := by
  partial_induct inductive.Nested.check_container_levels_loop0
  intro loop ih iter inp inp' h hok hlw hinst
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases hlist : sliceRest iter with
  | nil =>
    rw [hlist] at ho
    subst ho
    simp only at h
    cases Result.ok_injective h
    refine ⟨rfl, rfl, TermsGrow.refl _, fun _ hp => by cases hp⟩
  | cons p ps =>
    rw [hlist] at ho hrest
    subst ho
    obtain ⟨aux, occ⟩ := p
    simp only at h
    obtain ⟨head, hhead, h⟩ := bind_eq_ok h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
    cases Result.ok_injective hst
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [lift] at hi
    cases Result.ok_injective hi
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
    rw [node_clone] at hn2
    cases Result.ok_injective hn2
    cases n1 with
    | Const container us =>
      have hcell : termCell inp.t.scope head.val = some (.Const container us) := by
        have hc := arena_index_cell hok.terms.nodesWF hn1
        simpa [cast_usize_val] using hc
      have hlev : ∀ tt : term.Terms, tt.scope = inp.t.scope → StoreOK tt.u.levels tt.scope →
          ∀ x ∈ UniverseArgs.toList us, x.val < arenaLen tt.u.levels := fun tt hsc hok' x hx => by
        rw [hsc] at hok'
        exact hok'.terms.levelsIn _ _ hcell x hx
      simp only at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val =>
        simp only at h
        cases hvk : val.kind with
        | Inductive np ni ctors rc rf ns al result1 index =>
          rw [hvk] at h
          obtain ⟨params, hpar, h⟩ := bind_eq_ok h
          obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
          have hs2v := universe_args_slice hs2
          obtain ⟨⟨level, t0⟩, hsl, h⟩ := bind_eq_ok h
          obtain ⟨ht0, hg0⟩ := subst_level_grow hsl fun hok' x hx =>
            hlev inp.t rfl hok' x (by rw [← hs2v]; exact hx)
          obtain ⟨hok0, hlw0, hinst0, _, hxL0⟩ := hg0 hok hlw hinst
          obtain ⟨b, hb, h⟩ := bind_eq_ok h
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨i1, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨o1, it2⟩, _, h⟩ := bind_eq_ok h
            try simp only [Aeneas.Std.uncurry_apply_pair] at h
            obtain ⟨r1, _, h⟩ := bind_eq_ok h
            cases r1 with
            | Err _ =>
              simp only at h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok val1 =>
              simp only at h
              obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
              have hs5v := universe_args_slice hs5
              obtain ⟨⟨index1, t1⟩, hsl1, h⟩ := bind_eq_ok h
              obtain ⟨ht1, hg1⟩ := subst_level_grow hsl1 fun hok' x hx =>
                hlev t0 (by rw [ht0]) hok' x (by rw [← hs5v]; exact hx)
              obtain ⟨hok1, hlw1, hinst1, _, hxL1⟩ := hg1 hok0 hlw0 hinst0
              obtain ⟨i2, _, h⟩ := bind_eq_ok h
              obtain ⟨b1, _, h⟩ := bind_eq_ok h
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                cases (Prod.mk.inj (Result.ok_injective h)).1
              | true =>
                simp only [↓reduceIte] at h
                obtain ⟨heqR, hscR, hgR, hcertsR⟩ := ih iter1 { inp with t := t1 } inp' h hok1 hlw1 hinst1
                obtain ⟨_, _, _, _, hxLR⟩ := hgR hok1 hlw1 hinst1
                have hsc1 : t1.scope = inp.t.scope := by rw [ht1, ht0]
                refine ⟨by rw [heqR], hscR.trans hsc1, (hg0.trans hg1).trans hgR, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact ⟨head, container, us, val, np, ni, ctors, rc, rf, ns, al, result1, index,
                    level, inp.t, t0, rfl, ArenaExtends.refl _, hxL0, hxL1.trans hxLR, hlw0, hhead,
                    hcell, hr, hvk, ⟨params, s2, hpar, hs2, hsl⟩, hb⟩
                · obtain ⟨head', c', us', v', np', ni', ct', rc', rf', ns', al', r1', ix', lv',
                    tPre', tMid', hscP, hxLP, hxPM, hxLM, hlwM, hhd', hcl', hr', hvk', hsub', hleq'⟩ :=
                    hcertsR q (by rw [hrest]; exact hq')
                  exact ⟨head', c', us', v', np', ni', ct', rc', rf', ns', al', r1', ix', lv',
                    tPre', tMid', hscP.trans hsc1, (hxL0.trans hxL1).trans hxLP, hxPM, hxLM, hlwM,
                    hhd', by rw [← hsc1]; exact hcl', hr', hvk', hsub', hleq'⟩
        | _ =>
          rw [hvk] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1
    | _ =>
      simp only at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- **Rust `Nested::check_container_levels` certificate extraction:** when
`inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp')`, `inp.t` grows
monotonically and every `(aux, occ) ∈ nst.mapping.val` has a verified `ContainerLevelCert`
witnessing `universe.Terms.level_eq tMid level res = Result.ok true`. -/
theorem check_container_levels_cert {nst : inductive.Nested} {inp inp' : parse.Input}
    {res : U32} {ils : Slice U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (h : inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t.scope = inp.t.scope ∧
    TermsGrow inp.t inp'.t ∧
    ∀ p ∈ nst.mapping.val, ContainerLevelCert inp inp' res p := by
  unfold inductive.Nested.check_container_levels at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hrest : sliceRest iter = nst.mapping.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    simp [sliceRest]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := check_container_levels_loop_cert ils nst res iter inp inp' h hok hlw hinst
  exact ⟨h1, h2, h3, fun p hp => h4 p (hrest ▸ hp)⟩

#print axioms level_eval_eq_of_terms_level_eq
#print axioms check_container_levels_cert

end Layered.Check
