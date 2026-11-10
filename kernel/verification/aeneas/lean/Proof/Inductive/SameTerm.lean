import Proof.Inductive.NodeEquality
import Proof.Terms.RangeMemo

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev TermPairs := std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The terms of two handles have the same mathematical reading, independently of sharing. -/
def SameTerms (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (a b : U32) : Prop :=
  ∀ x, ExprReads t environment locals a x → ExprReads t environment locals b x

/-- Every memoized handle pair has already been justified by equality of its readings. -/
def TermPairsSound (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (seen : TermPairs) : Prop :=
  Terms.MemoWF (fun pair _ => SameTerms t environment locals pair.1 pair.2) seen.map

private theorem seen_contains {seen : TermPairs} {a b}
    (h : std.collections.hash.set.HashSet.contains
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) seen (a, b) = ok true) :
    ((a, b), ()) ∈ seen.map.contents.entries := by
  unfold std.collections.hash.set.HashSet.contains at h
  rw [show core.borrow.Borrow.Blanket (U32 × U32) = ⟨fun k => ok k⟩ from rfl,
    Model.search_identity _ Terms.u32_pair_eq_spec] at h
  simp only [bind_ok, Result.ok.injEq, Option.isSome_iff_exists] at h
  obtain ⟨p, hp⟩ := h
  have hk := Model.find_key _ _ _ hp
  have hm := List.mem_of_find?_eq_some hp
  rcases p with ⟨pair, value⟩
  change pair = (a, b) at hk
  subst pair
  cases value
  exact hm

private theorem seen_insert {t environment locals seen after a b fresh}
    (sound : TermPairsSound t environment locals seen)
    (same : SameTerms t environment locals a b)
    (h : std.collections.hash.set.HashSet.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen (a, b) = ok (fresh, after)) :
    TermPairsSound t environment locals after := by
  unfold std.collections.hash.set.HashSet.insert at h
  obtain ⟨⟨old, updated⟩, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact Terms.MemoWF.insert Terms.u32_pair_eq_spec sound same hi

private theorem same_nodes {t environment locals a b na nb}
    (ha : (arenaData t.scope.nodes)[a.val]? = some na)
    (hb : (arenaData t.scope.nodes)[b.val]? = some nb)
    (hn : na = nb) : SameTerms t environment locals a b := by
  intro x hx
  obtain ⟨stored, hs, hr⟩ := Terms.exprReads_node hx
  have he := Option.some.inj (ha.symm.trans hs)
  subst stored
  subst nb
  exact hr.at hb

private theorem same_binary {t environment locals a b x y u v}
    (ha : (arenaData t.scope.nodes)[a.val]? = some (.App x y))
    (hb : (arenaData t.scope.nodes)[b.val]? = some (.App u v))
    (hxu : SameTerms t environment locals x u) (hyv : SameTerms t environment locals y v) :
    SameTerms t environment locals a b := by
  intro result hr
  obtain ⟨node, hn, hr⟩ := Terms.exprReads_node hr
  have he := Option.some.inj (ha.symm.trans hn)
  subst node
  cases hr with
  | app hX hY => exact .app hb (hxu _ hX) (hyv _ hY)

private theorem same_lam {t environment locals a b x y u v}
    (ha : (arenaData t.scope.nodes)[a.val]? = some (.Lam x y))
    (hb : (arenaData t.scope.nodes)[b.val]? = some (.Lam u v))
    (hxu : SameTerms t environment locals x u) (hyv : SameTerms t environment locals y v) :
    SameTerms t environment locals a b := by
  intro result hr
  obtain ⟨node, hn, hr⟩ := Terms.exprReads_node hr
  have he := Option.some.inj (ha.symm.trans hn)
  subst node
  cases hr with
  | lam hX hY => exact .lam hb (hxu _ hX) (hyv _ hY)

private theorem same_pi {t environment locals a b x y u v}
    (ha : (arenaData t.scope.nodes)[a.val]? = some (.Pi x y))
    (hb : (arenaData t.scope.nodes)[b.val]? = some (.Pi u v))
    (hxu : SameTerms t environment locals x u) (hyv : SameTerms t environment locals y v) :
    SameTerms t environment locals a b := by
  intro result hr
  obtain ⟨node, hn, hr⟩ := Terms.exprReads_node hr
  have he := Option.some.inj (ha.symm.trans hn)
  subst node
  cases hr with
  | pi hX hY => exact .pi hb (hxu _ hX) (hyv _ hY)

private theorem same_let {t environment locals a b x y z u v w}
    (ha : (arenaData t.scope.nodes)[a.val]? = some (.Let x y z))
    (hb : (arenaData t.scope.nodes)[b.val]? = some (.Let u v w))
    (hxu : SameTerms t environment locals x u) (hyv : SameTerms t environment locals y v)
    (hzw : SameTerms t environment locals z w) : SameTerms t environment locals a b := by
  intro result hr
  obtain ⟨node, hn, hr⟩ := Terms.exprReads_node hr
  have he := Option.some.inj (ha.symm.trans hn)
  subst node
  cases hr with
  | letE hX hY hZ => exact .letE hb (hxu _ hX) (hyv _ hY) (hzw _ hZ)

private theorem same_proj {t environment locals a b n i x y}
    (ha : (arenaData t.scope.nodes)[a.val]? = some (.Proj n i x))
    (hb : (arenaData t.scope.nodes)[b.val]? = some (.Proj n i y))
    (hxy : SameTerms t environment locals x y) : SameTerms t environment locals a b := by
  intro result hr
  obtain ⟨node, hn, hr⟩ := Terms.exprReads_node hr
  have he := Option.some.inj (ha.symm.trans hn)
  subst node
  cases hr with
  | proj hn hX => exact .proj hb hn (hxy _ hX)

/-- The structural comparison's memo remains justified for either verdict. A positive verdict transports every mathematical reading from the first handle to the second. -/
theorem same_term_spec (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (storage : ArenaWF t.scope.nodes) :
    ∀ a b seen answer after, TermPairsSound t environment locals seen →
      inductive.same_term t a b seen = ok (answer, after) →
      TermPairsSound t environment locals after ∧
        (answer = true → SameTerms t environment locals a b) := by
  partial_induct inductive.same_term
  intro rec ih a b seen answer after sound h
  dsimp only at h
  split at h
  · next heq =>
    subst b
    cases Result.ok_injective h
    exact ⟨sound, fun _ _ hx => hx⟩
  · obtain ⟨found, hf, h⟩ := bind_eq_ok h
    cases found with
    | true =>
      simp (config := {zeta := true}) only [↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨sound, fun _ => sound _ _ (seen_contains hf)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
      obtain ⟨na, ha, h⟩ := bind_eq_ok h
      obtain ⟨nb, hb, h⟩ := bind_eq_ok h
      have ha : (arenaData t.scope.nodes)[a.val]? = some na := by simpa using Terms.node_index ha storage
      have hb : (arenaData t.scope.nodes)[b.val]? = some nb := by simpa using Terms.node_index hb storage
      have finish : ∀ current flag, TermPairsSound t environment locals current →
          (flag = true → SameTerms t environment locals a b) →
          (do
            if flag then
              let (_, next) ← std.collections.hash.set.HashSet.insert
                (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
                (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher current (a, b)
              ok (flag, next)
            else ok (flag, current)) = ok (answer, after) →
          TermPairsSound t environment locals after ∧
            (answer = true → SameTerms t environment locals a b) := by
        intro current flag hs he h
        cases flag with
        | false => cases Result.ok_injective h; exact ⟨hs, by simp⟩
        | true =>
          simp (config := {zeta := true}) only [↓reduceIte] at h
          obtain ⟨⟨fresh, next⟩, hi, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨seen_insert hs (he rfl) hi, he⟩
      cases na <;> cases nb <;>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      all_goals simp only [Aeneas.Std.bind_assoc, bind_ok] at h
      all_goals try {
        obtain ⟨flag, heq, h⟩ := bind_eq_ok h
        apply finish seen flag sound (fun ht => same_nodes ha hb (node_eq (ht ▸ heq)))
        exact h }
      case App.App =>
        obtain ⟨⟨flag, first⟩, hfirst, h⟩ := bind_eq_ok h
        obtain ⟨hs1, he1⟩ := ih _ _ _ _ _ sound hfirst
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases flag with
        | false =>
          simp (config := {zeta := true}) only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
          exact finish first false hs1 (by simp) h
        | true =>
          simp (config := {zeta := true}) only [↓reduceIte, Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨flag, second⟩, hsecond, h⟩ := bind_eq_ok h
          obtain ⟨hs2, he2⟩ := ih _ _ _ _ _ hs1 hsecond
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp (config := {zeta := true}) only [bind_ok, bind_ok] at h
          exact finish second flag hs2 (fun ht => same_binary ha hb (he1 rfl) (he2 ht)) h
      case Lam.Lam =>
        obtain ⟨⟨flag, first⟩, hfirst, h⟩ := bind_eq_ok h
        obtain ⟨hs1, he1⟩ := ih _ _ _ _ _ sound hfirst
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases flag with
        | false =>
          simp (config := {zeta := true}) only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
          exact finish first false hs1 (by simp) h
        | true =>
          simp (config := {zeta := true}) only [↓reduceIte, Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨flag, second⟩, hsecond, h⟩ := bind_eq_ok h
          obtain ⟨hs2, he2⟩ := ih _ _ _ _ _ hs1 hsecond
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp (config := {zeta := true}) only [bind_ok, bind_ok] at h
          exact finish second flag hs2 (fun ht => same_lam ha hb (he1 rfl) (he2 ht)) h
      case Pi.Pi =>
        obtain ⟨⟨flag, first⟩, hfirst, h⟩ := bind_eq_ok h
        obtain ⟨hs1, he1⟩ := ih _ _ _ _ _ sound hfirst
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases flag with
        | false =>
          simp (config := {zeta := true}) only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
          exact finish first false hs1 (by simp) h
        | true =>
          simp (config := {zeta := true}) only [↓reduceIte, Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨flag, second⟩, hsecond, h⟩ := bind_eq_ok h
          obtain ⟨hs2, he2⟩ := ih _ _ _ _ _ hs1 hsecond
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp (config := {zeta := true}) only [bind_ok, bind_ok] at h
          exact finish second flag hs2 (fun ht => same_pi ha hb (he1 rfl) (he2 ht)) h
      case Let.Let =>
        obtain ⟨⟨flag, first⟩, hfirst, h⟩ := bind_eq_ok h
        obtain ⟨hs1, he1⟩ := ih _ _ _ _ _ sound hfirst
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases flag with
        | false =>
          simp (config := {zeta := true}) only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [bind_ok] at h
          exact finish first false hs1 (by simp) h
        | true =>
          simp (config := {zeta := true}) only [↓reduceIte, Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨flag, second⟩, hsecond, h⟩ := bind_eq_ok h
          obtain ⟨hs2, he2⟩ := ih _ _ _ _ _ hs1 hsecond
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases flag with
          | false =>
            simp (config := {zeta := true}) only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
            exact finish second false hs2 (by simp) h
          | true =>
            simp (config := {zeta := true}) only [↓reduceIte, Aeneas.Std.bind_assoc, bind_ok] at h
            obtain ⟨⟨flag, third⟩, hthird, h⟩ := bind_eq_ok h
            obtain ⟨hs3, he3⟩ := ih _ _ _ _ _ hs2 hthird
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            simp (config := {zeta := true}) only [bind_ok, bind_ok] at h
            exact finish third flag hs3 (fun ht => same_let ha hb (he1 rfl) (he2 rfl) (he3 ht)) h
      case Proj.Proj =>
        rename_i n i x haRaw haCont m j y hbRaw
        simp only [core.cmp.impls.PartialEqU32.eq] at h
        by_cases hn : n = m
        · subst m
          simp (config := {zeta := true}) only [decide_true, ↓reduceIte] at h
          by_cases hij : i = j
          · subst j
            simp (config := {zeta := true}) only [decide_true, ↓reduceIte, Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc] at h
            obtain ⟨⟨flag, first⟩, hfirst, h⟩ := bind_eq_ok h
            obtain ⟨hs1, he1⟩ := ih _ _ _ _ _ sound hfirst
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            simp (config := {zeta := true}) only [bind_ok, bind_ok] at h
            exact finish first flag hs1 (fun ht => same_proj ha hb (he1 ht)) h
          · simp (config := {zeta := true}) only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            simp only [bind_ok] at h
            exact finish seen false sound (by simp) h
        · simp (config := {zeta := true}) only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_ok] at h
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [bind_ok] at h
          exact finish seen false sound (by simp) h

/-- A fresh structural-comparison memo contains no unproved equalities. -/
theorem term_pairs_default_sound {t environment locals seen}
    (h : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default (U32 × U32)
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok seen) :
    TermPairsSound t environment locals seen := by
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at h
  obtain ⟨memo, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm
  obtain ⟨builder, hb, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm
  intro pair value hv
  simp [Model.FiniteMap.empty] at hv

/-- A successful equality fast path begun with the actual default memo transports the source term's complete mathematical reading. -/
theorem same_term_from_default {t environment locals a b seen after x}
    (storage : ArenaWF t.scope.nodes)
    (initial : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default (U32 × U32)
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok seen)
    (h : inductive.same_term t a b seen = ok (true, after))
    (hr : ExprReads t environment locals a x) : ExprReads t environment locals b x :=
  (same_term_spec t environment locals storage a b seen true after (term_pairs_default_sound initial) h).2 rfl x hr

end Kernel.Proof.Inductive
