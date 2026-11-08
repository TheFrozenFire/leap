import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.WellFounded

namespace Kernel.Proof.Nbe

/-! # Support-set accounting, on the fragment's cycle

Ghost trace nodes carry explicit identifiers in a checked table (`Trace`):
each node lists its dependencies, recorded before it, so with smaller
identifiers. The **support** of a set of roots is everything they depend on,
themselves included (`Trace.supp`). A link the proof builds has no node of
its own: its support is the union of the supports of what it records. An
obligation instance counts the support of its evidence and runs together, so
shared derivations count once (`SupInst.measure`), and the order is
lexicographic in that count and the kind's rank (`supportOrder`), the rank
putting a link's interpretation above the soundness of the runs it records.

The fragment's cycle, `BodyCoherence → interpretation → run soundness →
BodyCoherence`, and the direct call at the application body with the function
from a cell, decrease on the actual supports (`cycle_decreases`):
- **coherence → interpretation** (`interp_decreases`): the interpreted link's
  evidence predates the body's evaluation, whose node the coherence counts;
- **interpretation → run soundness** (`linkRun_le`): the run and the ghost
  evidence of the values it consumes are part of the link's support; the
  support may stay the same, and the rank decreases;
- **run soundness → body coherence at β** (`beta_decreases`): the apply node
  is dropped; the closure's certificate and the argument's evidence predate
  it, the body run is one of its dependencies;
- **application body with the function from a cell** (`appFromCell_decreases`):
  the body's evaluation node is dropped; the closure's certificate, the
  argument's designation and the observation reach only nodes the parent
  counts, none of them that node.

Each step needs only that evidence predates the runs consuming it, which the
chronological identifiers give, and that the proof's links record existing
nodes. -/

/-- A checked ghost trace: each node's dependencies come before it. -/
structure Trace where
  deps : Nat → Finset Nat
  deps_lt : ∀ i j, j ∈ deps i → j < i

/-- Node `j` is reachable from node `i` along dependencies, `i` included. -/
inductive Trace.Reach (T : Trace) : Nat → Nat → Prop
  | refl {i} : T.Reach i i
  | dep {i j k} : j ∈ T.deps i → T.Reach j k → T.Reach i k

theorem Trace.Reach.le {T : Trace} {i k : Nat} (h : T.Reach i k) : k ≤ i := by
  induction h with
  | refl => exact le_refl _
  | dep hj _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (T.deps_lt _ _ hj))

theorem Trace.Reach.trans {T : Trace} {i j k : Nat} (h₁ : T.Reach i j) (h₂ : T.Reach j k) : T.Reach i k := by
  induction h₁ with
  | refl => exact h₂
  | dep hj _ ih => exact .dep hj (ih h₂)

open Classical in
/-- The support of a node: the nodes it reaches. -/
noncomputable def Trace.node (T : Trace) (i : Nat) : Finset Nat :=
  (Finset.range (i + 1)).filter (T.Reach i)

/-- The support of a set of roots. -/
noncomputable def Trace.supp (T : Trace) (S : Finset Nat) : Finset Nat := S.biUnion T.node

theorem Trace.mem_node {T : Trace} {i k : Nat} : k ∈ T.node i ↔ T.Reach i k := by
  classical
  simp only [Trace.node, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.le, h⟩⟩

theorem Trace.mem_supp {T : Trace} {S : Finset Nat} {k : Nat} : k ∈ T.supp S ↔ ∃ i ∈ S, T.Reach i k := by
  simp [Trace.supp, Trace.mem_node]

theorem Trace.supp_mono {T : Trace} {S S' : Finset Nat} (h : ∀ i ∈ S, ∃ j ∈ S', T.Reach j i) :
    T.supp S ⊆ T.supp S' := by
  intro k hk
  obtain ⟨i, hi, hik⟩ := Trace.mem_supp.mp hk
  obtain ⟨j, hj, hji⟩ := h i hi
  exact Trace.mem_supp.mpr ⟨j, hj, hji.trans hik⟩

/-- **Strict decrease of a support**: a child whose roots are reached from the
parent's, and which does not reach a node the parent counts, has a smaller
support. -/
theorem Trace.supp_lt {T : Trace} {S S' : Finset Nat} {r : Nat} (h : ∀ i ∈ S, ∃ j ∈ S', T.Reach j i)
    (hr : r ∈ T.supp S') (hn : r ∉ T.supp S) : (T.supp S).card < (T.supp S').card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Trace.supp_mono h, fun he => hn (he ▸ hr)⟩)

/-- An obligation instance on supports: its kind's rank and its roots. -/
structure SupInst where
  rank : Nat
  roots : Finset Nat

/-- The measure: the size of the support of its evidence and runs together. -/
noncomputable def SupInst.measure (T : Trace) (o : SupInst) : Nat := (T.supp o.roots).card

/-- **The support order**: the support's size, then the kind's rank. -/
noncomputable def supportOrder (T : Trace) : WellFoundedRelation SupInst :=
  invImage (fun o => (o.measure T, o.rank)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

/-- The kinds' ranks: a link's interpretation above the obligations on its runs. -/
def rankBody : Nat := 0
def rankInterp : Nat := 1
def rankRun : Nat := 0

/-- **Coherence → interpretation.** The body coherence counts the cells'
links (evidence `E`) and the body's runs, among them the evaluation node `re`;
the interpreted link `L` records only nodes `E` reaches, none of which is
`re`: the evidence predates the run. -/
theorem interp_decreases {T : Trace} {E Rn L : Finset Nat} {re : Nat} (hre : re ∈ Rn)
    (hL : ∀ i ∈ L, ∃ j ∈ E, T.Reach j i) (hold : ∀ k ∈ T.supp E, k < re) :
    (supportOrder T).rel ⟨rankInterp, L⟩ ⟨rankBody, E ∪ Rn⟩ := by
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := re) (fun i hi => ?_) ?_ ?_)
  · obtain ⟨j, hj, h⟩ := hL i hi
    exact ⟨j, Finset.mem_union_left _ hj, h⟩
  · exact Trace.mem_supp.mpr ⟨re, Finset.mem_union_right _ hre, .refl⟩
  · intro h
    have := hold re (Trace.supp_mono hL h)
    omega

/-- **Interpretation → run soundness.** A run `t` the link records and the
ghost evidence `g` of the values it consumes lie in the link's support; the
support does not grow, and the rank decreases. -/
theorem linkRun_le {T : Trace} {L : Finset Nat} {t : Nat} {g : Finset Nat} (ht : ∃ j ∈ L, T.Reach j t)
    (hg : ∀ i ∈ g, ∃ j ∈ L, T.Reach j i) :
    (supportOrder T).rel ⟨rankRun, insert t g⟩ ⟨rankInterp, L⟩ := by
  have hsub : T.supp (insert t g) ⊆ T.supp L := Trace.supp_mono fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ht
    · exact hg i hi
  rcases Nat.lt_or_eq_of_le (Finset.card_le_card hsub) with h | h
  · exact Prod.Lex.left _ _ h
  · show Prod.Lex _ _ ((T.supp (insert t g)).card, rankRun) ((T.supp L).card, rankInterp)
    rw [h]
    exact Prod.Lex.right _ (show rankRun < rankInterp by decide)

/-- **Run soundness → body coherence at β.** The apply node `t` depends on the
body run `rb`; the closure's certificate and the argument's evidence are in
`g`, recorded before `t`. The child counts `g` and `rb`, not `t`. -/
theorem beta_decreases {T : Trace} {t rb : Nat} {g C : Finset Nat} (hrb : rb ∈ T.deps t)
    (hC : ∀ i ∈ C, ∃ j ∈ insert rb g, T.Reach j i) (hold : ∀ k ∈ T.supp g, k < t) :
    (supportOrder T).rel ⟨rankBody, C⟩ ⟨rankRun, insert t g⟩ := by
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := t) (fun i hi => ?_) ?_ ?_)
  · obtain ⟨j, hj, h⟩ := hC i hi
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨t, Finset.mem_insert_self _ _, .dep hrb h⟩
    · exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
  · exact Trace.mem_supp.mpr ⟨t, Finset.mem_insert_self _ _, .refl⟩
  · intro h
    obtain ⟨i, hi, hit⟩ := Trace.mem_supp.mp h
    obtain ⟨j, hj, hji⟩ := hC i hi
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have := (hji.trans hit).le
      have := T.deps_lt _ _ hrb
      omega
    · have := hold t (Trace.mem_supp.mpr ⟨j, hj, hji.trans hit⟩)
      omega

/-- **Application body with the function from a cell.** The parent counts the
cells' links `E`, its generic inference `B`, its evaluation node `re` and the
observation `O`. `re` depends on the argument's evaluation `rx` and the apply
node, which depends on the β body run `rb`. The child counts the closure's
captures, certificate and the argument's designation (reached from `E`, `B`
and `rx`), `rb`, and the observation. `E` and `B` predate `re`, and the
observation does not reach it. -/
theorem appFromCell_decreases {T : Trace} {E B O C : Finset Nat} {re rx ra rb : Nat}
    (hrx : rx ∈ T.deps re) (hra : ra ∈ T.deps re) (hrb : rb ∈ T.deps ra)
    (hC : ∀ i ∈ C, (∃ j ∈ E ∪ B ∪ O, T.Reach j i) ∨ T.Reach rx i ∨ T.Reach rb i)
    (hold : ∀ k ∈ T.supp (E ∪ B), k < re) (hO : re ∉ T.supp O) :
    (supportOrder T).rel ⟨rankBody, C⟩ ⟨rankBody, insert re (E ∪ B ∪ O)⟩ := by
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := re) (fun i hi => ?_) ?_ ?_)
  · rcases hC i hi with ⟨j, hj, h⟩ | h | h
    · exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · exact ⟨re, Finset.mem_insert_self _ _, .dep hrx h⟩
    · exact ⟨re, Finset.mem_insert_self _ _, .dep hra (.dep hrb h)⟩
  · exact Trace.mem_supp.mpr ⟨re, Finset.mem_insert_self _ _, .refl⟩
  · intro h
    obtain ⟨i, hi, hit⟩ := Trace.mem_supp.mp h
    rcases hC i hi with ⟨j, hj, hji⟩ | hxi | hbi
    · simp only [Finset.mem_union] at hj
      rcases hj with (hj | hj) | hj
      · have := hold re (Trace.mem_supp.mpr ⟨j, Finset.mem_union_left _ hj, hji.trans hit⟩); omega
      · have := hold re (Trace.mem_supp.mpr ⟨j, Finset.mem_union_right _ hj, hji.trans hit⟩); omega
      · exact hO (Trace.mem_supp.mpr ⟨j, hj, hji.trans hit⟩)
    · have := (hxi.trans hit).le; have := T.deps_lt _ _ hrx; omega
    · have := (hbi.trans hit).le; have := T.deps_lt _ _ hrb; have := T.deps_lt _ _ hra; omega

/-- **The fragment's cycle decreases on actual supports**: from a body
coherence, through the interpretation of a link it consumes and the soundness
of a run that link records, to the body coherence at that run's β step, each
call is below its caller in the support order. -/
theorem cycle_decreases {T : Trace} {E Rn L g C : Finset Nat} {re t rb : Nat}
    (hre : re ∈ Rn) (hL : ∀ i ∈ L, ∃ j ∈ E, T.Reach j i) (holdE : ∀ k ∈ T.supp E, k < re)
    (ht : ∃ j ∈ L, T.Reach j t) (hg : ∀ i ∈ g, ∃ j ∈ L, T.Reach j i)
    (hrb : rb ∈ T.deps t) (hC : ∀ i ∈ C, ∃ j ∈ insert rb g, T.Reach j i) (holdg : ∀ k ∈ T.supp g, k < t) :
    (supportOrder T).rel ⟨rankInterp, L⟩ ⟨rankBody, E ∪ Rn⟩ ∧
      (supportOrder T).rel ⟨rankRun, insert t g⟩ ⟨rankInterp, L⟩ ∧
      (supportOrder T).rel ⟨rankBody, C⟩ ⟨rankRun, insert t g⟩ :=
  ⟨interp_decreases hre hL holdE, linkRun_le ht hg, beta_decreases hrb hC holdg⟩

end Kernel.Proof.Nbe
