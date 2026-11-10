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
  /-- The rule recorded at each node. -/
  rule : Nat → Nat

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

/-! ## The trace construction

The trace is built by recording one fresh node per derivation, after the
nodes it depends on, and no node is a dependency of two nodes: a derivation
used twice is recorded twice, never shared through a memo (`Build`,
`Build.record`). The premises of the cycle's steps are then guarantees:
- **evidence predates the runs consuming it**: nodes recorded before a run
  have smaller identifiers, and so does everything they reach
  (`Trace.supp_lt_of_roots`);
- **links have no node of their own**: an obligation counts the roots its
  evidence records (`SupInst.roots`), so the support of a link is the union
  of its recorded derivations' supports;
- **the observation does not reach the body's evaluation node**: a node
  reaching another one is that node or reaches its unique consumer
  (`Trace.reach_consumer`), so an observation recorded before the consumer of
  the body's evaluation, and other than it, does not reach it
  (`Trace.not_mem_supp_of_consumer`). With a memo the evaluation could have a
  second consumer inside the observation. -/

/-- A node other than the start is reached through one of its consumers. -/
theorem Trace.Reach.consumer {T : Trace} {i k : Nat} (h : T.Reach i k) :
    k = i ∨ ∃ p, k ∈ T.deps p ∧ T.Reach i p := by
  induction h with
  | refl => exact Or.inl rfl
  | @dep i j k hj _ ih =>
    rcases ih with rfl | ⟨p, hp, hjp⟩
    · exact Or.inr ⟨i, hj, .refl⟩
    · exact Or.inr ⟨p, hp, .dep hj hjp⟩

/-- Every node a set of roots recorded before `r` reaches is older than `r`. -/
theorem Trace.supp_lt_of_roots {T : Trace} {S : Finset Nat} {r : Nat} (h : ∀ i ∈ S, i < r) :
    ∀ k ∈ T.supp S, k < r := fun k hk => by
  obtain ⟨i, hi, hik⟩ := Trace.mem_supp.mp hk
  exact Nat.lt_of_le_of_lt hik.le (h i hi)

/-- A trace whose nodes have at most one consumer. -/
def Trace.Linear (T : Trace) : Prop := ∀ i i' j, j ∈ T.deps i → j ∈ T.deps i' → i = i'

/-- **In a linear trace, a node reaching another one is it or reaches its
consumer.** -/
theorem Trace.reach_consumer {T : Trace} (hT : T.Linear) {o r c : Nat} (hc : r ∈ T.deps c)
    (h : T.Reach o r) (hne : o ≠ r) : T.Reach o c := by
  rcases h.consumer with rfl | ⟨p, hp, hop⟩
  · exact absurd rfl hne
  · exact hT p c r hp hc ▸ hop

/-- **Roots recorded before a node's consumer, other than the node, do not
reach it**, in a linear trace. -/
theorem Trace.not_mem_supp_of_consumer {T : Trace} (hT : T.Linear) {O : Finset Nat} {r c : Nat}
    (hc : r ∈ T.deps c) (hO : ∀ o ∈ O, o ≠ r ∧ o < c) : r ∉ T.supp O := fun h => by
  obtain ⟨o, ho, hor⟩ := Trace.mem_supp.mp h
  have := (Trace.reach_consumer hT hc hor (hO o ho).1).le
  have := (hO o ho).2
  omega

/-- **A trace under construction**: the nodes recorded so far, below `n`,
each with at most one consumer. -/
structure Build where
  n : Nat
  trace : Trace
  recorded : ∀ i, trace.deps i ≠ ∅ → i < n
  linear : trace.Linear

/-- The empty trace. -/
def Build.empty : Build where
  n := 0
  trace := ⟨fun _ => ∅, fun _ _ h => absurd h (Finset.notMem_empty _), fun _ => 0⟩
  recorded _ h := absurd rfl h
  linear _ _ _ h := absurd h (Finset.notMem_empty _)

/-- **Recording a derivation**: a fresh node `B.n` of rule `l` depending on
recorded nodes that no node consumes yet. -/
def Build.record (B : Build) (ds : Finset Nat) (l : Nat) (hlt : ∀ j ∈ ds, j < B.n)
    (hfree : ∀ j ∈ ds, ∀ i, j ∉ B.trace.deps i) : Build where
  n := B.n + 1
  trace := ⟨fun i => if i = B.n then ds else B.trace.deps i, fun i j hj => by
    by_cases hi : i = B.n
    · simp only [hi, ↓reduceIte] at hj; exact hi ▸ hlt j hj
    · simp only [hi, ↓reduceIte] at hj; exact B.trace.deps_lt i j hj,
    fun i => if i = B.n then l else B.trace.rule i⟩
  recorded i h := by
    by_cases hi : i = B.n
    · omega
    · simp only [hi, ↓reduceIte] at h; exact Nat.lt_succ_of_lt (B.recorded i h)
  linear i i' j h h' := by
    by_cases hi : i = B.n <;> by_cases hi' : i' = B.n <;> simp only [hi, hi', ↓reduceIte] at h h'
    · exact hi.trans hi'.symm
    · exact absurd h' (hfree j h i')
    · exact absurd h (hfree j h' i)
    · exact B.linear i i' j h h'

theorem Build.record_deps {B : Build} {ds l hlt hfree} : (B.record ds l hlt hfree).trace.deps B.n = ds := by
  simp [Build.record]

theorem Build.record_rule {B : Build} {ds l hlt hfree} : (B.record ds l hlt hfree).trace.rule B.n = l := by
  simp [Build.record]

/-- Nodes recorded before keep their dependencies. -/
theorem Build.record_deps_old {B : Build} {ds l hlt hfree} {i : Nat} (hi : i ≠ B.n) :
    (B.record ds l hlt hfree).trace.deps i = B.trace.deps i := by
  simp [Build.record, hi]

/-- Nodes recorded before keep their rules. -/
theorem Build.record_rule_old {B : Build} {ds l hlt hfree} {i : Nat} (hi : i ≠ B.n) :
    (B.record ds l hlt hfree).trace.rule i = B.trace.rule i := by
  simp [Build.record, hi]

/-! ### Recording derivations

A derivation is recorded by recording its premises, each into the trace the
previous one left, and then a fresh node depending on their roots
(`Build.Acc`, `Build.Acc.close`). Recording only adds nodes and consumes only
nodes it added (`Build.Ext`); what a recorded node depends on survives every
later recording (`Build.Keeps`). -/

/-- `B'` keeps `B`'s nodes, their dependencies and their rules. -/
def Build.Keeps (B B' : Build) : Prop :=
  B.n ≤ B'.n ∧ (∀ i < B.n, B'.trace.deps i = B.trace.deps i) ∧ ∀ i < B.n, B'.trace.rule i = B.trace.rule i

/-- `B'` extends `B`: it keeps `B`, and its new nodes consume only new nodes. -/
def Build.Ext (B B' : Build) : Prop := B.Keeps B' ∧ ∀ i j, B.n ≤ i → j ∈ B'.trace.deps i → B.n ≤ j

/-- A recorded node no node consumes yet. -/
def Build.Root (B : Build) (n : Nat) : Prop := n < B.n ∧ ∀ i, n ∉ B.trace.deps i

theorem Build.Keeps.refl (B : Build) : B.Keeps B := ⟨le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Build.Keeps.trans {B₁ B₂ B₃ : Build} (h₁ : B₁.Keeps B₂) (h₂ : B₂.Keeps B₃) : B₁.Keeps B₃ :=
  ⟨h₁.1.trans h₂.1, fun i hi => (h₂.2.1 i (Nat.lt_of_lt_of_le hi h₁.1)).trans (h₁.2.1 i hi),
    fun i hi => (h₂.2.2 i (Nat.lt_of_lt_of_le hi h₁.1)).trans (h₁.2.2 i hi)⟩

theorem Build.Ext.refl (B : Build) : B.Ext B :=
  ⟨.refl B, fun i j hi hj => by
    have := B.trace.deps_lt i j hj
    have := B.recorded i (Finset.ne_empty_of_mem hj)
    omega⟩

theorem Build.Ext.trans {B₁ B₂ B₃ : Build} (h₁ : B₁.Ext B₂) (h₂ : B₂.Ext B₃) : B₁.Ext B₃ :=
  ⟨h₁.1.trans h₂.1, fun i j hi hj => by
    by_cases hi₂ : B₂.n ≤ i
    · exact Nat.le_trans h₁.1.1 (h₂.2 i j hi₂ hj)
    · exact h₁.2 i j hi (h₂.1.2.1 i (Nat.lt_of_not_le hi₂) ▸ hj)⟩

/-- A node of `B` no node consumes stays unconsumed in an extension. -/
theorem Build.Root.ext {B B' : Build} {n : Nat} (h : B.Root n) (e : B.Ext B') : B'.Root n := by
  refine ⟨Nat.lt_of_lt_of_le h.1 e.1.1, fun i hi => ?_⟩
  by_cases hiB : B.n ≤ i
  · have := e.2 i n hiB hi
    have := h.1
    omega
  · exact h.2 i (e.1.2.1 i (Nat.lt_of_not_le hiB) ▸ hi)

/-- A predicate on nodes of a trace is **recordable**: from every trace under
construction, an extension records it at a new unconsumed node, and it
survives every later recording. -/
def Build.Records (P : Trace → Nat → Prop) : Prop :=
  ∀ B : Build, ∃ B' n, B.Ext B' ∧ B.n ≤ n ∧ B'.Root n ∧ ∀ B'', B'.Keeps B'' → P B''.trace n

/-- The roots `S` of the premises recorded so far, from `B₀` to `B`. -/
structure Build.Acc (B₀ B : Build) (S : Finset Nat) : Prop where
  ext : B₀.Ext B
  roots : ∀ j ∈ S, B.Root j ∧ B₀.n ≤ j

theorem Build.Acc.start (B₀ : Build) : B₀.Acc B₀ ∅ := ⟨.refl B₀, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- Recording a premise. -/
theorem Build.Acc.step {B₀ B : Build} {S : Finset Nat} {P : Trace → Nat → Prop} (a : B₀.Acc B S)
    (h : Build.Records P) :
    ∃ B' n, B.Keeps B' ∧ B₀.Acc B' (insert n S) ∧ ∀ B'', B'.Keeps B'' → P B''.trace n := by
  obtain ⟨B', n, e, hl, hr, ht⟩ := h B
  refine ⟨B', n, e.1, ⟨a.ext.trans e, fun j hj => ?_⟩, ht⟩
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨hr, Nat.le_trans a.ext.1.1 hl⟩
  · exact ⟨(a.roots j hj).1.ext e, (a.roots j hj).2⟩

/-- The node of a premise that is recorded only under condition `c`. -/
noncomputable def Trace.opt (c : Prop) (n : Nat) : Finset Nat := by
  classical exact if c then {n} else ∅

/-- Recording a premise required only under condition `c`. -/
theorem Build.Acc.stepOpt {B₀ B : Build} {S : Finset Nat} {c : Prop} {P : Trace → Nat → Prop}
    (a : B₀.Acc B S) (h : c → Build.Records P) :
    ∃ B' n, B.Keeps B' ∧ B₀.Acc B' (S ∪ Trace.opt c n) ∧ (c → ∀ B'', B'.Keeps B'' → P B''.trace n) := by
  classical
  by_cases hc : c
  · obtain ⟨B', n, k, a', ht⟩ := a.step (h hc)
    refine ⟨B', n, k, ?_, fun _ => ht⟩
    have : S ∪ Trace.opt c n = insert n S := by
      unfold Trace.opt
      rw [if_pos hc, Finset.union_comm, ← Finset.insert_eq]
    rw [this]
    exact a'
  · refine ⟨B, 0, .refl B, ?_, fun h' => absurd h' hc⟩
    have : S ∪ Trace.opt c 0 = S := by
      unfold Trace.opt
      rw [if_neg hc, Finset.union_empty]
    rw [this]
    exact a

/-- **Recording a rule's conclusion**: a fresh node of rule `l` depending on
its premises' roots. -/
theorem Build.Acc.close {B₀ B : Build} {S : Finset Nat} {l : Nat} {Q : Trace → Nat → Prop} (a : B₀.Acc B S)
    (mk : ∀ B'', B.Keeps B'' → B''.trace.deps B.n = S → B''.trace.rule B.n = l → Q B''.trace B.n) :
    ∃ B' n, B₀.Ext B' ∧ B₀.n ≤ n ∧ B'.Root n ∧ ∀ B'', B'.Keeps B'' → Q B''.trace n := by
  have hlt : ∀ j ∈ S, j < B.n := fun j hj => (a.roots j hj).1.1
  have hfree : ∀ j ∈ S, ∀ i, j ∉ B.trace.deps i := fun j hj => (a.roots j hj).1.2
  let B' := B.record S l hlt hfree
  have hk : B.Keeps B' := ⟨Nat.le_succ _, fun i hi => Build.record_deps_old (Nat.ne_of_lt hi),
    fun i hi => Build.record_rule_old (Nat.ne_of_lt hi)⟩
  have hd : B'.trace.deps B.n = S := Build.record_deps
  have hl : B'.trace.rule B.n = l := Build.record_rule
  refine ⟨B', B.n, ⟨⟨Nat.le_trans a.ext.1.1 (Nat.le_succ _), fun i hi => ?_, fun i hi => ?_⟩,
    fun i j hi hj => ?_⟩, a.ext.1.1, ⟨Nat.lt_succ_self _, fun i hi => ?_⟩, fun B'' k => ?_⟩
  · rw [hk.2.1 i (Nat.lt_of_lt_of_le hi a.ext.1.1)]
    exact a.ext.1.2.1 i hi
  · rw [hk.2.2 i (Nat.lt_of_lt_of_le hi a.ext.1.1)]
    exact a.ext.1.2.2 i hi
  · by_cases hiB : i = B.n
    · subst hiB; rw [hd] at hj; exact (a.roots j hj).2
    · rw [Build.record_deps_old hiB] at hj; exact a.ext.2 i j hi hj
  · by_cases hiB : i = B.n
    · subst hiB; rw [hd] at hi; exact Nat.lt_irrefl _ (hlt _ hi)
    · rw [Build.record_deps_old hiB] at hi
      have := B.trace.deps_lt i _ hi
      have := B.recorded i (Finset.ne_empty_of_mem hi)
      omega
  · exact mk B'' (hk.trans k) ((k.2.1 B.n (Nat.lt_succ_self _)).trans hd)
      ((k.2.2 B.n (Nat.lt_succ_self _)).trans hl)

/-- **The fragment's cycle decreases on a constructed trace**, from the
recording order alone: the body's evidence was recorded before its
evaluation node, and the closure's certificate and the argument's evidence
before the apply node. -/
theorem cycle_decreases_built {B : Build} {E Rn L g C : Finset Nat} {re t rb : Nat}
    (hre : re ∈ Rn) (hL : ∀ i ∈ L, ∃ j ∈ E, B.trace.Reach j i) (holdE : ∀ i ∈ E, i < re)
    (ht : ∃ j ∈ L, B.trace.Reach j t) (hg : ∀ i ∈ g, ∃ j ∈ L, B.trace.Reach j i)
    (hrb : rb ∈ B.trace.deps t) (hC : ∀ i ∈ C, ∃ j ∈ insert rb g, B.trace.Reach j i)
    (holdg : ∀ i ∈ g, i < t) :
    (supportOrder B.trace).rel ⟨rankInterp, L⟩ ⟨rankBody, E ∪ Rn⟩ ∧
      (supportOrder B.trace).rel ⟨rankRun, insert t g⟩ ⟨rankInterp, L⟩ ∧
      (supportOrder B.trace).rel ⟨rankBody, C⟩ ⟨rankRun, insert t g⟩ :=
  cycle_decreases hre hL (Trace.supp_lt_of_roots holdE) ht hg hrb hC (Trace.supp_lt_of_roots holdg)

/-- **The application body with the function from a cell decreases on a
constructed trace**: the cells' links and the generic inference were recorded
before the evaluation node, and the observation, other than that node,
before the node consuming it. -/
theorem appFromCell_decreases_built {B : Build} {E B' O C : Finset Nat} {re rx ra rb c : Nat}
    (hrx : rx ∈ B.trace.deps re) (hra : ra ∈ B.trace.deps re) (hrb : rb ∈ B.trace.deps ra)
    (hC : ∀ i ∈ C, (∃ j ∈ E ∪ B' ∪ O, B.trace.Reach j i) ∨ B.trace.Reach rx i ∨ B.trace.Reach rb i)
    (hold : ∀ i ∈ E ∪ B', i < re) (hc : re ∈ B.trace.deps c) (hO : ∀ o ∈ O, o ≠ re ∧ o < c) :
    (supportOrder B.trace).rel ⟨rankBody, C⟩ ⟨rankBody, insert re (E ∪ B' ∪ O)⟩ :=
  appFromCell_decreases hrx hra hrb hC (Trace.supp_lt_of_roots hold)
    (Trace.not_mem_supp_of_consumer B.linear hc hO)

end Kernel.Proof.Nbe
