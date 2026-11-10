import Proof.Native.LevelTrace
import Proof.Native.LevelGraph
import Proof.Native.MemoGrowth

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Physical storage validity of the immutable matcher inputs. -/
structure MatchStorage (m : native.Match) : Prop where
  actualLevels : Spec.ArenaWF m.actual.u.levels
  referenceLevels : Spec.ArenaWF m.reference.input.t.u.levels
  actualNodes : Spec.ArenaWF m.actual.scope.nodes
  referenceNodes : Spec.ArenaWF m.reference.input.t.scope.nodes

/-- Matcher memo growth retains physical storage validity. -/
theorem MatchStorage.frame {m out : native.Match} (hw : MatchStorage m)
    (hf : MatchFrame m out) : MatchStorage out := by
  rcases hf with ⟨ha, he, hr, hp, hq⟩
  exact ⟨by simpa only [ha] using hw.actualLevels, by simpa only [hr] using hw.referenceLevels,
    by simpa only [ha] using hw.actualNodes, by simpa only [hr] using hw.referenceNodes⟩

/-- A level-memo update retains every immutable matcher input. -/
theorem levelUpdate_frame (m : native.Match) (hs) : MatchFrame m {m with levels := hs} :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every finite successful universe trace preserves its immutable inputs. -/
theorem LevelTrace.frame {m out : native.Match} {a b : U32} (ht : LevelTrace m a b out) :
    MatchFrame m out := by
  induction ht with
  | hit | zero | param => exact levelUpdate_frame _ _
  | succ _ _ _ ih => exact (levelUpdate_frame _ _).trans ih
  | max _ _ _ _ ih₁ ih₂ | imax _ _ _ _ ih₁ ih₂ =>
    exact ((levelUpdate_frame _ _).trans ih₁).trans ih₂

private theorem insertion_post {m : native.Match} {a b fresh hs}
    (hi : LevelInsert m a b fresh hs) : LevelMemoPost m {m with levels := hs} a b := by
  obtain ⟨_, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  exact ⟨rfl, rfl, fun p hp => (hk p).mpr (Or.inr hp), (hk _).mpr (Or.inl rfl)⟩

private theorem LevelMemoPost.then {m mid out : native.Match} {a b c d : U32}
    (h : LevelMemoPost m mid a b) (h' : LevelMemoPost mid out c d) : LevelMemoPost m out a b :=
  ⟨h'.dependencies.trans h.dependencies, h'.expressions.trans h.expressions,
    fun p hp => h'.retains p (h.retains p hp), h'.retains _ h.records⟩

/-- The successful trace records its root pair and retains every prior memo
key. Inserted ancestors remain available while child traces are processed. -/
theorem LevelTrace.memo {m out : native.Match} {a b : U32} (ht : LevelTrace m a b out) :
    LevelMemoPost m out a b := by
  induction ht with
  | hit hi | zero hi _ | param hi _ _ => exact insertion_post hi
  | succ hi _ _ ih => exact (insertion_post hi).then ih
  | max hi _ _ _ ih₁ ih₂ | imax hi _ _ _ ih₁ ih₂ =>
    exact ((insertion_post hi).then ih₁).then ih₂

/-- Local node alignment survives immutable-input preservation and edge growth. -/
theorem LevelNodePair.mono {m out : native.Match} (hf : MatchFrame m out)
    {edge edge' : U32 → U32 → Prop} (he : ∀ a b, edge a b → edge' a b) {u v}
    (hp : LevelNodePair m edge u v) : LevelNodePair out edge' u v := by
  rcases hf with ⟨hactual, henv, href, hparams, hrefparams⟩
  cases hp with
  | zero => exact .zero
  | param h =>
    exact .param (by simpa only [ParameterAlignment, native.Match.name, henv, href, hparams,
      hrefparams] using h)
  | succ h => exact .succ (he _ _ h)
  | max h h' => exact .max (he _ _ h) (he _ _ h')
  | imax h h' => exact .imax (he _ _ h) (he _ _ h')

/-- Local node evidence can be reused in a larger memo with the same inputs. -/
theorem LevelLocal.mono {m out : native.Match} (hf : MatchFrame m out)
    {pairs pairs' : List (U32 × U32)} (he : ∀ p ∈ pairs, p ∈ pairs') {a b}
    (hl : LevelLocal m pairs a b) : LevelLocal out pairs' a b := by
  obtain ⟨u, v, hu, hv, hp⟩ := hl
  refine ⟨u, v, ?_, ?_, hp.mono hf (fun a b h => he (a, b) h)⟩
  · simpa only [hf.1] using hu
  · simpa only [hf.2.2.1] using hv

/-- Locally closed memo evidence with explicit unresolved ancestor pairs.
These holes describe in-progress insertions and assert no reading equality. -/
def LevelGraphOpen (m : native.Match) (holes : List (U32 × U32)) : Prop :=
  ∀ a b, (a, b) ∈ cacheKeys m.levels → (a, b) ∉ holes →
    LevelLocal m (cacheKeys m.levels) a b

private theorem LevelGraphOpen.insert {m : native.Match} {holes : List (U32 × U32)}
    (hg : LevelGraphOpen m holes) {a b fresh hs} (hi : LevelInsert m a b fresh hs) :
    LevelGraphOpen {m with levels := hs} ((a, b) :: holes) := by
  obtain ⟨_, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  intro p q hm hnot
  rcases (hk (p, q)).mp hm with heq | hold
  · exact False.elim (hnot (List.mem_cons.mpr (Or.inl heq)))
  · exact (hg p q hold (fun hh => hnot (List.mem_cons_of_mem _ hh))).mono
      (levelUpdate_frame _ _) (fun p hp => (hk p).mpr (Or.inr hp))

private theorem LevelGraphOpen.hit {m : native.Match} {holes : List (U32 × U32)}
    (hg : LevelGraphOpen m holes) {a b hs} (hi : LevelInsert m a b false hs) :
    LevelGraphOpen {m with levels := hs} holes := by
  classical
  obtain ⟨hfresh, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  have hseen : (a, b) ∈ cacheKeys m.levels := by
    by_contra hn
    have hfalse := hfresh.mpr hn
    cases hfalse
  intro p q hm hnot
  have hold : (p, q) ∈ cacheKeys m.levels := by
    rcases (hk (p, q)).mp hm with heq | hold
    · exact heq ▸ hseen
    · exact hold
  exact (hg p q hold hnot).mono (levelUpdate_frame _ _)
    (fun p hp => (hk p).mpr (Or.inr hp))

private theorem LevelGraphOpen.close {m : native.Match} {holes : List (U32 × U32)} {a b}
    (hg : LevelGraphOpen m ((a, b) :: holes))
    (hl : LevelLocal m (cacheKeys m.levels) a b) : LevelGraphOpen m holes := by
  intro p q hm hnot
  by_cases he : (p, q) = (a, b)
  · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact hl
  · exact hg p q hm (by simpa only [List.mem_cons, not_or] using And.intro he hnot)

private theorem LevelNodes.local {m out : native.Match} {a b u v}
    (hn : LevelNodes m a b u v) (storage : MatchStorage m) (hf : MatchFrame m out)
    (hp : LevelNodePair out (fun a b => (a, b) ∈ cacheKeys out.levels) u v) :
    LevelLocal out (cacheKeys out.levels) a b := by
  have hca : (UScalar.cast .Usize a).val = a.val := by scalar_tac
  have hcb : (UScalar.cast .Usize b).val = b.val := by scalar_tac
  refine ⟨u, v, ?_, ?_, hp⟩
  · simpa only [hca, hf.1] using Levels.arena_get hn.1 storage.actualLevels
  · simpa only [hcb, hf.2.2.1] using Levels.arena_get hn.2 storage.referenceLevels

/-- Closing a finite successful trace fills every newly inserted node's hole
after its children return. Existing memo entries need only be locally closed. -/
theorem LevelTrace.graph {m out : native.Match} {a b : U32} (ht : LevelTrace m a b out) :
    MatchStorage m → ∀ holes, LevelGraphOpen m holes → LevelGraphOpen out holes := by
  induction ht with
  | hit hi => intro storage holes hg; exact hg.hit hi
  | zero hi hn =>
    intro storage holes hg
    exact (hg.insert hi).close (hn.local storage (levelUpdate_frame _ _) .zero)
  | param hi hn ha =>
    intro storage holes hg
    exact (hg.insert hi).close (hn.local storage (levelUpdate_frame _ _) (.param ha))
  | succ hi hn child ih =>
    intro storage holes hg
    exact (ih (storage.frame (levelUpdate_frame _ _)) _ (hg.insert hi)).close
      (hn.local storage ((levelUpdate_frame _ _).trans child.frame) (.succ child.memo.records))
  | max hi hn left right ih₁ ih₂ =>
    intro storage holes hg
    exact (ih₂ (storage.frame ((levelUpdate_frame _ _).trans left.frame)) _
      (ih₁ (storage.frame (levelUpdate_frame _ _)) _ (hg.insert hi))).close
      (hn.local storage (((levelUpdate_frame _ _).trans left.frame).trans right.frame)
        (.max (right.memo.retains _ left.memo.records) right.memo.records))
  | imax hi hn left right ih₁ ih₂ =>
    intro storage holes hg
    exact (ih₂ (storage.frame ((levelUpdate_frame _ _).trans left.frame)) _
      (ih₁ (storage.frame (levelUpdate_frame _ _)) _ (hg.insert hi))).close
      (hn.local storage (((levelUpdate_frame _ _).trans left.frame).trans right.frame)
        (.imax (right.memo.retains _ left.memo.records) right.memo.records))

/-- Starting from an empty level memo, a successful generated comparison
produces a closed graph containing the compared pair. -/
theorem match_level_closedGraph {m out : native.Match} {a b : U32}
    (storage : MatchStorage m)
    (hempty : cacheKeys m.levels = [])
    (h : native.Match.level m a b = ok (true, out)) :
    MatchFrame m out ∧ (a, b) ∈ cacheKeys out.levels ∧ LevelGraph out (cacheKeys out.levels) := by
  have ht := match_level_trace _ _ _ _ h
  refine ⟨ht.frame, ht.memo.records, ?_⟩
  have hg : LevelGraphOpen m [] := by intro p q hm; rw [hempty] at hm; cases hm
  have hout := ht.graph storage [] hg
  intro p q hm
  exact hout p q hm (by simp)

/-- A successful generated level comparison preserves the exact instantiated
readings when its prior memo graph is closed. Raw name injectivity is the
name-coherence invariant, and the two parameter lists are read independently. -/
theorem match_level_bound_readings {m out : native.Match} {a b : U32}
    (storage : MatchStorage m)
    (nameStorage : Spec.ArenaWF m.env.name_keys)
    (referenceNameStorage : Spec.ArenaWF m.reference.input.env.name_keys)
    (hg : LevelGraphOpen m []) (h : native.Match.level m a b = ok (true, out))
    {ps qs : List ConLeche.Name}
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    {A B : ConLeche.Level}
    (ha : Spec.LevelReads m.env.name_keys m.actual.u.levels a A)
    (hb : Spec.LevelReads m.reference.input.env.name_keys m.reference.input.t.u.levels b B)
    (us : List ConLeche.Level) (hu : us.length = ps.length) :
    ConLeche.Level.subst ps us A = ConLeche.Level.subst qs us B := by
  have ht := match_level_trace _ _ _ _ h
  have hout := ht.graph storage [] hg
  have hclosed : LevelGraph out (cacheKeys out.levels) :=
    fun p q hm => hout p q hm (by simp)
  rcases ht.frame with ⟨hactual, henv, href, hparams, hrefparams⟩
  exact hclosed.reads (by simpa only [henv] using nameStorage)
    (by simpa only [href] using referenceNameStorage) (by simpa only [henv] using hia) (by simpa only [href] using hib)
    (by simpa only [henv, hparams] using hp) (by simpa only [href, hrefparams] using hq)
    (by simpa only [henv, hactual] using ha) (by simpa only [href] using hb)
    ht.memo.records us hu

end Kernel.Proof.Native
