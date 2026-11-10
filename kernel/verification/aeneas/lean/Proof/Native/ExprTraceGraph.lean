import Proof.Native.ExprTrace
import Proof.Native.ExprGraph

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Immutable inputs and monotone worklists of a successful expression trace. -/
structure MatchGrowth (before after : native.Match) : Prop where
  frame : MatchFrame before after
  dependencies : ∀ p ∈ before.dependencies.val, p ∈ after.dependencies.val
  expressions : ∀ p ∈ cacheKeys before.expressions, p ∈ cacheKeys after.expressions
  levels : ∀ p ∈ cacheKeys before.levels, p ∈ cacheKeys after.levels

theorem MatchGrowth.refl (m : native.Match) : MatchGrowth m m :=
  ⟨.refl _, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem MatchGrowth.trans {a b c : native.Match} (h : MatchGrowth a b) (h' : MatchGrowth b c) :
    MatchGrowth a c :=
  ⟨h.frame.trans h'.frame, fun p hp => h'.dependencies p (h.dependencies p hp),
    fun p hp => h'.expressions p (h.expressions p hp), fun p hp => h'.levels p (h.levels p hp)⟩

/-- A dependency append retains all prior names and records the added name. -/
theorem DependencyPush.members {m : native.Match} {n deps} (h : DependencyPush m n deps) :
    deps.val = m.dependencies.val ++ [n] := by
  unfold DependencyPush alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [List.concat_eq_append]
  · simp at h

private theorem insertion_growth {m : native.Match} {a b fresh hs deps}
    (hi : ExprInsert m a b fresh hs)
    (hd : ∀ p ∈ m.dependencies.val, p ∈ deps.val) :
    MatchGrowth m {m with expressions := hs, dependencies := deps} ∧
      (a, b) ∈ cacheKeys hs := by
  obtain ⟨_, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hd,
    fun p hp => (hk p).mpr (Or.inr hp), fun _ hp => hp⟩, (hk _).mpr (Or.inl rfl)⟩

/-- Universe traces grow the level memo while preserving expression pairs
and dependencies. -/
theorem LevelTrace.growth {m out : native.Match} {a b} (h : LevelTrace m a b out) :
    MatchGrowth m out := by
  refine ⟨h.frame, ?_, ?_, h.memo.retains⟩
  · intro p hp; rwa [h.memo.dependencies]
  · intro p hp; rwa [h.memo.expressions]

theorem UniverseSequence.growth {m out : native.Match} {pairs} (h : UniverseSequence m pairs out) :
    MatchGrowth m out := by
  refine ⟨h.frame, ?_, ?_, h.memo.2.2.1⟩
  · intro p hp; rwa [h.memo.1]
  · intro p hp; rwa [h.memo.2.1]

/-- Every successful finite expression comparison retains the old worklists
and records its root pair. -/
theorem ExprTrace.growth {m out : native.Match} {a b} (h : ExprTrace m a b out) :
    MatchGrowth m out ∧ (a, b) ∈ cacheKeys out.expressions := by
  induction h with
  | hit hi | bound hi _ | str hi _ => exact insertion_growth hi (fun _ h => h)
  | nat hi _ hd =>
    apply insertion_growth hi
    rcases hd with rfl | ⟨n, hp⟩
    · exact fun _ h => h
    · intro p hm; rw [hp.members]; exact List.mem_append_left _ hm
  | sort hi _ ht =>
    obtain ⟨hg, hm⟩ := insertion_growth hi (fun _ h => h)
    exact ⟨hg.trans ht.growth, ht.growth.expressions _ hm⟩
  | const hi _ hd _ _ ht =>
    obtain ⟨hg, hm⟩ := insertion_growth hi
      (fun p hp => by rw [hd.members]; exact List.mem_append_left _ hp)
    exact ⟨hg.trans ht.growth, ht.growth.expressions _ hm⟩
  | app hi _ left right ih₁ ih₂ | lam hi _ left right ih₁ ih₂ | pi hi _ left right ih₁ ih₂ =>
    obtain ⟨hg, hm⟩ := insertion_growth hi (fun _ h => h)
    exact ⟨(hg.trans ih₁.1).trans ih₂.1, ih₂.1.expressions _ (ih₁.1.expressions _ hm)⟩
  | letE hi _ first second third ih₁ ih₂ ih₃ =>
    obtain ⟨hg, hm⟩ := insertion_growth hi (fun _ h => h)
    exact ⟨((hg.trans ih₁.1).trans ih₂.1).trans ih₃.1,
      ih₃.1.expressions _ (ih₂.1.expressions _ (ih₁.1.expressions _ hm))⟩
  | proj hi _ hd _ child ih =>
    obtain ⟨hg, hm⟩ := insertion_growth hi
      (fun p hp => by rw [hd.members]; exact List.mem_append_left _ hp)
    exact ⟨hg.trans ih.1, ih.1.expressions _ hm⟩

/-- Locally checked expression nodes remain valid as both memos grow. -/
theorem ExprNodePair.mono {m out : native.Match} (hf : MatchFrame m out)
    {ee ee' le le' : U32 → U32 → Prop}
    (he : ∀ a b, ee a b → ee' a b) (hl : ∀ a b, le a b → le' a b) {u v}
    (hp : ExprNodePair m ee le u v) : ExprNodePair out ee' le' u v := by
  cases hp with
  | bound => exact .bound
  | sort h => exact .sort (hl _ _ h)
  | const hn hlen hs =>
    exact .const (by simpa only [native.Match.name, hf.2.1, hf.2.2.1] using hn)
      hlen (fun p hp => hl _ _ (hs p hp))
  | app h h' => exact .app (he _ _ h) (he _ _ h')
  | lam h h' => exact .lam (he _ _ h) (he _ _ h')
  | pi h h' => exact .pi (he _ _ h) (he _ _ h')
  | letE h h' h'' => exact .letE (he _ _ h) (he _ _ h') (he _ _ h'')
  | proj hn h =>
    exact .proj (by simpa only [native.Match.name, hf.2.1, hf.2.2.1] using hn) (he _ _ h)
  | nat => exact .nat
  | str => exact .str

theorem ExprLocal.mono {m out : native.Match} (hf : MatchFrame m out)
    {pairs pairs' levels levels' : List (U32 × U32)}
    (he : ∀ p ∈ pairs, p ∈ pairs') (hl : ∀ p ∈ levels, p ∈ levels') {a b}
    (h : ExprLocal m pairs levels a b) : ExprLocal out pairs' levels' a b := by
  obtain ⟨u, v, hu, hv, hp⟩ := h
  exact ⟨u, v, by simpa only [hf.1] using hu, by simpa only [hf.2.2.1] using hv,
    hp.mono hf (fun a b h => he (a, b) h) (fun a b h => hl (a, b) h)⟩

/-- Unresolved ancestor pairs in an expression comparison. They impose no
semantic premise until their finite child comparisons have returned. -/
def ExprGraphOpen (m : native.Match) (holes : List (U32 × U32)) : Prop :=
  ∀ a b, (a, b) ∈ cacheKeys m.expressions → (a, b) ∉ holes →
    ExprLocal m (cacheKeys m.expressions) (cacheKeys m.levels) a b

private theorem ExprGraphOpen.insert {m : native.Match} {holes} (hg : ExprGraphOpen m holes)
    {a b fresh hs deps} (hi : ExprInsert m a b fresh hs) :
    ExprGraphOpen {m with expressions := hs, dependencies := deps} ((a, b) :: holes) := by
  obtain ⟨_, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  intro p q hm hn
  rcases (hk (p, q)).mp hm with heq | hold
  · exact False.elim (hn (List.mem_cons.mpr (Or.inl heq)))
  · exact (hg p q hold (fun hh => hn (List.mem_cons_of_mem _ hh))).mono
      (m := m) (out := {m with expressions := hs, dependencies := deps}) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun p hp => (hk p).mpr (Or.inr hp)) (fun _ h => h)

private theorem ExprGraphOpen.hit {m : native.Match} {holes} (hg : ExprGraphOpen m holes)
    {a b hs} (hi : ExprInsert m a b false hs) : ExprGraphOpen {m with expressions := hs} holes := by
  classical
  obtain ⟨hfresh, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  have hseen : (a, b) ∈ cacheKeys m.expressions := by
    by_contra hn
    cases hfresh.mpr hn
  intro p q hm hn
  have hold : (p, q) ∈ cacheKeys m.expressions := by
    rcases (hk (p, q)).mp hm with heq | hold
    · exact heq ▸ hseen
    · exact hold
  exact (hg p q hold hn).mono (m := m) (out := {m with expressions := hs}) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun p hp => (hk p).mpr (Or.inr hp)) (fun _ h => h)

private theorem ExprGraphOpen.close {m : native.Match} {holes} {a b}
    (hg : ExprGraphOpen m ((a, b) :: holes))
    (hl : ExprLocal m (cacheKeys m.expressions) (cacheKeys m.levels) a b) : ExprGraphOpen m holes := by
  intro p q hm hn
  by_cases he : (p, q) = (a, b)
  · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact hl
  · exact hg p q hm (by simpa only [List.mem_cons, not_or] using And.intro he hn)

private theorem ExprGraphOpen.levels {m out : native.Match} {holes}
    (hg : ExprGraphOpen m holes) (hf : MatchGrowth m out)
    (he : out.expressions = m.expressions) : ExprGraphOpen out holes := by
  intro p q hm hn
  exact (hg p q (by simpa only [he] using hm) hn).mono hf.frame hf.expressions hf.levels

private theorem levelGraph_unchanged {m out : native.Match}
    (hg : LevelGraphOpen m []) (hf : MatchFrame m out) (he : out.levels = m.levels) :
    LevelGraphOpen out [] := by
  intro p q hm hn
  exact (hg p q (by simpa only [he] using hm) hn).mono hf
    (fun p hp => by simpa only [he] using hp)

private theorem ExprNodes.local {m out : native.Match} {a b u v}
    (hn : ExprNodes m a b u v) (storage : MatchStorage m) (hf : MatchFrame m out)
    (hp : ExprNodePair out (fun a b => (a, b) ∈ cacheKeys out.expressions)
      (fun a b => (a, b) ∈ cacheKeys out.levels) u v) :
    ExprLocal out (cacheKeys out.expressions) (cacheKeys out.levels) a b := by
  have hca : (UScalar.cast .Usize a).val = a.val := by scalar_tac
  have hcb : (UScalar.cast .Usize b).val = b.val := by scalar_tac
  exact ⟨u, v, by simpa only [hca, hf.1] using Levels.arena_get hn.1 storage.actualNodes,
    by simpa only [hcb, hf.2.2.1] using Levels.arena_get hn.2 storage.referenceNodes, hp⟩

/-- Successful finite expression traces close all their new expression holes
and preserve a closed universe graph. -/
theorem ExprTrace.graph {m out : native.Match} {a b} (ht : ExprTrace m a b out) :
    MatchStorage m → ∀ holes, ExprGraphOpen m holes → LevelGraphOpen m [] →
      ExprGraphOpen out holes ∧ LevelGraphOpen out [] := by
  induction ht with
  | hit hi =>
    intro storage holes hg hl
    exact ⟨hg.hit hi, levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl⟩
  | bound hi hn | str hi hn =>
    intro storage holes hg hl
    refine ⟨(hg.insert hi).close (hn.local storage ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_),
      levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl⟩
    first | exact .bound | exact .str
  | nat hi hn _ =>
    intro storage holes hg hl
    exact ⟨(hg.insert hi).close (hn.local storage ⟨rfl, rfl, rfl, rfl, rfl⟩ .nat),
      levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl⟩
  | sort hi hn child =>
    intro storage holes hg hl
    have hl' := child.graph (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) [] (levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
    exact ⟨((hg.insert hi).levels child.growth child.memo.expressions).close
      (hn.local storage (MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ child.frame) (.sort child.memo.records)), hl'⟩
  | const hi hn hd hname hlen seq =>
    intro storage holes hg hl
    have hl' := seq.graph (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) (levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
    refine ⟨((hg.insert hi).levels seq.growth seq.memo.2.1).close
      (hn.local storage (?_) (.const ?_ hlen seq.memo.2.2.2)), hl'⟩
    · exact (MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ seq.frame)
    · simpa only [native.Match.name, seq.frame.2.1, seq.frame.2.2.1] using hname
  | app hi hn left right ih₁ ih₂ | lam hi hn left right ih₁ ih₂ | pi hi hn left right ih₁ ih₂ =>
    intro storage holes hg hl
    obtain ⟨he₁, hl₁⟩ := ih₁ (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) _ (hg.insert hi) (levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
    obtain ⟨he₂, hl₂⟩ := ih₂ (storage.frame ((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ left.growth.1.frame))) _ he₁ hl₁
    refine ⟨he₂.close (hn.local storage (?_) ?_), hl₂⟩
    · exact (MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ left.growth.1.frame).trans right.growth.1.frame
    · first
      | exact .app (right.growth.1.expressions _ left.growth.2) right.growth.2
      | exact .lam (right.growth.1.expressions _ left.growth.2) right.growth.2
      | exact .pi (right.growth.1.expressions _ left.growth.2) right.growth.2
  | letE hi hn first second third ih₁ ih₂ ih₃ =>
    intro storage holes hg hl
    obtain ⟨he₁, hl₁⟩ := ih₁ (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) _ (hg.insert hi) (levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
    obtain ⟨he₂, hl₂⟩ := ih₂ (storage.frame ((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ first.growth.1.frame))) _ he₁ hl₁
    obtain ⟨he₃, hl₃⟩ := ih₃ (storage.frame (((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ first.growth.1.frame).trans second.growth.1.frame))) _ he₂ hl₂
    exact ⟨he₃.close (hn.local storage
      (((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ first.growth.1.frame).trans second.growth.1.frame).trans third.growth.1.frame)
      (.letE (third.growth.1.expressions _ (second.growth.1.expressions _ first.growth.2))
        (third.growth.1.expressions _ second.growth.2) third.growth.2)), hl₃⟩
  | proj hi hn hd hname child ih =>
    intro storage holes hg hl
    obtain ⟨he, hl'⟩ := ih (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) _ (hg.insert hi) (levelGraph_unchanged hl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl)
    refine ⟨he.close (hn.local storage
      (MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ child.growth.1.frame)
      (.proj ?_ child.growth.2)), hl'⟩
    simpa only [native.Match.name, child.growth.1.frame.2.1, child.growth.1.frame.2.2.1] using hname

/-- Successful generated expression matching preserves exact syntax after
positional instantiation of bound universe parameters. Both input memos may
already contain locally checked pairs from the declaration's earlier checks. -/
theorem match_expr_bound_readings {m out : native.Match} {a b : U32}
    (storage : MatchStorage m)
    (nameStorage : Spec.ArenaWF m.env.name_keys)
    (referenceNameStorage : Spec.ArenaWF m.reference.input.env.name_keys)
    (hg : ExprGraphOpen m []) (hl : LevelGraphOpen m [])
    (h : native.Match.expr m a b = ok (true, out))
    {ps qs : List ConLeche.Name}
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    {A B : ConLeche.Expr}
    (ha : Spec.ExprReads m.actual m.env Spec.noLocals a A)
    (hb : Spec.ExprReads m.reference.input.t m.reference.input.env Spec.noLocals b B)
    (us : List ConLeche.Level) (hu : us.length = ps.length) :
    A.instantiateLevelParams ps us = B.instantiateLevelParams qs us := by
  have ht := match_expr_trace _ _ _ _ h
  obtain ⟨hout, hlout⟩ := ht.graph storage [] hg hl
  have he : ExprGraph out (cacheKeys out.expressions) (cacheKeys out.levels) :=
    fun p q hm => hout p q hm (by simp)
  have hle : LevelGraph out (cacheKeys out.levels) := fun p q hm => hlout p q hm (by simp)
  rcases ht.growth.1.frame with ⟨hactual, henv, href, hparams, hrefparams⟩
  exact he.reads hle (by simpa only [henv] using nameStorage)
    (by simpa only [href] using referenceNameStorage) (by simpa only [henv] using hia) (by simpa only [href] using hib)
    (by simpa only [henv, hparams] using hp) (by simpa only [href, hrefparams] using hq)
    (by simpa only [henv, hactual] using ha) (by simpa only [href] using hb)
    ht.growth.2 us hu

end Kernel.Proof.Native
