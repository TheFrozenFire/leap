import Proof.Terms.LevelEquiv
import Proof.Terms.PublicConstruction
import Proof.Terms.UniversesWF

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- An immediate node reading modulo universe values at every valuation. -/
def EvalNodeReads (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (node : expr_ast.Node) (x : ConLeche.Expr) : Prop :=
  ∃ y, NodeReads t env locals node y ∧ LevelEquiv y x

theorem EvalNodeReads.of_reads {t env locals node x} (h : NodeReads t env locals node x) :
    EvalNodeReads t env locals node x := ⟨x, h, .refl _⟩

theorem EvalNodeReads.mono {t t' env env' locals node x}
    (h : EvalNodeReads t env locals node x) (he : ReadingExtends t t' env env') :
    EvalNodeReads t' env' locals node x := ⟨h.choose, h.choose_spec.1.mono he, h.choose_spec.2⟩

theorem EvalNodeReads.at {t env locals node x i} (h : EvalNodeReads t env locals node x)
    (hi : (arenaData t.scope.nodes)[i.val]? = some node) : EvalExprReads t env locals i x :=
  ⟨h.choose, h.choose_spec.1.at hi, h.choose_spec.2⟩

theorem eval_node_spec {t env locals node x i t'}
    (hi : Kernel.Proof.Levels.NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : EvalNodeReads t env locals node x)
    (h : term.Terms.node t node = ok (i, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧ EvalExprReads t' env locals i x := by
  obtain ⟨y, hy, he⟩ := hr
  obtain ⟨hg, hr⟩ := node_spec hw.nodes hy h
  exact ⟨node_wf hi hw hy h, hg, y, hr, he⟩

theorem EvalNodeReads.sort {t env locals i u}
    (h : Kernel.Proof.Levels.EvalReads env.name_keys t.u.levels i u) :
    EvalNodeReads t env locals (.Sort i) (.sort u) := by
  obtain ⟨v, hv, he⟩ := h
  exact ⟨.sort v, .sort hv, fun φ => by simp only [evalLevels, he φ]⟩

/-- A vector of evaluated universe readings admits a vector of structural readings with the same values. -/
theorem eval_levels_readings {names source ids us}
    (h : List.Forall₂ (Kernel.Proof.Levels.EvalReads names source) ids us) :
    ∃ vs, List.Forall₂ (LevelReads names source) ids vs ∧
      ∀ φ, vs.map (ConLeche.Level.eval φ) = us.map (ConLeche.Level.eval φ) := by
  induction h with
  | nil => exact ⟨[], .nil, fun _ => rfl⟩
  | @cons i u ids us hu hus ih =>
    obtain ⟨v, hv, he⟩ := hu
    obtain ⟨vs, hvs, hevs⟩ := ih
    exact ⟨v :: vs, .cons hv hvs, fun φ => by simp only [List.map_cons, he φ, hevs φ]⟩

theorem EvalNodeReads.const {t env locals n nm args us}
    (hn : NameReads env.name_keys n nm)
    (hu : List.Forall₂ (Kernel.Proof.Levels.EvalReads env.name_keys t.u.levels) (universeIds args) us) :
    EvalNodeReads t env locals (.Const n args) (.const (ConLeche.Name.ofLeanName nm) us) := by
  obtain ⟨vs, hv, he⟩ := eval_levels_readings hu
  refine ⟨.const _ vs, .const hn hv, fun φ => ?_⟩
  simp only [evalLevels]
  have hs := congrArg (List.map numeralLevel) (he φ)
  simpa only [List.map_map, Function.comp_def] using congrArg (ConLeche.Expr.const _) hs

theorem EvalNodeReads.app {t env locals a b A B}
    (ha : EvalExprReads t env locals a A) (hb : EvalExprReads t env locals b B) :
    EvalNodeReads t env locals (.App a b) (.app A B) := by
  obtain ⟨a', ha', hea⟩ := ha
  obtain ⟨b', hb', heb⟩ := hb
  exact ⟨.app a' b', .app ha' hb', fun φ => by simp only [evalLevels, hea φ, heb φ]⟩

theorem EvalNodeReads.lam {t env locals a b A B}
    (ha : EvalExprReads t env locals a A) (hb : EvalExprReads t env locals b B) :
    EvalNodeReads t env locals (.Lam a b) (.lam A B) := by
  obtain ⟨a', ha', hea⟩ := ha
  obtain ⟨b', hb', heb⟩ := hb
  exact ⟨.lam a' b', .lam ha' hb', fun φ => by simp only [evalLevels, hea φ, heb φ]⟩

theorem EvalNodeReads.pi {t env locals a b A B}
    (ha : EvalExprReads t env locals a A) (hb : EvalExprReads t env locals b B) :
    EvalNodeReads t env locals (.Pi a b) (.forallE A B) := by
  obtain ⟨a', ha', hea⟩ := ha
  obtain ⟨b', hb', heb⟩ := hb
  exact ⟨.forallE a' b', .pi ha' hb', fun φ => by simp only [evalLevels, hea φ, heb φ]⟩

theorem EvalNodeReads.letE {t env locals a v b A V B}
    (ha : EvalExprReads t env locals a A) (hv : EvalExprReads t env locals v V)
    (hb : EvalExprReads t env locals b B) :
    EvalNodeReads t env locals (.Let a v b) (.letE A V B) := by
  obtain ⟨a', ha', hea⟩ := ha
  obtain ⟨v', hv', hev⟩ := hv
  obtain ⟨b', hb', heb⟩ := hb
  exact ⟨.letE a' v' b', .letE ha' hv' hb', fun φ => by simp only [evalLevels, hea φ, hev φ, heb φ]⟩

theorem EvalNodeReads.proj {t env locals n nm i a A}
    (hn : NameReads env.name_keys n nm) (ha : EvalExprReads t env locals a A) :
    EvalNodeReads t env locals (.Proj n i a) (.proj (ConLeche.Name.ofLeanName nm) i.val A) := by
  obtain ⟨a', ha', hea⟩ := ha
  exact ⟨.proj _ _ a', .proj hn ha', fun φ => by simp only [evalLevels, hea φ]⟩

/-- The generated derived node clone preserves its immediate representation. -/
theorem clone_node (node : expr_ast.Node) : expr_ast.Node.Insts.CoreCloneClone.clone node = ok node := by
  cases node <;> simp [expr_ast.Node.Insts.CoreCloneClone.clone, lift,
    expr_ast.universe_args.UniverseArgs.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone]
  next n args => cases args <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
    alloc.sync.Arc.clone]

end Kernel.Proof.Terms
