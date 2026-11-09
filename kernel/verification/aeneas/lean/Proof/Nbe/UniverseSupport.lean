import Proof.Nbe.TermScope

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A universe level whose value is independent of its assignment. -/
def Lvl.Constant (u : Lvl) : Prop := ∀ φ ψ, u φ = u ψ

theorem Lvl.Constant.under {u : Lvl} (hu : u.Constant) (σ : CEnv) : (u.under σ).Constant :=
  fun φ ψ => hu (σ.subst φ) (σ.subst ψ)

theorem Lvl.Constant.allows {u : Lvl} (hu : u.Constant) (Δ : Ctx) : Δ.Allows u :=
  fun φ ψ _ => hu φ ψ

/-- A universe leaf occurring in stored syntax. Bound and free term indices introduce no universe leaf. -/
inductive UniverseLeaf (W : World) : U32 → Lvl → Prop
  | sort {term handle level} : W.node term = some (.Sort handle) → W.level handle = some level →
      UniverseLeaf W term level
  | constant {term constantName handles levels level} : W.node term = some (.Const constantName handles) →
      W.args handles = some levels → level ∈ levels → UniverseLeaf W term level
  | appFunction {term function argument level} : W.node term = some (.App function argument) →
      UniverseLeaf W function level → UniverseLeaf W term level
  | appArgument {term function argument level} : W.node term = some (.App function argument) →
      UniverseLeaf W argument level → UniverseLeaf W term level
  | lamDomain {term domain body level} : W.node term = some (.Lam domain body) →
      UniverseLeaf W domain level → UniverseLeaf W term level
  | lamBody {term domain body level} : W.node term = some (.Lam domain body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | piDomain {term domain body level} : W.node term = some (.Pi domain body) →
      UniverseLeaf W domain level → UniverseLeaf W term level
  | piBody {term domain body level} : W.node term = some (.Pi domain body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | letType {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W type level → UniverseLeaf W term level
  | letValue {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W value level → UniverseLeaf W term level
  | letBody {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | projection {term constantName index subject level} : W.node term = some (.Proj constantName index subject) →
      UniverseLeaf W subject level → UniverseLeaf W term level

/-- Every universe leaf is constant after the environment's captured substitution. -/
def UniverseUnder (W : World) (σ : CEnv) (e : U32) : Prop :=
  ∀ level, UniverseLeaf W e level → (level.under σ).Constant

namespace UniverseUnder

theorem sub {W σ e c} (h : UniverseUnder W σ e)
    (leaves : ∀ level, UniverseLeaf W c level → UniverseLeaf W e level) :
    UniverseUnder W σ c := fun level leaf => h level (leaves level leaf)

theorem push {W σ e a} (h : UniverseUnder W σ e) : UniverseUnder W (σ.push a) e := h

theorem agree {W σ σ' e} (h : UniverseUnder W σ e) (same : σ.subst = σ'.subst) :
    UniverseUnder W σ' e := by
  intro level leaf left right
  change level (σ'.subst left) = level (σ'.subst right)
  rw [← same]
  exact h level leaf left right

theorem sort_inv {W σ e j u} (h : UniverseUnder W σ e) (hn : W.node e = some (.Sort j))
    (hl : W.level j = some u) : (u.under σ).Constant := h u (.sort hn hl)

theorem const_inv {W σ e n us ls} (h : UniverseUnder W σ e) (hn : W.node e = some (.Const n us))
    (hl : W.args us = some ls) : ∀ u ∈ ls, (u.under σ).Constant :=
  fun u member => h u (.constant hn hl member)

theorem app_inv {W σ e f a} (h : UniverseUnder W σ e) (hn : W.node e = some (.App f a)) :
    UniverseUnder W σ f ∧ UniverseUnder W σ a :=
  ⟨h.sub (fun _ => .appFunction hn), h.sub (fun _ => .appArgument hn)⟩

theorem lam_inv {W σ e d b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Lam d b)) :
    UniverseUnder W σ d ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .lamDomain hn), h.sub (fun _ => .lamBody hn)⟩

theorem pi_inv {W σ e d b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Pi d b)) :
    UniverseUnder W σ d ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .piDomain hn), h.sub (fun _ => .piBody hn)⟩

theorem let_inv {W σ e t v b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Let t v b)) :
    UniverseUnder W σ t ∧ UniverseUnder W σ v ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .letType hn), h.sub (fun _ => .letValue hn), h.sub (fun _ => .letBody hn)⟩

theorem proj_inv {W σ e n i s} (h : UniverseUnder W σ e) (hn : W.node e = some (.Proj n i s)) :
    UniverseUnder W σ s := h.sub (fun _ => .projection hn)

end UniverseUnder

/-- Installed syntax has no term-level locals, and each explicit universe leaf depends only on its declaration's formal parameters. The support is a syntax certificate, independent of rerunning inference after instantiation. -/
def UniverseTemplateSupport (W : World) (parameters : List ConLeche.Name) (term : U32) : Prop :=
  TermScoped W 0 term ∧ ∀ level, UniverseLeaf W term level →
    ∀ left right : Assign, (∀ parameter ∈ parameters, left parameter = right parameter) →
      level left = level right

/-- Universe and local support for the declaration syntax consumed by type materialization, delta unfolding and installed iota rules. Rule support belongs to the actual checked RHS that is installed. -/
structure DeclarationUniverseSupport (W : World) : Prop where
  types : ∀ handle declaration, W.decl handle = some declaration →
    UniverseTemplateSupport W declaration.params declaration.ty
  definitions : ∀ handle declaration value hints, W.decl handle = some declaration →
    declaration.kind = .Definition value hints → declaration.Safe →
    UniverseTemplateSupport W declaration.params value
  rules : ∀ handle declaration np ni nm minors rules k parent rule,
    W.decl handle = some declaration →
    declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
    UniverseTemplateSupport W declaration.params rule.rhs

/-- Universe leaves depend only on the syntax nodes and level readings. -/
theorem UniverseLeaf.congr {W W' term level} (nodes : W'.node = W.node)
    (levels : W'.level = W.level) (leaf : UniverseLeaf W term level) : UniverseLeaf W' term level := by
  induction leaf
  all_goals apply_case_rule UniverseLeaf
  all_goals first
    | assumption
    | (rw [nodes]; assumption)
    | (rw [levels]; assumption)
    | (simpa only [World.args, levels] using ‹W.args _ = some _›)

/-- Template support depends only on the syntax nodes and level readings. -/
theorem UniverseTemplateSupport.congr {W W' parameters term} (support : UniverseTemplateSupport W parameters term)
    (nodes : W'.node = W.node) (levels : W'.level = W.level) : UniverseTemplateSupport W' parameters term := by
  have freeBack : ∀ {term i}, FreeIn W' term i → FreeIn W term i := by
    intro term i free
    induction free with
    | here node => exact .here (by rwa [nodes] at node)
    | sub node child free ih => exact .sub (by rwa [nodes] at node) child ih
  exact ⟨fun i free => support.1 i (freeBack free), fun level leaf => support.2 level (leaf.congr nodes.symm levels.symm)⟩

/-- Declaration support is unchanged by world fields outside syntax, universes and declarations. -/
theorem DeclarationUniverseSupport.congr {W W'} (support : DeclarationUniverseSupport W)
    (nodes : W'.node = W.node) (levels : W'.level = W.level) (declarations : W'.decl = W.decl) :
    DeclarationUniverseSupport W' := by
  constructor
  · intro n d found
    exact (support.types n d (by rwa [declarations] at found)).congr nodes levels
  · intro n d value hints found kind safe
    exact (support.definitions n d value hints (by rwa [declarations] at found) kind safe).congr nodes levels
  · intro n d np ni nm minors rules k parent rule found kind member
    exact (support.rules n d np ni nm minors rules k parent rule
      (by rwa [declarations] at found) kind member).congr nodes levels

end Kernel.Proof.Nbe
