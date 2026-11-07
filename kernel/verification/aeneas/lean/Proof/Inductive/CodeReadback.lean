import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- A read-back phase may append expression nodes and term-universe levels. Declaration lookup, known constants and the native gate retain exactly their meanings. -/
structure TermsWorldExtends (before after : World) (source target : term.Terms)
    (environment : env.Environment) : Prop extends WorldExtends before after where
  declarations : after.decl = before.decl
  authorization : after.authorized = before.authorized
  newNodes : ∀ id node, after.node id = some node → before.node id = some node ∨
    (arenaData source.scope.nodes).length ≤ id.val ∧ (arenaData target.scope.nodes)[id.val]? = some node
  newLevels : ∀ id value, after.level id = some value → before.level id = some value ∨
    (arenaData source.u.levels).length ≤ id.val ∧ ∃ level,
      LevelReads environment.name_keys target.u.levels id level ∧ value = fun φ => level.eval φ

/-- Read-back retains the declaration environment and appends only to the occupied expression and term-universe arenas. -/
structure ReadbackStorage (before after : nbe.Engine) : Prop where
  environment : after.env = before.env
  nodes : arenaData before.t.scope.nodes <+: arenaData after.t.scope.nodes
  levels : arenaData before.t.u.levels <+: arenaData after.t.u.levels
  locals : after.locals = before.locals

mutual

/-- The mathematical read-back of an evaluator code. Binder bodies are obtained by application or instantiation at the next rigid level; universes retain their value at every assignment. This relation contains no execution of `quote`. -/
inductive CodeReadback (W : World) (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Ctx → CVal → ConLeche.Expr → Prop
  | neutral {Δ head spine h result} : HeadReadback W t environment locals Δ head h →
      SpineReadback W t environment locals Δ h spine result →
      CodeReadback W t environment locals Δ (.neutral head spine) result
  | sort {Δ u level} : (∀ φ, ConLeche.Level.eval φ level = u φ) →
      CodeReadback W t environment locals Δ (.sort u) (.sort level)
  | nat {Δ n} : CodeReadback W t environment locals Δ (.nat n) (.lit (.natVal n))
  | str {Δ id expr} : ExprReads t environment locals id expr →
      CodeReadback W t environment locals Δ (.str id) expr
  | lam {Δ dom captured body domain result A B} :
      Derives W Δ (.dom (.lam dom captured body) domain) →
      CodeReadback W t environment locals Δ domain A →
      Derives W {Δ with depth := Δ.depth + 1}
        (.apply (.lam dom captured body) (CVal.rigidVar Δ.depth domain) result) →
      CodeReadback W t environment locals {Δ with depth := Δ.depth + 1} result B →
      CodeReadback W t environment locals Δ (.lam dom captured body) (.lam A B)
  | pi {Δ dom captured body domain result A B} :
      Derives W Δ (.dom (.pi dom captured body) domain) →
      CodeReadback W t environment locals Δ domain A →
      InstD W {Δ with depth := Δ.depth + 1}
        (.pi dom captured body) (CVal.rigidVar Δ.depth domain) result →
      CodeReadback W t environment locals {Δ with depth := Δ.depth + 1} result B →
      CodeReadback W t environment locals Δ (.pi dom captured body) (.forallE A B)
  | lamType {Δ dom captured body domain result A B} :
      Derives W Δ (.dom (.lamType dom captured body) domain) →
      CodeReadback W t environment locals Δ domain A →
      InstD W {Δ with depth := Δ.depth + 1}
        (.lamType dom captured body) (CVal.rigidVar Δ.depth domain) result →
      CodeReadback W t environment locals {Δ with depth := Δ.depth + 1} result B →
      CodeReadback W t environment locals Δ (.lamType dom captured body) (.forallE A B)

/-- Neutral heads read rigid levels as de Bruijn indices, explicit locals through their original type assignment, and constants through structural names. -/
inductive HeadReadback (W : World) (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Ctx → CHead → ConLeche.Expr → Prop
  | rigid {Δ level ty} : level < Δ.depth →
      HeadReadback W t environment locals Δ (.rigid level ty) (.bvar (Δ.depth - 1 - level))
  | local {Δ id index ty value raw type} : raw.val = index → locals raw = some type →
      HeadReadback W t environment locals Δ (.loc id index ty value) (.fvar index type)
  | constant {Δ n us cls cname levels} : CNameReads environment n cname →
      List.Forall₂ (fun u level => ∀ φ, ConLeche.Level.eval φ level = u φ) us levels →
      HeadReadback W t environment locals Δ (.const n us cls) (.const cname levels)

/-- A neutral spine reifies applications and projections in their recorded elimination order. -/
inductive SpineReadback (W : World) (t : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Ctx → ConLeche.Expr → List CElim → ConLeche.Expr → Prop
  | nil {Δ head} : SpineReadback W t environment locals Δ head [] head
  | app {Δ head arg args A result} : CodeReadback W t environment locals Δ arg A →
      SpineReadback W t environment locals Δ (.app head A) args result →
      SpineReadback W t environment locals Δ head (.app arg :: args) result
  | proj {Δ head n index args cname result} : CNameReads environment n cname →
      SpineReadback W t environment locals Δ (.proj cname index head) args result →
      SpineReadback W t environment locals Δ head (.proj n index :: args) result

end

end Kernel.Proof.Inductive
