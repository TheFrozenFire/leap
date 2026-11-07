import Proof.Terms.StoreInvariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective ParamsRead)

namespace Kernel.Proof.Terms

/-- Stores reached from initialization by successful operations with readable operands. Imported compounds may be appended with exact metadata; universe storage may grow by a well-formed extension. Rewind returns to an earlier committed prefix. No cache-soundness or canonical-target premise occurs in these transitions. -/
inductive StoreReachable (env : env.Environment) (locals : U32 → Option ConLeche.Expr) : term.Terms → Prop
  | initial {t} : term.Terms.new = ok t → StoreReachable env locals t
  | node {t t' node x result} : StoreReachable env locals t → NodeReads t env locals node x →
      term.Terms.node t node = ok (result, t') → StoreReachable env locals t'
  | import_node {t t' node x result} : StoreReachable env locals t → NodeReads t env locals node x →
      term.Terms.import_node t node = ok (result, t') → StoreReachable env locals t'
  | append {t node x metadata result next} : StoreReachable env locals t → NodeReads t env locals node x →
      (∀ var, node ≠ expr_ast.Node.Free var) → Earlier node (arenaData t.scope.nodes).length → MetaReads metadata x →
      scope_backend.Storage.append t.scope node metadata = ok (result, next) → StoreReachable env locals {t with scope := next}
  | shift {t amount e depth out x} : StoreReachable env locals t → ExprReads t env locals e x →
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e depth amount = ok out →
      StoreReachable env locals {t with scope := out.2}
  | subst {t e x value v depth out} : StoreReachable env locals t → ExprReads t env locals e x → ExprReads t env locals value v →
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e value depth = ok out →
      StoreReachable env locals {t with scope := out.2}
  | set_arguments {t values xs next} : StoreReachable env locals t →
      List.Forall₂ (ExprReads t env locals) values.val xs → scope_backend.Storage.set_arguments t.scope values = ok next →
      StoreReachable env locals {t with scope := next}
  | block {t e x depth out xs} : StoreReachable env locals t → ExprReads t env locals e x →
      List.Forall₂ (ExprReads t env locals) t.scope.values.val xs →
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e depth = ok out →
      StoreReachable env locals {t with scope := out.2}
  | many {t e x values xs out} : StoreReachable env locals t → ExprReads t env locals e x →
      List.Forall₂ (ExprReads t env locals) values.val xs → scope_backend.Storage.many t.scope e values = ok out →
      StoreReachable env locals {t with scope := out.2}
  | close {t e x target ty depth out} {var : U32} : StoreReachable env locals t → ExprReads t env locals e x →
      ExprReads t env locals target (.fvar var.val ty) →
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e target depth = ok out →
      StoreReachable env locals {t with scope := out.2}
  | subst_at {t t' e x value v depth result} : StoreReachable env locals t → ExprReads t env locals e x → ExprReads t env locals value v →
      term.Terms.subst_at t e value depth = ok (result, t') → StoreReachable env locals t'
  | subst_many {t t' e x values xs result} : StoreReachable env locals t → ExprReads t env locals e x →
      List.Forall₂ (ExprReads t env locals) values.val xs → term.Terms.subst_many t e values = ok (result, t') → StoreReachable env locals t'
  | abstract_free {t t' e x var ty depth result} : StoreReachable env locals t → locals var = some ty → ExprReads t env locals e x →
      term.Terms.abstract_free t e var depth = ok (result, t') → StoreReachable env locals t'
  | abstract_range {t t' e x lo hi result} : StoreReachable env locals t → ExprReads t env locals e x →
      term.Terms.abstract_range t e lo hi = ok (result, t') → StoreReachable env locals t'
  | instantiate_levels {t t' e x ps us ks vs result} : StoreReachable env locals t → ExprReads t env locals e x → x.hasFvar = false →
      ParamsRead env.name_keys ps.val ks → List.Forall₂ (LevelReads env.name_keys t.u.levels) us.val vs →
      term.Terms.instantiate_levels t e ps us = ok (result, t') → StoreReachable env locals t'
  | apps {t t' f F args xs result} : StoreReachable env locals t → ExprReads t env locals f F →
      List.Forall₂ (ExprReads t env locals) args.val xs → term.Terms.apps t f args = ok (result, t') → StoreReachable env locals t'
  | levels {t u'} : StoreReachable env locals t → Kernel.Proof.Levels.UniversesWF env.name_keys u' →
      ArenaExtends t.u.levels u'.levels → StoreReachable env locals {t with u := u'}
  | reserve {t t' n} : StoreReachable env locals t → term.Terms.reserve t n = ok t' → StoreReachable env locals t'
  | freeze {t t'} : StoreReachable env locals t → term.Terms.freeze t = ok t' → StoreReachable env locals t'
  | fork {t t'} : StoreReachable env locals t → term.Terms.fork t = ok t' → StoreReachable env locals t'
  | rewind {committed scratch result nodes levels} : StoreReachable env locals committed → StoreReachable env locals scratch →
      ArenaExtends committed.scope.nodes scratch.scope.nodes → ArenaExtends committed.scope.meta scratch.scope.meta →
      ArenaExtends committed.u.levels scratch.u.levels → term.Terms.checkpoint committed = ok (nodes, levels) →
      term.Terms.rewind scratch (nodes, levels) = ok result → StoreReachable env locals result

/-- Every reachable state has sound persistent caches and canonical free-local targets. -/
theorem StoreReachable.invariant {env locals t} (hi : NamesInjective env.name_keys)
    (hr : StoreReachable env locals t) : StoreInvariant t env locals := by
  induction hr with
  | initial h => exact store_default h
  | node _ reads call ih => exact ih.node hi reads call
  | import_node _ reads call ih => exact ih.import_node hi reads call
  | append _ reads free earlier metadata call ih => exact ih.append reads free earlier metadata call
  | shift _ reads call ih => exact ih.shift reads call
  | subst _ reads value call ih => exact ih.subst reads value call
  | set_arguments _ args call ih => exact ih.set_arguments args call
  | block _ reads args call ih => exact ih.block reads args call
  | many _ reads args call ih => exact ih.many reads args call
  | close _ reads target call ih => exact ih.close reads target call
  | subst_at _ reads value call ih => exact ih.subst_at reads value call
  | subst_many _ reads args call ih => exact ih.subst_many reads args call
  | abstract_free _ localRead reads call ih => exact ih.abstract_free hi localRead reads call
  | abstract_range _ reads call ih => exact ih.abstract_range hi reads call
  | instantiate_levels _ reads free params args call ih => exact ih.instantiate_levels hi reads free params args call
  | apps _ reads args call ih => exact ih.apps hi reads args call
  | levels _ universes extension ih => exact ih.levels universes extension
  | reserve _ call ih => exact ih.reserve call
  | freeze _ call ih => exact ih.freeze call
  | fork _ call ih => exact ih.fork call
  | rewind _ _ nodes metadata levels checkpoint call ih ih' => exact ih.rewind ih' nodes metadata levels checkpoint call

/-- Reachability supplies the cache soundness required by every scope traversal. -/
theorem StoreReachable.scope_caches {env locals t} (hi : NamesInjective env.name_keys)
    (hr : StoreReachable env locals t) : ScopeCachesWF t env locals := (hr.invariant hi).scopes

/-- Reachability supplies the unique target required by handle-based local abstraction. -/
theorem StoreReachable.free_target {env locals t target ty} {var : U32}
    (hi : NamesInjective env.name_keys) (hr : StoreReachable env locals t)
    (ht : ExprReads t env locals target (.fvar var.val ty)) : FreeTarget t env locals target var ty :=
  (hr.invariant hi).frees.target ht

end Kernel.Proof.Terms
