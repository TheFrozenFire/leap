import Proof.Inductive.AppendTermInvariant
import Proof.Terms.NameExtension
import Proof.Nbe.Bodies
import Proof.Nbe.NodeCongr
import Proof.Inductive.ConstructorRestart

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- A declaration-only environment change leaves every store component read by
value, environment and spine representations unchanged. -/
theorem storeExtends_withEnvironment {R : Rd} {environment}
    (names : ArenaExtends R.environment.name_keys environment.name_keys) :
    StoreExtends R {R with environment := environment} :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, names⟩

set_option linter.unusedSimpArgs false in
/-- Cache representations depend on the environment only through structural
names. Changing its declaration map retains every representation and the same
world-relative cache evidence. -/
theorem cache_withEnvironment {W G R environment}
    (cache : CacheOK W G R) (names : environment.name_keys = R.environment.name_keys) :
    CacheOK W G {R with environment := environment} := by
  have forward := storeExtends_withEnvironment (R := R) (environment := environment)
    (by rw [names]; exact .refl _)
  have backward := storeExtends_withEnvironment
    (R := {R with environment := environment}) (environment := R.environment)
    (by dsimp only; rw [names]; exact .refl _)
  have reading : ∀ k h a, Reads {R with environment := environment} k h a = Reads R k h a := by
    intro k h a
    exact propext ⟨fun read => read.mono backward, fun read => read.mono forward⟩
  have levelRead : Rd.LvlReads {R with environment := environment} = R.LvlReads := rfl
  have listRead : Rd.LvlsReads {R with environment := environment} = R.LvlsReads := rfl
  have substRead : Rd.SubstReads {R with environment := environment} = R.SubstReads := rfl
  have slotRead : Rd.slotVal {R with environment := environment} = R.slotVal := rfl
  have envRead : Rd.envAt {R with environment := environment} = R.envAt := rfl
  exact {
    types := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.types
    infer := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.infer
    eval := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.eval
    domains := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.domains
    whnf := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.whnf
    red := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.red
    equal := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.equal
    checked := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.checked
    props := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.props
    constTypes := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.constTypes
    unfolded := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.unfolded
    rules := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.rules
    native := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.native
    signatures := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.signatures
    consts := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.consts
    literals := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.literals
    constInfer := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.constInfer
    stringTypes := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.stringTypes
    levelEqs := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.levelEqs
    scopes := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.scopes
    sorts := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.sorts
    natIds := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.natIds
    vars := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.vars
    heads := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.heads
    apps := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.apps
    projApps := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.projApps
    extended := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.extended
    frameIds := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.frameIds
    pruned := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.pruned
    substIds := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.substIds
    substLevels := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.substLevels
    substLists := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.substLists
    imported := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.imported
    constLists := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.constLists
    listIds := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.listIds
    localIds := by simpa only [ReadsVal, EnvRep, reading, levelRead, listRead, substRead, slotRead, envRead] using cache.localIds }

/-- Installing declarations preserves the complete checker invariant when the
new structural world extends the old judgments and retains its syntax and
structural names. Store identities, scope issuance and local contexts are
unchanged; cached derivations replay into the new declaration world. -/
theorem inv_withEnvironment {W target G frame names engine environment}
    (invariant : Inv W G frame names engine)
    (extension : WorldExtends W target)
    (nodes : target.node = W.node)
    (nameKeys : environment.name_keys = engine.env.name_keys)
    (matching : StructuralWorldMatches target names {engine with env := environment}) :
    Inv target G frame names {engine with env := environment} := by
  have forward := storeExtends_withEnvironment (R := Rd.ofEngine names engine)
    (environment := environment) (by rw [nameKeys]; exact .refl _)
  have closed := inv_closed invariant
  have handles := invariant.handles.congr nodes
  have scopes := invariant.termScopes.congr nodes
  refine ⟨?_, invariant.current, invariant.scope, matching, ?_,
    cache_withEnvironment (invariant.cache.replay extension closed) nameKeys,
    ⟨handles.slots, handles.envs, handles.spines, handles.root, handles.empty,
      handles.localHeads, handles.unused, handles.substRoots⟩,
    ⟨scopes.declarations, scopes.closures, scopes.localHeads⟩,
    (invariant.prefixes.congr nodes).transfer forward rfl rfl, ?_,
    invariant.termRoots.congr nodes rfl rfl rfl, invariant.clearable,
    (invariant.memoPrefixes.congr nodes).of_eq forward rfl rfl rfl rfl,
    invariant.localFresh⟩
  · refine ⟨invariant.frame.depth, invariant.frame.scope,
      invariant.frame.params.imp (fun _ _ read => forward.cname read),
      invariant.frame.context, ?_, invariant.frame.rigidFree, ?_,
      invariant.frame.termLocals, invariant.frame.recorded⟩
    · intro i declaration present
      obtain ⟨info, term, entry, stored, index, value, reading, evaluation⟩ :=
        invariant.frame.locals i declaration present
      exact ⟨info, term, entry, stored, index, value, reading.mono forward,
        extension.derives closed evaluation⟩
    · intro i ty value handle present
      obtain ⟨declaration, entry, reading⟩ := invariant.frame.created i ty value handle present
      exact ⟨declaration, entry, reading.mono forward⟩
  · exact ⟨invariant.store.extended,
      fun v n l c sp raw => extension.classFits (invariant.store.classes v n l c sp raw),
      invariant.store.emptySpine, invariant.store.rootEnv.mono forward,
      invariant.store.emptyLevels, invariant.store.spines, invariant.store.universes,
      fun v e raw => by
        obtain ⟨text, stored⟩ := invariant.store.strings v e raw
        exact ⟨text, extension.node e _ stored⟩,
      invariant.store.bounds, invariant.store.frameStorage⟩
  · obtain ⟨assignment, wellformed, frozen, metadata, stored, bound⟩ := invariant.termStore
    exact ⟨assignment, wellformed.names_mono (by rw [nameKeys]; exact .refl _),
      frozen, metadata, by simpa only [nodes] using stored, bound⟩

/-- Declaration installation preserves the readable constructor telescope and
whole term-store invariant alongside the evaluator invariant. -/
def ConstructorState.withEnvironment {names before environment target}
    (state : ConstructorState names before)
    (extension : WorldExtends state.world target)
    (nodes : target.node = state.world.node)
    (nameKeys : environment.name_keys = before.en.env.name_keys)
    (matching : StructuralWorldMatches target names {before.en with env := environment}) :
    ConstructorState names {en := {before.en with env := environment}} where
  world := target
  ghost := state.ghost
  frame := state.frame
  context := state.context
  ambient := state.ambient
  invariant := inv_withEnvironment state.invariant extension nodes nameKeys matching
  store := state.store.names_mono (by rw [nameKeys]; exact .refl _)
  telescope := localContextReads_mono state.telescope
    ⟨.refl _, .refl _, by rw [nameKeys]; exact .refl _⟩

/-- Checker creation after declaration installation and restoration of the saved
raw locals preserves the full state and every issuance bound. Its only new
world evidence is the structural match for the installed declaration map and
transport of the source judgments into that world. -/
theorem constructorState_restart_withEnvironment
    {names before environment target params checker parameters}
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (extension : WorldExtends state.world target)
    (nodes : target.node = state.world.node)
    (nameKeys : environment.name_keys = before.en.env.name_keys)
    (matching : StructuralWorldMatches target names {before.en with env := environment})
    (known : nbe.Known.new environment = ok target.known)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters)
    (created : check.Checker.new before.en.t environment before.en.s params = ok checker) :
    ∃ result : ConstructorState names {en := {checker.en with locals := before.en.locals}},
      result.world = target ∧ result.context = state.context ∧
      result.ghost = issueCheckerScope state.ghost checker.en.scope.val parameters ∧
      result.frame = {checkerInitialFrame checker.en parameters with termLocals := before.en.locals.val} ∧
      CheckerPhaseBounds result.ghost checker.en.s := by
  exact constructorState_restart (state.withEnvironment extension nodes nameKeys matching)
    bounds.contexts bounds.catalog bounds.scopes known universes created

end Kernel.Proof.Inductive
