import Proof.Inductive.RestoreRecursorListRefinement
import Proof.Inductive.LocalRenamingSupport

open Aeneas Aeneas.Std Kernel.Proof.Spec
namespace Kernel.Proof.Inductive
open ConLeche (Expr)

/-- The reachable free-variable leaves belong to these local names. Annotations of free leaves are not traversed: binder closure removes the whole leaf. -/
def FreeSupport (allowed : List Nat) : Expr → Prop
  | .fvar index _ => index ∈ allowed
  | .app a b | .lam a b | .forallE a b => FreeSupport allowed a ∧ FreeSupport allowed b
  | .letE a v b => FreeSupport allowed a ∧ FreeSupport allowed v ∧ FreeSupport allowed b
  | .proj _ _ a => FreeSupport allowed a
  | _ => True

/-- A dependent telescope's domains use exactly its preceding names and the ambient support. -/
def TelescopeSupport (allowed : List Nat) : List Local → Prop
  | [] => True
  | binder :: rest => FreeSupport allowed binder.type ∧ TelescopeSupport (allowed ++ [binder.id]) rest

/-- Supporting annotations as well as leaves implies the support needed for binder closure. -/
theorem LocalSupport.freeSupport {allowed expr} (supported : LocalSupport allowed expr) : FreeSupport allowed expr := by
  induction expr <;> simp_all [LocalSupport, FreeSupport]

/-- Empty free support is equivalent to the absence of reachable free nodes. -/
theorem freeSupport_nil (expr : Expr) : FreeSupport [] expr ↔ expr.hasFvar = false := by
  induction expr <;> simp_all [FreeSupport, Expr.hasFvar, Bool.or_eq_false_iff, and_assoc]

/-- Enlarging the allowed free-name set preserves support. -/
theorem FreeSupport.mono {allowed larger expr} (supported : FreeSupport allowed expr)
    (subset : ∀ index ∈ allowed, index ∈ larger) : FreeSupport larger expr := by
  induction expr <;> simp_all [FreeSupport]

/-- Lifting loose bound indices preserves free-name support. -/
theorem FreeSupport.lift {allowed expr} (supported : FreeSupport allowed expr) (amount depth : Nat) :
    FreeSupport allowed (expr.liftLooseBVars amount depth) := by
  induction expr generalizing depth <;> simp_all [FreeSupport, Expr.liftLooseBVars]
  split <;> trivial

/-- Capture-avoiding binder instantiation introduces only free names from the replacement. -/
theorem FreeSupport.instantiate {allowed expr value} (supported : FreeSupport allowed expr)
    (replacement : FreeSupport allowed value) (depth : Nat) :
    FreeSupport allowed (expr.instantiate1Lift value depth) := by
  induction expr generalizing depth <;> simp_all [FreeSupport, Expr.instantiate1Lift]
  split
  · exact replacement.lift _ _
  · split <;> trivial

/-- Abstracting one allowed local removes its free-variable leaves. -/
theorem FreeSupport.abstract {allowed expr index} (supported : FreeSupport (allowed ++ [index]) expr)
    (depth : Nat) : FreeSupport allowed (expr.abstract1 index depth) := by
  induction expr generalizing depth <;> simp_all [FreeSupport, Expr.abstract1]
  split
  · trivial
  · simpa [FreeSupport, *] using supported

/-- An iterated application's free names are exactly those of its head and arguments. -/
theorem freeSupport_apps (allowed : List Nat) (head : Expr) (args : List Expr) :
    FreeSupport allowed (apps head args) ↔ FreeSupport allowed head ∧ ∀ arg ∈ args, FreeSupport allowed arg := by
  induction args generalizing head with
  | nil => simp [apps]
  | cons arg args ih =>
    change FreeSupport allowed (apps (.app head arg) args) ↔ _
    rw [ih]
    simp [FreeSupport, and_assoc]

/-- Closing a well-scoped dependent telescope removes all its local leaves, for either Π or λ binders. -/
theorem freeSupport_bind (lambda : Bool) {allowed binders body}
    (telescope : TelescopeSupport allowed binders)
    (supported : FreeSupport (allowed ++ binders.map Local.id) body) :
    FreeSupport allowed (if lambda then bindLambda binders body else bindPi binders body) := by
  induction binders generalizing allowed with
  | nil => simpa only [List.map_nil, List.append_nil, bindLambda, bindPi, List.foldr_nil, ite_self] using supported
  | cons binder rest ih =>
    obtain ⟨domain, tail⟩ := telescope
    have bodySupport : FreeSupport ((allowed ++ [binder.id]) ++ rest.map Local.id) body := by
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using supported
    have inner := (ih tail bodySupport).abstract 0
    cases lambda <;> exact ⟨domain, inner⟩

/-- A saved family instance supported by the global parameters yields a closed family or constructor template after parameter abstraction. -/
theorem Restoration.templates_closed {model : Restoration}
    (telescope : TelescopeSupport [] model.parameters)
    (families : ∀ family ∈ model.families, FreeSupport (model.parameters.map Local.id) family.body)
    {nm template} (found : model.template nm = some template) : FreeSupport [] template := by
  cases familyFind : model.families.find? (fun family => family.auxiliary == nm) with
  | some family =>
    simp only [Restoration.template, familyFind] at found
    cases Option.some.inj found
    exact freeSupport_bind true telescope (families family (List.mem_of_find?_eq_some familyFind))
  | none =>
    cases ctorFind : model.constructors.find? (fun ctor => ctor.auxiliary == nm) with
    | none => simp [Restoration.template, familyFind, ctorFind] at found
    | some ctor =>
      cases containerFind : model.families.find? (fun family => family.auxiliary == ctor.family) with
      | none => simp [Restoration.template, familyFind, ctorFind, containerFind] at found
      | some family =>
        simp [Restoration.template, familyFind, ctorFind, containerFind] at found
        cases found
        have parameters := ((freeSupport_apps _ _ _).mp
          (families family (List.mem_of_find?_eq_some containerFind))).2
        exact freeSupport_bind true telescope ((freeSupport_apps _ (.const ctor.original family.levels) family.parameters).mpr ⟨trivial, parameters⟩)

/-- Opening a syntactic binder prefix preserves a common free-name support. -/
theorem OpenBinders.support {source values result allowed} (opened : OpenBinders source values result)
    (supported : FreeSupport allowed source) (inputs : ∀ value ∈ values, FreeSupport allowed value) :
    FreeSupport allowed result := by
  induction opened with
  | nil => exact supported
  | pi tail ih | lam tail ih =>
    exact ih (supported.2.instantiate (inputs _ (by simp)) 0)
      (fun value member => inputs value (List.mem_cons_of_mem _ member))

/-- Instantiating a restoration template preserves the combined support of the template and its actual arguments. -/
theorem InstantiateLambda.support {source values result allowed} (opened : InstantiateLambda source values result)
    (supported : FreeSupport allowed source) (inputs : ∀ value ∈ values, FreeSupport allowed value) :
    FreeSupport allowed result := by
  induction opened with
  | nil => exact supported
  | cons tail ih =>
    exact ih (supported.2.instantiate (inputs _ (by simp)) 0)
      (fun value member => inputs value (List.mem_cons_of_mem _ member))

/-- Closed restoration templates introduce no free names. The induction follows the actual restoration witness, including every restored argument and template instantiation. -/
theorem Restores.support {model source result} (restored : Restores model source result)
    (templates : ∀ nm template, model.template nm = some template → FreeSupport [] template)
    {allowed} (supported : FreeSupport allowed source) : FreeSupport allowed result := by
  refine Restores.rec
    (motive_1 := fun source result _ => ∀ allowed, FreeSupport allowed source → FreeSupport allowed result)
    (motive_2 := fun sources results _ => ∀ allowed,
      (∀ source ∈ sources, FreeSupport allowed source) → ∀ result ∈ results, FreeSupport allowed result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ restored allowed supported
  · intro old new us xs ys mapping arguments ih allowed support
    exact (freeSupport_apps _ _ _).mpr ⟨trivial, ih _ ((freeSupport_apps _ _ _).mp support).2⟩
  · intro n us template parameters suffix parameters' suffix' body unmapped templateEq count parametersRel suffixRel instantiated ihParams ihSuffix allowed support
    have args := ((freeSupport_apps _ _ _).mp support).2
    have actualParams := ihParams allowed (fun value member => args value (List.mem_append_left _ member))
    have actualSuffix := ihSuffix allowed (fun value member => args value (List.mem_append_right _ member))
    have templateSupport : FreeSupport allowed template := (templates _ _ templateEq).mono (by simp)
    exact (freeSupport_apps _ _ _).mpr ⟨instantiated.support templateSupport actualParams, actualSuffix⟩
  · intros; assumption
  · intros; assumption
  · intros; assumption
  · intros; assumption
  · intro f a f' a' ordinary left right ihLeft ihRight allowed support
    exact ⟨ihLeft _ support.1, ihRight _ support.2⟩
  · intro a b a' b' left right ihLeft ihRight allowed support
    exact ⟨ihLeft _ support.1, ihRight _ support.2⟩
  · intro a b a' b' left right ihLeft ihRight allowed support
    exact ⟨ihLeft _ support.1, ihRight _ support.2⟩
  · intro a v b a' v' b' type value body ihType ihValue ihBody allowed support
    exact ⟨ihType _ support.1, ihValue _ support.2.1, ihBody _ support.2.2⟩
  · intro n i a a' expr ih allowed support
    exact ih allowed support
  · intros; assumption
  · simp
  · intro a b xs ys head tail ihHead ihTail allowed support value member
    rcases List.mem_cons.mp member with rfl | member
    · exact ihHead _ (support _ (by simp))
    · exact ihTail _ (fun value member => support value (List.mem_cons_of_mem _ member)) value member

/-- Opening, restoring and reclosing the global parameters returns a closed expression when the source and templates are closed and the saved telescope is well scoped. -/
theorem RestoresBinders.closed {model source result}
    (restored : RestoresBinders model source result)
    (sourceClosed : source.hasFvar = false)
    (telescope : TelescopeSupport [] model.parameters)
    (templates : ∀ nm template, model.template nm = some template → FreeSupport [] template) :
    result.hasFvar = false := by
  obtain ⟨body, restoredBody, opened, restoration, output⟩ := restored
  have sourceSupport := ((freeSupport_nil source).mpr sourceClosed).mono
    (larger := model.parameters.map Local.id) (by simp)
  have values : ∀ value ∈ arguments model.parameters, FreeSupport (model.parameters.map Local.id) value := by
    intro value member
    change value ∈ model.parameters.map Local.expr at member
    obtain ⟨binder, binderMember, rfl⟩ := List.mem_map.mp member
    change binder.id ∈ model.parameters.map Local.id
    exact List.mem_map.mpr ⟨binder, binderMember, rfl⟩
  have bodySupport := opened.support sourceSupport values
  have restoredSupport := restoration.support templates bodySupport
  have closed := freeSupport_bind (match source with | .lam _ _ => true | _ => false)
    telescope (by simpa only [List.nil_append] using restoredSupport)
  apply (freeSupport_nil result).mp
  rw [output]
  cases source <;> exact closed

end Kernel.Proof.Inductive
