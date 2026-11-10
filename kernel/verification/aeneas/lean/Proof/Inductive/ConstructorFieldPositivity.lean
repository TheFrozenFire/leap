import Proof.Inductive.PositiveIndependence
import Proof.Inductive.ConstructorBindState
import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.CheckedConstructorFields
import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! # Field positivity along the constructor telescope

The executable constructor telescope opens each binder by substituting the
returned parameter and field handles, and checks each field's positivity
against the fields already classified recursive. Every field position of the
returned telescope carries an `IndependentPositive` derivation over the
parameters and the earlier fields, avoiding the earlier recursive fields, with
the actual recursive flag. -/

theorem LocalSupport.liftLooseBVars {allowed : List Nat} :
    ∀ (e : ConLeche.Expr) (amount cutoff : Nat), LocalSupport allowed e →
      LocalSupport allowed (e.liftLooseBVars amount cutoff) := by
  intro e
  induction e <;> intro amount cutoff support <;>
    simp_all [ConLeche.Expr.liftLooseBVars, LocalSupport]
  split <;> trivial

theorem LocalSupport.instantiateMany {allowed : List Nat} {values : List ConLeche.Expr}
    (supported : ∀ value ∈ values, LocalSupport allowed value) :
    ∀ (e : ConLeche.Expr) (depth : Nat), LocalSupport allowed e →
      LocalSupport allowed (Terms.instantiateMany values depth e) := by
  intro e
  induction e <;> intro depth support <;> simp_all [Terms.instantiateMany, LocalSupport]
  repeat' split
  all_goals first | trivial | exact LocalSupport.liftLooseBVars _ _ _ (supported _ (List.getElem_mem _))

/-- The fields classified recursive, in telescope order. -/
def recursiveFieldLocals (fields : List Local) (kinds : List Bool) : List Local :=
  (fields.zip kinds).filterMap fun (field, recursive) => if recursive then some field else none

theorem recursiveLocals_eq (fields : List Local) (kinds : List Bool) :
    recursiveLocals fields kinds = (recursiveFieldLocals fields kinds).map Local.id := by
  unfold recursiveLocals recursiveFieldLocals
  rw [List.map_filterMap]
  congr 1
  funext entry
  obtain ⟨field, recursive⟩ := entry
  cases recursive <;> rfl

theorem recursiveFieldLocals_snoc {fields : List Local} {kinds : List Bool} (lengths : fields.length = kinds.length)
    (field : Local) (recursive : Bool) :
    recursiveFieldLocals (fields ++ [field]) (kinds ++ [recursive]) =
      recursiveFieldLocals fields kinds ++ (if recursive then [field] else []) := by
  unfold recursiveFieldLocals
  rw [List.zip_append lengths, List.filterMap_append]
  cases recursive <;> simp

theorem recursiveLocals_append_kinds {fields : List Local} {kinds extra : List Bool}
    (bound : fields.length ≤ kinds.length) :
    recursiveLocals fields (kinds ++ extra) = recursiveLocals fields kinds := by
  unfold recursiveLocals
  congr 1
  induction fields generalizing kinds with
  | nil => simp
  | cons field fields ih =>
    cases kinds with
    | nil => simp at bound
    | cons kind kinds =>
      simp only [List.cons_append, List.zip_cons_cons]
      rw [ih (by simp at bound; omega)]

/-- Every field of the active telescope after the parameters is independently positive over the parameters and the earlier fields, avoiding the earlier recursive fields, with its recorded recursive flag. -/
def FieldsPositive (J : Checking) (names : List ConLeche.Name) (nindices : ConLeche.Name → Nat)
    (levels : List ConLeche.Level) (paramLocals : List Local) (np : Nat) (active : List Local)
    (kinds : List Bool) : Prop :=
  ∀ j field, (active.drop np)[j]? = some field →
    IndependentPositive J names nindices levels (arguments paramLocals)
      (recursiveLocals ((active.drop np).take j) kinds) (active.take (np + j)) field.type (kinds.getD j false)

/-- The returned handles of a constructor telescope read as its value-free active locals, each typed over the earlier ones, beginning with the supplied parameter locals. -/
structure ActiveTelescope {names checker} (state : ConstructorState names checker) (paramLocals : List Local)
    (np : Nat) (values : List U32) (active : List Local) : Prop where
  reads : List.Forall₂ (fun handle x => ExprReads checker.en.t checker.en.env (localTypes state.context) handle x.expr)
    values active
  entries : ∀ x ∈ active, state.context[x.id]? = some ⟨x.type, none⟩
  supported : ∀ k x, active[k]? = some x → LocalSupport ((active.take k).map Local.id) x.type
  parameters : ∀ k x, k < np → active[k]? = some x → paramLocals[k]? = some x

private theorem context_entry_prefix {context context' : List Spec.LocalDecl} (extension : context <+: context')
    {i : Nat} {d} (entry : context[i]? = some d) : context'[i]? = some d := by
  obtain ⟨suffix, rfl⟩ := extension
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1]
  exact entry

theorem ActiveTelescope.extend {names before after paramLocals np values active}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (telescope : ActiveTelescope source paramLocals np values active)
    (extension : ConstructorStateExtension source target) :
    ActiveTelescope target paramLocals np values active :=
  ⟨telescope.reads.imp fun _ _ reading => extension.expr reading,
    fun x member => context_entry_prefix extension.context (telescope.entries x member),
    telescope.supported, telescope.parameters⟩

/-- The opened locals of an active telescope, as its returned handles. -/
theorem ActiveTelescope.opened {names checker paramLocals np values active} {state : ConstructorState names checker}
    (telescope : ActiveTelescope state paramLocals np values active) : List.Forall₂ (OpenedLocal state) values active := by
  have entries := telescope.entries
  have reads := telescope.reads
  clear telescope
  induction reads with
  | nil => exact .nil
  | cons reading _ ih =>
    exact .cons ⟨reading, entries _ (List.mem_cons_self ..)⟩
      (ih fun x member => entries x (List.mem_cons_of_mem _ member))

/-- Accepted constructor callbacks keep the parameter count, parameter handles, formers and levels, append the returned handle to the opened locals, and a parameter position keeps the recursive fields. -/
theorem constructor_callback_closure_fields {np params opened result inds levels recursiveFields sourceNames flag
    shapes before count domain handle after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    closure.1 = np ∧ closure.2.1 = params ∧ closure.2.2.1.val = opened.val ++ [handle] ∧
      closure.2.2.2.2.1 = inds ∧ closure.2.2.2.2.2.1 = levels ∧
      (count.val < np.val → closure.2.2.2.2.2.2.1 = recursiveFields) := by
  obtain ⟨opened', recursive', flag', shapes', same, openedEq, parameter⟩ := constructor_callback_closure call
  subst same
  exact ⟨rfl, rfl, openedEq, rfl, rfl, fun below => (parameter below).1⟩

/-- A callback at a parameter position returns the supplied parameter handle. -/
theorem constructor_callback_parameter {np params opened result inds levels recursiveFields sourceNames flag shapes
    before count domain handle after closure back back1 back2 back3} (below : count.val < np.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    params.val[count.val]? = some handle := by
  obtain ⟨_, _, selected, _, _⟩ := constructor_callback_parameter_calls below call
  unfold Slice.index_usize at selected
  split at selected
  · simp at selected
  · rename_i found
    cases Result.ok_injective selected
    simpa using found

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {k : Nat} {x : α}, xs[k]? = some x →
      ∃ y, ys[k]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hxy _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hxy⟩
  | _, _, .cons _ rest, _ + 1, _, h => by
    simpa using forall₂_getElem? rest (by simpa using h)

private theorem take_snoc_of_le {α} {xs : List α} {x : α} {k : Nat} (bound : k ≤ xs.length) :
    (xs ++ [x]).take k = xs.take k := List.take_append_of_le_length bound

/-- The constructor telescope loop extends the active telescope by the returned parameters and fields and records each field's independent positivity at its actual recursive flag. -/
theorem constructor_telescope_loop_positive (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) {environment : env.Environment} {parameters : List ConLeche.Name}
    {nindices : ConLeche.Name → Nat} {memberNames : List ConLeche.Name} {levelValues : List ConLeche.Level}
    (paramLocals : List Local) (injective : Levels.NamesInjective environment.name_keys) :
    ∀ back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 source,
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 before next values body =
        ok (.Ok (out, rest), after, closure, final, final1, final2, final3) →
      ∀ (state : ConstructorState names before) (active : List Local) (kinds : List Bool),
        before.en.env = environment → state.frame.params = parameters → state.frame.depth = 0 →
        FormersRead environment nindices next.2.2.2.2.1 memberNames →
        List.Forall₂ (LevelReads environment.name_keys before.en.t.u.levels) next.2.2.2.2.2.1.val levelValues →
        next.2.2.1.val = values.val →
        List.Forall₂ (fun handle x => ExprReads before.en.t before.en.env (localTypes state.context) handle x.expr)
          next.2.1.val paramLocals →
        (∀ k x, paramLocals[k]? = some x → LocalSupport ((paramLocals.take k).map Local.id) x.type ∧
          state.context[x.id]? = some ⟨x.type, none⟩) →
        ExprReads before.en.t before.en.env (localTypes state.context) body source → LocalSupport [] source →
        ActiveTelescope state paramLocals next.1.val values.val active →
        kinds.length = active.length - next.1.val →
        List.Forall₂ (fun handle x => ExprReads before.en.t before.en.env (localTypes state.context) handle x.expr)
          next.2.2.2.2.2.2.1.val (recursiveFieldLocals (active.drop next.1.val) kinds) →
        FieldsPositive (Checking.interpretation environment parameters) memberNames nindices levelValues paramLocals
          next.1.val active kinds →
        ∃ (target : ConstructorState names after) (active' : List Local) (kinds' : List Bool),
          ConstructorStateExtension state target ∧ ActiveTelescope target paramLocals next.1.val out.val active' ∧
          kinds'.length = active'.length - next.1.val ∧
          FieldsPositive (Checking.interpretation environment parameters) memberNames nindices levelValues paramLocals
            next.1.val active' kinds' := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 source
    call state active kinds environmentEq paramsEq depth formers levelReads openedEq paramReads paramFacts input
    sourceFree telescope kindsLength recursiveReads positive
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes⟩
  dsimp only at formers levelReads openedEq paramReads telescope kindsLength recursiveReads positive ⊢
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
  obtain ⟨node, indexed, call⟩ := bind_eq_ok call
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed state.store.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  have lengths : values.val.length = active.length := telescope.reads.length_eq
  have inputs : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      values.deref.val (active.map Local.expr) := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, List.forall₂_map_right_iff] using telescope.reads
  have valueSupport : ∀ value ∈ active.map Local.expr, LocalSupport (active.map Local.id) value := by
    intro value member
    obtain ⟨x, xMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp xMember
    refine ⟨List.mem_map_of_mem xMember, LocalSupport.mono ?_ (telescope.supported k x found)⟩
    intro i included
    obtain ⟨y, yMember, rfl⟩ := List.mem_map.mp included
    exact List.mem_map_of_mem (List.mem_of_mem_take yMember)
  cases shape with
  | @pi domainHandle bodyHandle A B domainRead bodyRead =>
    obtain ⟨domainFree, bodyFree⟩ := sourceFree
    obtain ⟨⟨domain, terms⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨⟨verdict, middle, next', callbackBack, callbackBack1, callbackBack2, callbackBack3⟩, callback, call⟩ :=
      bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok raw =>
      have supplied := constructor_callback_supplies callback
      cases raw with
      | none => cases supplied
      | some handle =>
        obtain ⟨substituted, substitutionGrowth, substitutedRead⟩ :=
          constructorState_subst_many gate state domainRead inputs substitution
        have openedLocals : List.Forall₂ (OpenedLocal substituted) opened.val active := by
          rw [openedEq]
          exact (telescope.extend substitutionGrowth).opened
        have domainSupport : LocalSupport (active.map Local.id)
            (Terms.instantiateMany (active.map Local.expr) 0 _) :=
          LocalSupport.instantiateMany valueSupport _ _ (LocalSupport.mono (by simp) domainFree)
        obtain ⟨sameCount, sameParams, sameOpened, sameInds, sameLevels, parameterFields⟩ :=
          constructor_callback_closure_fields callback
        obtain ⟨pushed, push, call⟩ := bind_eq_ok call
        have pushedData := Levels.vec_push_val push
        have nextOpened : next'.2.2.1.val = pushed.val := by rw [sameOpened, openedEq, pushedData]
        have takeAll : ∀ i ∈ (active.take values.val.length).map Local.id, i ∈ active.map Local.id := by
          intro i included
          obtain ⟨y, ym, rfl⟩ := List.mem_map.mp included
          exact List.mem_map_of_mem (List.mem_of_mem_take ym)
        by_cases field : np.val ≤ values.val.length
        · obtain ⟨level, sorted, positiveChecker, shape, allocated, sorting, _, positivity, allocation, shaped⟩ :=
            constructor_callback_field_calls (by simpa [alloc.vec.Vec.len] using field) callback
          have update : next'.2.2.2.2.2.2.1.val =
              recursiveFields.val ++ (if shape.isSome then [handle] else []) := by
            rcases shaped with ⟨isNone, _, same, _⟩ | ⟨family, xs, binders, closed, isSome, _, _, same, _⟩
            · subst isNone
              rw [same]
              simp
            · subst isSome
              rw [same]
              simp
          obtain ⟨sortedState, sortingGrowth⟩ :=
            constructorState_infer_sort core gate substituted substitutedRead sorting
          have toSorted := substitutionGrowth.trans sortingGrowth
          have sortedRead := sortingGrowth.expr substitutedRead
          have sortedEnv : sorted.en.env = environment := toSorted.environment.trans environmentEq
          have transport : ∀ {handle x}, ExprReads before.en.t before.en.env (localTypes state.context) handle x →
              ExprReads sorted.en.t environment (localTypes sortedState.context) handle x := by
            intro handle x reading
            rw [← sortedEnv]
            exact toSorted.expr reading
          have earlier : ∀ a ∈ recursiveLocals (active.drop np.val) kinds, ∃ field ∈ recursiveFields.deref.val,
              ∃ type, ExprReads sorted.en.t environment (localTypes sortedState.context) field (.fvar a type) := by
            intro a member
            rw [recursiveLocals_eq] at member
            obtain ⟨x, xMember, rfl⟩ := List.mem_map.mp member
            obtain ⟨field, fieldMember, fieldRead⟩ := forall₂_mem_right recursiveReads xMember
            exact ⟨field, by simpa [alloc.vec.Vec.deref, Slice.from_val] using fieldMember, x.type, transport fieldRead⟩
          have context : PositiveContext names sortedState environment parameters params levels
              recursiveFields.deref levelValues (arguments paramLocals) (recursiveLocals (active.drop np.val) kinds)
              active := by
            refine ⟨sortedEnv, toSorted.frame.params.trans paramsEq, toSorted.depth.trans depth,
              fun x member => (telescope.extend toSorted).entries x member, ?_, ?_, ?_, earlier⟩
            · intro x member
              obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
              refine LocalSupport.mono ?_ (telescope.supported k x found)
              intro i included
              obtain ⟨y, ym, rfl⟩ := List.mem_map.mp included
              exact List.mem_map_of_mem (List.mem_of_mem_take ym)
            · exact levelReads.imp fun _ _ reading => reading.mono (.refl _) toSorted.reading.levels
            · exact List.forall₂_map_right_iff.mpr (paramReads.imp fun _ _ reading => transport reading)
          obtain ⟨positiveState, positivityGrowth, independent, recursiveOutcome⟩ := positive_independent names core
            readback gate inds params levels formers injective _ _ _ _ _ _ _ positivity sortedState active _ context
            domainSupport sortedRead
          obtain ⟨allocatedState, allocationGrowth, allocatedContext, handleRead⟩ :=
            constructorState_local_exact gate positiveState (positivityGrowth.expr sortedRead) allocation
          obtain ⟨finalState, closingGrowth⟩ : ∃ finalState : ConstructorState names middle,
              ConstructorStateExtension allocatedState finalState := by
            rcases shaped with ⟨_, same, _⟩ | ⟨family, xs, binders, closed, outcome, bindersEq, closing, _⟩
            · subst same
              exact ⟨allocatedState, .refl _⟩
            · obtain ⟨fresh, freshBinders, familyExpression, xsEq, freshOpened, familyRead⟩ :=
                recursiveOutcome family xs outcome
              exact constructor_field_bind gate allocatedState allocationGrowth
                (openedLocals.imp fun _ _ entry =>
                  entry.extend (sortingGrowth.trans (positivityGrowth.trans allocationGrowth)))
                freshOpened familyRead (by simpa [alloc.vec.Vec.new, xsEq] using bindersEq) closing
          have handleRead := closingGrowth.expr handleRead
          have growth := toSorted.trans (positivityGrowth.trans (allocationGrowth.trans closingGrowth))
          let x : Local := ⟨positiveState.context.length, Terms.instantiateMany (active.map Local.expr) 0 A⟩
          have activeLength : np.val ≤ active.length := lengths ▸ field
          have dropSnoc : (active ++ [x]).drop np.val = active.drop np.val ++ [x] :=
            List.drop_append_of_le_length activeLength
          have fieldsLength : (active.drop np.val).length = kinds.length := by
            rw [List.length_drop, kindsLength]
          have telescope' : ActiveTelescope finalState paramLocals np.val pushed.val (active ++ [x]) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [pushedData]
              exact List.rel_append (telescope.extend growth).reads (.cons handleRead .nil)
            · intro y member
              rcases List.mem_append.mp member with member | member
              · exact (telescope.extend growth).entries y member
              · rw [List.mem_singleton.mp member]
                apply context_entry_prefix closingGrowth.context
                rw [allocatedContext]
                simp [x]
            · intro k y found
              by_cases old : k < active.length
              · rw [List.getElem?_append_left old] at found
                rw [take_snoc_of_le (Nat.le_of_lt old)]
                exact telescope.supported k y found
              · have bound := (List.getElem?_eq_some_iff.mp found).1
                simp only [List.length_append, List.length_singleton] at bound
                have last : k = active.length := by omega
                subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                  Option.some.injEq] at found
                subst found
                rw [List.take_left' rfl]
                exact domainSupport
            · intro k y below found
              rw [List.getElem?_append_left (by omega)] at found
              exact telescope.parameters k y below found
          have recursive' : List.Forall₂ (fun handle x => ExprReads middle.en.t middle.en.env
              (localTypes finalState.context) handle x.expr) next'.2.2.2.2.2.2.1.val
              (recursiveFieldLocals ((active ++ [x]).drop np.val) (kinds ++ [shape.isSome])) := by
            rw [update, dropSnoc, recursiveFieldLocals_snoc fieldsLength]
            have old := recursiveReads.imp fun _ _ reading => growth.expr reading
            cases shape with
            | none => simpa using old
            | some _ => exact List.rel_append old (.cons handleRead .nil)
          have positive' : FieldsPositive (Checking.interpretation environment parameters) memberNames nindices
              levelValues paramLocals np.val (active ++ [x]) (kinds ++ [shape.isSome]) := by
            intro j y found
            rw [dropSnoc] at found
            by_cases old : j < (active.drop np.val).length
            · rw [List.getElem?_append_left old] at found
              have earlierField := positive j y found
              rw [dropSnoc, List.take_append_of_le_length (Nat.le_of_lt old),
                recursiveLocals_append_kinds (by rw [List.length_take]; omega),
                take_snoc_of_le (by rw [List.length_drop] at old; omega),
                List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
              exact earlierField
            · have bound := (List.getElem?_eq_some_iff.mp found).1
              simp only [List.length_append, List.length_singleton] at bound
              have last : j = (active.drop np.val).length := by omega
              subst last
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at found
              subst found
              rw [dropSnoc, List.take_left' rfl, fieldsLength, recursiveLocals_append_kinds (Nat.le_of_eq fieldsLength), List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have whole : np.val + kinds.length = active.length := by omega
              rw [whole, take_snoc_of_le (Nat.le_refl _), List.take_length]
              exact independent
          obtain ⟨target, active'', kinds'', tail, telescope'', kindsLength'', positive''⟩ :=
            ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call finalState (active ++ [x]) (kinds ++ [shape.isSome])
              (growth.environment.trans environmentEq) (growth.frame.params.trans paramsEq) (growth.depth.trans depth)
              (by rw [sameInds]; exact formers)
              (by rw [sameLevels]; exact levelReads.imp fun _ _ reading => reading.mono (.refl _) growth.reading.levels)
              nextOpened
              (by rw [sameParams]; exact paramReads.imp fun _ _ reading => growth.expr reading)
              (fun k y found => ⟨(paramFacts k y found).1,
                context_entry_prefix growth.context (paramFacts k y found).2⟩)
              (growth.expr bodyRead) bodyFree (by rw [sameCount]; exact telescope')
              (by rw [sameCount]; simp; omega) (by rw [sameCount]; exact recursive') (by rw [sameCount]; exact positive')
          rw [sameCount] at telescope'' kindsLength'' positive''
          exact ⟨target, active'', kinds'', growth.trans tail, telescope'', kindsLength'', positive''⟩
        · have below : values.val.length < np.val := by omega
          have selected := constructor_callback_parameter (by simpa [alloc.vec.Vec.len] using below) callback
          simp only [alloc.vec.Vec.len] at selected
          obtain ⟨current, callbackGrowth, _⟩ := constructor_callback_state core readback gate substituted
            substitutedRead (by
              intro parameter member
              obtain ⟨y, yMember, reading⟩ := forall₂_mem_left paramReads member
              obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp yMember
              exact ⟨y, substitutionGrowth.expr reading,
                context_entry_prefix substitutionGrowth.context (paramFacts k y found).2⟩) openedLocals callback
          have growth := substitutionGrowth.trans callbackGrowth
          obtain ⟨x, paramAt, handleRead⟩ := forall₂_getElem? paramReads selected
          have activeLength : active.length < np.val := lengths ▸ below
          have activeParams : active = paramLocals.take active.length := by
            apply List.ext_getElem?
            intro k
            by_cases inside : k < active.length
            · rcases found : active[k]? with _ | y
              · simp at found; omega
              · rw [List.getElem?_take_of_lt inside]
                exact (telescope.parameters k y (by omega) found).symm
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
          have noKinds : kinds = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst noKinds
          have noFields : ∀ extra : List Local, (active ++ extra).length ≤ np.val → (active ++ extra).drop np.val = [] :=
            fun extra bound => List.drop_eq_nil_of_le bound
          have telescope' : ActiveTelescope current paramLocals np.val pushed.val (active ++ [x]) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [pushedData]
              exact List.rel_append (telescope.extend growth).reads (.cons (growth.expr handleRead) .nil)
            · intro y member
              rcases List.mem_append.mp member with member | member
              · exact (telescope.extend growth).entries y member
              · rw [List.mem_singleton.mp member]
                exact context_entry_prefix growth.context (paramFacts _ x paramAt).2
            · intro k y found
              by_cases old : k < active.length
              · rw [List.getElem?_append_left old] at found
                rw [take_snoc_of_le (Nat.le_of_lt old)]
                exact telescope.supported k y found
              · have bound := (List.getElem?_eq_some_iff.mp found).1
                simp only [List.length_append, List.length_singleton] at bound
                have last : k = active.length := by omega
                subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                  Option.some.injEq] at found
                subst found
                rw [List.take_left' rfl]
                conv => arg 1; rw [activeParams]
                exact (paramFacts _ _ (by rw [← lengths]; exact paramAt)).1
            · intro k y within found
              by_cases old : k < active.length
              · rw [List.getElem?_append_left old] at found
                exact telescope.parameters k y within found
              · have bound := (List.getElem?_eq_some_iff.mp found).1
                simp only [List.length_append, List.length_singleton] at bound
                have last : k = active.length := by omega
                subst last
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                  Option.some.injEq] at found
                subst found
                rw [← lengths]
                exact paramAt
          have fieldsEmpty := noFields [x] (by simp; omega)
          obtain ⟨target, active'', kinds'', tail, telescope'', kindsLength'', positive''⟩ :=
            ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call current (active ++ [x]) []
              (growth.environment.trans environmentEq) (growth.frame.params.trans paramsEq) (growth.depth.trans depth)
              (by rw [sameInds]; exact formers)
              (by rw [sameLevels]; exact levelReads.imp fun _ _ reading => reading.mono (.refl _) growth.reading.levels)
              nextOpened
              (by rw [sameParams]; exact paramReads.imp fun _ _ reading => growth.expr reading)
              (fun k y found => ⟨(paramFacts k y found).1,
                context_entry_prefix growth.context (paramFacts k y found).2⟩)
              (growth.expr bodyRead) bodyFree (by rw [sameCount]; exact telescope')
              (by rw [sameCount]; simp; omega)
              (by rw [sameCount, parameterFields (by simpa [alloc.vec.Vec.len] using below), fieldsEmpty]
                  simpa [recursiveFieldLocals, List.drop_eq_nil_of_le (Nat.le_of_lt activeLength)] using
                    recursiveReads.imp fun _ _ reading => growth.expr reading)
              (by rw [sameCount]; intro j y found; rw [fieldsEmpty] at found; simp at found)
          rw [sameCount] at telescope'' kindsLength'' positive''
          exact ⟨target, active'', kinds'', growth.trans tail, telescope'', kindsLength'', positive''⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨target, growth, _⟩ := constructorState_subst_many gate state input inputs substitution
    exact ⟨target, active, kinds, growth, telescope.extend growth, kindsLength, positive⟩

/-- Closed declaration syntax has no explicit locals. -/
theorem ExprReads.noLocals_localSupport {t environment handle expression}
    (reading : ExprReads t environment noLocals handle expression) : LocalSupport [] expression := by
  induction reading with
  | free _ absent => cases absent
  | app _ _ _ ihf iha | lam _ _ _ ihf iha | pi _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ _ ih => exact ih
  | _ => trivial

/-- **An accepted constructor check records every field's independent positivity**: the returned parameter and field handles read as the active telescope beginning with the supplied parameter locals, and each field is independently positive over the parameters and earlier fields, avoiding the earlier recursive fields, at its actual recursive flag. -/
theorem check_ctor_fields_positive {names before after ctor inds params levels result sourceNames reflexive expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) {environment : env.Environment} {parameters : List ConLeche.Name}
    {nindices : ConLeche.Name → Nat} {memberNames : List ConLeche.Name} {levelValues : List ConLeche.Level}
    (state : ConstructorState names before) (paramLocals : List Local)
    (injective : Levels.NamesInjective environment.name_keys)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (environmentEq : before.en.env = environment) (paramsEq : state.frame.params = parameters)
    (depth : state.frame.depth = 0) (formers : FormersRead environment nindices inds memberNames)
    (levelReads : List.Forall₂ (LevelReads environment.name_keys before.en.t.u.levels) levels.val levelValues)
    (paramReads : List.Forall₂ (fun handle x => ExprReads before.en.t before.en.env (localTypes state.context) handle
      x.expr) params.val paramLocals)
    (paramFacts : ∀ k x, paramLocals[k]? = some x → LocalSupport ((paramLocals.take k).map Local.id) x.type ∧
      state.context[x.id]? = some ⟨x.type, none⟩)
    (call : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ first inferred level openedClosure recursiveClosure reflexiveClosure shapesClosure values tail,
      Slice.index_usize inds 0#usize = ok first ∧
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) ∧
      check.Checker.telescope01check_ctorclosure inferred ctor.d.ty
        (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, sourceNames, false,
          alloc.vec.Vec.new (Option U32)) =
        ok (.Ok (values, tail), after, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure) ∧
      ∃ (target : ConstructorState names after) (active : List Local) (kinds : List Bool),
        ConstructorStateExtension state target ∧ ActiveTelescope target paramLocals first.params.val values.val active ∧
        values.val.length = first.params.val + ctor.fields.val ∧ kinds.length = ctor.fields.val ∧
        FieldsPositive (Checking.interpretation environment parameters) memberNames nindices levelValues paramLocals
          first.params.val active kinds := by
  obtain ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall⟩ := check_ctor_telescope_final call
  obtain ⟨first', inferred', level', opened', openedClosure', recursiveClosure', reflexiveClosure', shapesClosure',
    values', tail', head', inference', opening', count⟩ := check_ctor_opened_fields call
  cases Result.ok_injective (headCall.symm.trans head')
  cases Result.ok_injective (inferCall.symm.trans inference')
  cases Result.ok_injective (telescopeCall.symm.trans opening')
  refine ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall, ?_⟩
  have active : ExprReads before.en.t before.en.env (localTypes state.context) ctor.d.ty expression :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  obtain ⟨sorted, sortingGrowth⟩ := constructorState_infer_sort core gate state active inferCall
  unfold check.Checker.telescope01check_ctorclosure at telescopeCall
  obtain ⟨⟨verdict, checked, finalClosure, back, back1, back2, back3⟩, loop, telescopeCall⟩ := bind_eq_ok telescopeCall
  cases Result.ok_injective telescopeCall
  obtain ⟨target, opened, kinds, growth, telescope, kindsLength, positive⟩ :=
    constructor_telescope_loop_positive names core readback gate paramLocals injective
      _ _ _ _ inferred _ _ ctor.d.ty values tail after _ back back1 back2 back3 expression loop sorted [] []
      (sortingGrowth.environment.trans environmentEq) (sortingGrowth.frame.params.trans paramsEq)
      (sortingGrowth.depth.trans depth) formers
      (levelReads.imp fun _ _ levelRead => levelRead.mono (.refl _) sortingGrowth.reading.levels)
      (by simp [alloc.vec.Vec.new])
      (paramReads.imp fun _ _ paramRead => sortingGrowth.expr paramRead)
      (fun k x found => ⟨(paramFacts k x found).1, by
        obtain ⟨suffix, extended⟩ := sortingGrowth.context
        rw [← extended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (paramFacts k x found).2).1]
        exact (paramFacts k x found).2⟩)
      (sortingGrowth.expr active) (ExprReads.noLocals_localSupport reading)
      ⟨by simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val], by simp, by simp, by simp⟩
      (by simp) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, recursiveFieldLocals])
      (by intro j field found; simp at found)
  have openedLength : opened.length = values.val.length := telescope.reads.length_eq.symm
  exact ⟨target, opened, kinds, sortingGrowth.trans growth, telescope, count,
    by rw [kindsLength, openedLength, count, Nat.add_sub_cancel_left], positive⟩

/-- **(IND3) Field independence from per-constructor positivity**: a generation package whose every constructor view, opened after the common parameters, carries the field positivity certificate of an accepted constructor check has no field depending on an earlier recursive field. -/
theorem FieldsIndependentOfRecursive.of_fieldsPositive (b : GeneratedPackage)
    (certified : ∀ c view, (c, view) ∈ b.block.constructors.zip b.generation.checked.views →
      ∃ kinds : List Bool, kinds.length = view.fields.length ∧
        FieldsPositive (Checking.interpretation b.phases.withFormers b.block.universes) b.block.names
          b.block.indexCount b.block.levels b.generation.checked.params b.generation.checked.params.length
          (b.generation.checked.params ++ view.fields) kinds) :
    FieldsIndependentOfRecursive b := by
  intro c view member
  obtain ⟨kinds, kindsLength, positive⟩ := certified c view member
  refine ⟨kinds, kindsLength, fun j field found => ?_⟩
  have shifted : ((b.generation.checked.params ++ view.fields).drop b.generation.checked.params.length)[j]? =
      some field := by
    rw [List.drop_left]
    exact found
  have certificate := positive j field shifted
  rwa [List.drop_left, List.take_length_add_append] at certificate

/-- The field positivity certificate of one accepted constructor check, read in a later constructor state. -/
def ConstructorFieldsPositive {names checker} (target : ConstructorState names checker) (J : Checking)
    (memberNames : List ConLeche.Name) (nindices : ConLeche.Name → Nat) (levelValues : List ConLeche.Level)
    (paramLocals : List Local) (inds : Slice inductive.Ind) (ctor : inductive.Ctor) : Prop :=
  ∃ first values active kinds, Slice.index_usize inds 0#usize = ok first ∧
    ActiveTelescope target paramLocals first.params.val (values : alloc.vec.Vec U32).val active ∧
    values.val.length = first.params.val + ctor.fields.val ∧ kinds.length = ctor.fields.val ∧
    FieldsPositive J memberNames nindices levelValues paramLocals first.params.val active kinds

theorem ConstructorFieldsPositive.extend {names before after J memberNames nindices levelValues paramLocals inds ctor}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (certificate : ConstructorFieldsPositive source J memberNames nindices levelValues paramLocals inds ctor)
    (extension : ConstructorStateExtension source target) :
    ConstructorFieldsPositive target J memberNames nindices levelValues paramLocals inds ctor := by
  obtain ⟨first, values, active, kinds, head, telescope, count, kindsLength, positive⟩ := certificate
  exact ⟨first, values, active, kinds, head, telescope.extend extension, count, kindsLength, positive⟩

/-- Constructor-loop execution records every constructor's field positivity; later constructors only transport it. -/
theorem check_ctors_loop_fields_positive (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels sourceNames : Slice U32)
    (result : U32) (sources : inductive.Ctor → ConLeche.Expr) {environment : env.Environment}
    {parameters : List ConLeche.Name} {nindices : ConLeche.Name → Nat} {memberNames : List ConLeche.Name}
    {levelValues : List ConLeche.Level} (paramLocals : List Local)
    (injective : Levels.NamesInjective environment.name_keys)
    (formers : FormersRead environment nindices inds memberNames) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels sourceNames iter before result seen shapes =
        ok (.Ok outcome, after) →
      ∀ state : ConstructorState names before,
      (∀ ctor ∈ iter.slice.val.drop iter.i,
        ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor)) →
      before.en.env = environment → state.frame.params = parameters → state.frame.depth = 0 →
      List.Forall₂ (LevelReads environment.name_keys before.en.t.u.levels) levels.val levelValues →
      List.Forall₂ (fun handle x => ExprReads before.en.t before.en.env (localTypes state.context) handle x.expr)
        params.val paramLocals →
      (∀ k x, paramLocals[k]? = some x → LocalSupport ((paramLocals.take k).map Local.id) x.type ∧
        state.context[x.id]? = some ⟨x.type, none⟩) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∀ ctor ∈ iter.slice.val.drop iter.i,
          ConstructorFieldsPositive target (Checking.interpretation environment parameters) memberNames nindices
            levelValues paramLocals inds ctor := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after call state readings environmentEq paramsEq depth levelReads
    paramReads paramFacts
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, by simp [remaining]⟩
  | some ctor =>
    dsimp only at remaining
    rw [remaining] at readings
    obtain ⟨⟨checked, middle⟩, checking, call⟩ := bind_eq_ok call
    cases checked with
    | Err error => simp at call
    | Ok flag =>
      obtain ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
        head, _, _, current, active, kinds, firstGrowth, telescope, count, kindsLength, positive⟩ :=
        check_ctor_fields_positive core readback gate state paramLocals injective (readings ctor (by simp))
          environmentEq paramsEq depth formers levelReads paramReads paramFacts checking
      have certificate : ConstructorFieldsPositive current (Checking.interpretation environment parameters)
          memberNames nindices levelValues paramLocals inds ctor :=
        ⟨first, values, active, kinds, head, telescope, count, kindsLength, positive⟩
      have nextReadings : ∀ item ∈ next.slice.val.drop next.i,
          ExprReads middle.en.t middle.en.env noLocals item.d.ty (sources item) := by
        intro item member
        exact (readings item (by simp [member])).mono firstGrowth.reading
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at call
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨target, lastGrowth, certificates⟩ :=
          ih _ _ _ _ _ _ call current nextReadings (firstGrowth.environment.trans environmentEq)
            (firstGrowth.frame.params.trans paramsEq) (firstGrowth.depth.trans depth)
            (levelReads.imp fun _ _ reading => reading.mono (.refl _) firstGrowth.reading.levels)
            (paramReads.imp fun _ _ reading => firstGrowth.expr reading)
            (fun k x found => ⟨(paramFacts k x found).1,
              context_entry_prefix firstGrowth.context (paramFacts k x found).2⟩)
        refine ⟨target, firstGrowth.trans lastGrowth, ?_⟩
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact certificate.extend lastGrowth
        · exact certificates item member

/-- **The accepted constructor phase records every constructor's field positivity** from its entry state, source readings and parameter locals. -/
theorem check_ctors_fields_positive {names before after ctors inds params levels result sourceNames reflexive}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) {environment : env.Environment} {parameters : List ConLeche.Name}
    {nindices : ConLeche.Name → Nat} {memberNames : List ConLeche.Name} {levelValues : List ConLeche.Level}
    (state : ConstructorState names before) (paramLocals : List Local) (sources : inductive.Ctor → ConLeche.Expr)
    (injective : Levels.NamesInjective environment.name_keys)
    (formers : FormersRead environment nindices inds memberNames)
    (readings : ∀ ctor ∈ ctors.val, ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor))
    (environmentEq : before.en.env = environment) (paramsEq : state.frame.params = parameters)
    (depth : state.frame.depth = 0)
    (levelReads : List.Forall₂ (LevelReads environment.name_keys before.en.t.u.levels) levels.val levelValues)
    (paramReads : List.Forall₂ (fun handle x => ExprReads before.en.t before.en.env (localTypes state.context) handle
      x.expr) params.val paramLocals)
    (paramFacts : ∀ k x, paramLocals[k]? = some x → LocalSupport ((paramLocals.take k).map Local.id) x.type ∧
      state.context[x.id]? = some ⟨x.type, none⟩)
    (call : inductive.check_ctors before ctors inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ ctor ∈ ctors.val, ConstructorFieldsPositive target (Checking.interpretation environment parameters)
        memberNames nindices levelValues paramLocals inds ctor := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ctors_loop_fields_positive names core readback gate inds params levels
    sourceNames result sources paramLocals injective formers _ _ _ _ _ _ call state (by simpa using readings)
    environmentEq paramsEq depth levelReads paramReads paramFacts

end Kernel.Proof.Inductive
