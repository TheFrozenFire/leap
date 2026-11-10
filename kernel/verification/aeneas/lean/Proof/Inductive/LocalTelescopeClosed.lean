import Proof.Inductive.TelescopeClosed

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Successful local-opening callbacks either stop without changing the checker or allocate precisely the supplied domain as a local. -/
def LocalOpeningCallback {T : Type}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker)) : Prop :=
  ∀ before next position domain raw after next',
    callback.call_mut next (before, position, domain) = ok ((.Ok raw, after), next') →
    (raw = none ∧ after = before) ∨
      ∃ handle, raw = some handle ∧ check.Checker.local before domain none = ok (handle, after)

/-- Optional callback results contain no loose indices. -/
def ClosedTelescopeValue (_ : List ConLeche.Expr) (_ : ConLeche.Expr)
    (value : Option ConLeche.Expr) : Prop :=
  ∀ expression, value = some expression → expression.bvarBound = 0

/-- Local opening supplies closed substitution values even when an ambient assignment's free-local annotations differ from those in the current frame. Stored free nodes themselves have no loose indices. -/
theorem LocalOpeningCallback.closed {T callback initialTerms environment locals}
    (opening : @LocalOpeningCallback T callback)
    (names : Levels.NamesInjective environment.name_keys)
    (total : ∀ index, ∃ type, locals index = some type) :
    ClosedTelescopeCallback callback (fun _ _ => True) ClosedTelescopeValue initialTerms environment locals := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TelescopeCallback
    intro next accumulated before position domain raw after next' type _ environmentEq count initialGrowth invariant reading call
    rcases opening _ _ _ _ _ _ _ call with ⟨rfl, rfl⟩ | ⟨handle, rfl, allocation⟩
    · refine ⟨environmentEq, invariant, ⟨.refl _, .refl _, .refl _⟩, none, ?_⟩
      refine ⟨True.intro, ?_, True.intro⟩
      intro expression impossible
      cases impossible
    · obtain ⟨index, length, entries, interned, shape⟩ := checker_local_shape allocation
      obtain ⟨annotation, assigned⟩ := total index
      have nodeRead : Terms.NodeReads before.en.t environment locals (.Free index) (.fvar index.val annotation) :=
        .free assigned
      obtain ⟨growth, outputRead⟩ := Terms.node_spec invariant.terms.nodes nodeRead interned
      refine ⟨?_, invariant.node names nodeRead interned, growth,
        some (.fvar index.val annotation), outputRead, ?_, trivial⟩
      · rw [shape]; exact environmentEq
      · intro expression equal
        cases Option.some.inj equal
        rfl
  · intro accumulated domain value accepted
    exact accepted value rfl
  · intro before next position domain raw after next' expression call closed reading bounded growth
    rcases opening _ _ _ _ _ _ _ call with ⟨_, rfl⟩ | ⟨handle, _, allocation⟩
    · exact closed
    · exact checker_local_annotations_closed closed reading bounded growth allocation

/-- Constructor-field allocation is an exact local-opening callback. -/
theorem ctor_field_local_opening :
    LocalOpeningCallback
      inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error := by
  intro before next position domain raw after next' call
  simp only [inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  obtain ⟨⟨verdict, middle, closure⟩, allocated, call⟩ := bind_eq_ok call
  dsimp! only at allocated
  obtain ⟨⟨handle, final⟩, allocation, allocated⟩ := bind_eq_ok allocated
  cases Result.ok_injective allocated
  cases Result.ok_injective call
  exact Or.inr ⟨_, rfl, allocation⟩

/-- Weak-head field exposure is an exact local-opening callback. -/
theorem whnf_field_local_opening :
    LocalOpeningCallback
      inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error := by
  intro before next position domain raw after next' call
  simp only [inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  dsimp! only at call
  obtain ⟨⟨verdict, returned, closure⟩, wrapped, call⟩ := bind_eq_ok call
  obtain ⟨⟨handle, allocated⟩, allocation, wrapped⟩ := bind_eq_ok wrapped
  cases Result.ok_injective wrapped
  cases Result.ok_injective call
  exact Or.inr ⟨_, rfl, allocation⟩

/-- Recursor-prefix opening stops at its captured count and allocates every preceding domain as a local. -/
theorem recursor_local_opening :
    LocalOpeningCallback
      inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error := by
  intro before next position domain raw after next' call
  simp only [inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  dsimp! only at call
  obtain ⟨⟨verdict, returned, closure⟩, wrapped, call⟩ := bind_eq_ok call
  split at wrapped
  · obtain ⟨⟨handle, allocated⟩, allocation, wrapped⟩ := bind_eq_ok wrapped
    cases Result.ok_injective wrapped
    cases Result.ok_injective call
    exact Or.inr ⟨_, rfl, allocation⟩
  · cases Result.ok_injective wrapped
    cases Result.ok_injective call
    exact Or.inl ⟨rfl, rfl⟩

/-- The engine's local-opening telescope constructs a frame of closed local annotations from a closed declared type. Closure of an existing prefix is preserved, so the fact composes across successive frame-building calls. -/
theorem LocalOpeningCallback.annotations_closed {T callback before next body out rest after source locals}
    (opening : @LocalOpeningCallback T callback)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (reading : ExprReads before.en.t before.en.env locals body source)
    (initialClosed : FrameAnnotationsClosed before.en.t before.en.env locals before.en.locals.val)
    (closed : source.bvarBound = 0)
    (run : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after)) :
    after.en.env = before.en.env ∧ Terms.StoreInvariant after.en.t before.en.env locals ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    FrameAnnotationsClosed after.en.t before.en.env locals after.en.locals.val ∧
    ∃ result, ExprReads after.en.t before.en.env locals rest result ∧ result.bvarBound = 0 :=
  checker_telescope_annotations_closed (opening.closed names total) rfl trivial invariant reading initialClosed closed run

/-- Starting local opening from an empty frame establishes annotation closedness without any frame-closure premise. -/
theorem LocalOpeningCallback.empty_frame_annotations_closed {T callback before next body out rest after source locals}
    (opening : @LocalOpeningCallback T callback)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (reading : ExprReads before.en.t before.en.env locals body source)
    (empty : before.en.locals.val = []) (closed : source.bvarBound = 0)
    (run : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after)) :
    FrameAnnotationsClosed after.en.t before.en.env locals after.en.locals.val := by
  have initialClosed : FrameAnnotationsClosed before.en.t before.en.env locals before.en.locals.val := by
    rw [empty]; exact .empty
  exact (opening.annotations_closed names total invariant reading initialClosed closed run).2.2.2.1

end Kernel.Proof.Inductive
