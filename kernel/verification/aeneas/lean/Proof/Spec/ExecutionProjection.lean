import Proof.Spec.ExecutionApply
import Proof.Spec.ExecutionValue
import Proof.Nbe.ProjectBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem neutral_proj_return_support_tables {self value owner index out}
    (called : (do
      let (result, engine) ← nbe.Engine.neutral_app self value (.Proj owner index)
      ok (core.result.Result.Ok result, engine)) =
        (ok out : Result (core.result.Result nbe.V nbe.Failure × nbe.Engine))) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  obtain ⟨⟨result, engine⟩, interned, called⟩ := bind_eq_ok called
  cases Result.ok_injective called
  exact neutralApp_support_tables interned

attribute [local irreducible] nbe.Engine.neutral_app

/-- Projecting a non-string selects a stored field, interns a neutral or
returns an error without modifying either companion-proof table. -/
theorem project_nonstring_support_tables {names self value owner index out fs}
    (notString : ∀ text, (Rd.ofEngine names self).slotVal value ≠ some (.Str text))
    (called : Proof.Core.project (Proof.Core.body fs) self value owner index = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  dsimp only [Proof.Core.project, Proof.Core.body] at called
  obtain ⟨view, viewed, called⟩ := bind_eq_ok called
  obtain ⟨node, indexed, called⟩ := bind_eq_ok called
  have stored := view_val_slot (names := names) viewed indexed
  obtain ⟨prepared, preparation, called⟩ := bind_eq_ok called
  have prep : prepared = .inl (self, value) := by
    cases node with
    | Str text => exact (notString text stored).elim
    | _ => exact (Result.ok_injective preparation).symm
  subst prepared
  obtain ⟨view', _, called⟩ := bind_eq_ok called
  obtain ⟨node', _, called⟩ := bind_eq_ok called
  cases node' with
  | Neutral head spine =>
    dsimp only at called
    cases head with
    | Const constant levels cls =>
      dsimp only at called
      cases cls with
      | Constructor =>
        obtain ⟨hasProj, _, called⟩ := bind_eq_ok called
        cases hasProj with
        | true => exact neutral_proj_return_support_tables called
        | false =>
          obtain ⟨lookup, _, called⟩ := bind_eq_ok called
          cases lookup with
          | Err err => cases Result.ok_injective called; rfl
          | Ok decl =>
            dsimp only at called
            cases hk : decl.kind with
            | Constructor parent params fields =>
              rw [hk] at called
              dsimp only at called
              split at called
              · iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
                split at called
                · iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
                  cases Result.ok_injective called
                  rfl
                · exact neutral_proj_return_support_tables called
              · exact neutral_proj_return_support_tables called
            | _ =>
              rw [hk] at called
              exact neutral_proj_return_support_tables called
      | _ => exact neutral_proj_return_support_tables called
    | _ => exact neutral_proj_return_support_tables called
  | _ =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    rfl

universe v
variable {V : Type v} {source : Reading V}

/-- Projection provenance is a support transformer over the actual source
value and named owner, with replay at the ordinary result's origin. -/
def DependencyProjectSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (project : nbe.Engine → nbe.V → U32 → U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self value owner index out, project self value owner index = ok out →
    ∀ ghost frame sourceValue, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) value sourceValue → sourceValue.Below frame.depth →
      ghost.UsableVal frame value → (∃ nm, Spec.CNameReads self.env owner nm) →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost => ValOut sourceValue.Below (ghost.handles.val value)
          (fun replay result => Derives W replay (.project sourceValue owner index.val result) ∧
            ∀ root,
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.frame replay) →
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.value sourceValue) →
              Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                (.name owner) →
              DependencyDerives history root W source replay (.project sourceValue owner index.val result))
          laterFrame laterGhost)

private theorem string_slot_code {names self handle code text}
    (represented : ReadsVal (Rd.ofEngine names self) handle code)
    (stored : (Rd.ofEngine names self).slotVal handle = some (.Str text)) : code = .str text := by
  cases represented <;> simp_all

/-- Every non-string projection retains scoped replay at its actual result,
using the original ordinary contract and the unchanged companion tables. -/
theorem project_nonstring_dependency_body {history W names fs self value owner index out ghost frame sourceValue}
    (ordinary : CoreSpec W names fs)
    (notString : ∀ text, sourceValue ≠ .str text)
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (represented : ReadsVal (Rd.ofEngine names self) value sourceValue)
    (below : sourceValue.Below frame.depth) (usable : ghost.UsableVal frame value)
    (named : ∃ nm, Spec.CNameReads self.env owner nm)
    (called : Proof.Core.project (Proof.Core.body fs) self value owner index = ok out) :
    DependencyEnginePost history W source names ghost frame self out
      (fun laterFrame laterGhost => ValOut sourceValue.Below (ghost.handles.val value)
        (fun replay result => Derives W replay (.project sourceValue owner index.val result) ∧
          ∀ root,
            Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
              (.frame replay) →
            Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
              (.value sourceValue) →
            Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
              (.name owner) →
            DependencyDerives history root W source replay (.project sourceValue owner index.val result))
        laterFrame laterGhost) := by
  obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
    project_body W names fs ordinary (NeedsBE.neutralApp_spec W names)
      self value owner index out called ghost frame sourceValue invariant represented below usable named
  have sameTables := project_nonstring_support_tables (names := names) (by
    intro text stored
    exact notString text (string_slot_code represented stored)) called
  have sameIds : out.2.s.local_ids = self.s.local_ids := congrArg Prod.snd sameTables
  refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
    cache.mono storage.toStoreExtends ghosts (congrArg Prod.fst sameTables),
    .of_zero_footprint invariant.frame valid.frame frames (fun _ _ _ _ _ => by rw [sameIds]), ?_⟩
  intro handle success
  obtain ⟨result, resultRead, resultBelow, resultOrigin, checked⟩ := post handle success
  refine ⟨result, resultRead, resultBelow, resultOrigin, ?_⟩
  intro replay current permitted parameters scope
  have projected := checked replay current permitted parameters scope
  refine ⟨projected, fun root frameSupport valueSupport ownerSupport => ?_⟩
  cases sourceValue with
  | neutral head spine => exact scoped_neutral_project projected frameSupport valueSupport ownerSupport
  | str text => exact (notString text rfl).elim
  | _ => cases projected

/-- String projection composes its actual constructor expansion and reduction
callbacks with non-string projection. Both early errors retain cache and
frame evidence, and successful replay keeps the original string code. -/
theorem project_dependency_body {history W names fs}
    (ordinary : CoreSpec W names fs)
    (string : DependencyValueSemantics history W source names Form.strCtor (Proof.Core.string_constructor fs))
    (reduce : DependencyValueSemantics history W source names Form.whnf (Proof.Core.whnf fs)) :
    DependencyProjectSemantics history W source names (Proof.Core.project (Proof.Core.body fs)) := by
  intro self value owner index out called G Δ a hinv cache ha hba hu named
  by_cases isString : ∃ text, a = .str text
  · obtain ⟨text, rfl⟩ := isString
    dsimp only [Proof.Core.project, Proof.Core.body] at called
    obtain ⟨view, hv, called⟩ := bind_eq_ok called
    obtain ⟨node, hn, called⟩ := bind_eq_ok called
    have hslot := view_val_slot (names := names) hv hn
    have equal : node = .Str text := by
      cases ha with
      | str hs => exact Option.some.inj (hslot.symm.trans hs)
    subst node
    obtain ⟨prep, hprep, called⟩ := bind_eq_ok called
    obtain ⟨⟨r, self1⟩, hc, hprep⟩ := bind_eq_ok hprep
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, hq1⟩ :=
      string self value _ hc G Δ (.str text) hinv cache ha hba hu
    cases r with
    | Err err =>
      cases Result.ok_injective hprep
      cases Result.ok_injective called
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
      obtain ⟨⟨rwhnf, self2⟩, hw, hprep⟩ := bind_eq_ok hprep
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, cache2, flow2, hq2⟩ :=
        reduce self1 val _ hw G1 Δ1 b hinv1 cache1 hb
          (by rw [hf1.depth]; exact hscb _ hba) (hub _ (hf1.allows hu))
      cases rwhnf with
      | Err err =>
        cases Result.ok_injective hprep
        cases Result.ok_injective called
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2,
          cache2, flow1.trans flow2, fun _ h => by cases h⟩
      | Ok val2 =>
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val2 rfl
        cases Result.ok_injective hprep
        by_cases resultString : ∃ text', c = .str text'
        · obtain ⟨text', rfl⟩ := resultString
          obtain ⟨view2, hv2, called⟩ := bind_eq_ok called
          obtain ⟨node2, hn2, called⟩ := bind_eq_ok called
          have stored := view_val_slot (names := names) hv2 hn2
          have equal : node2 = .Str text' := by
            cases hc with
            | str hs => exact Option.some.inj (stored.symm.trans hs)
          subst node2
          obtain ⟨_, _, called⟩ := bind_eq_ok called
          cases Result.ok_injective called
          exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2,
            cache2, flow1.trans flow2, fun _ h => by cases h⟩
        · have notString : ∀ text', c ≠ .str text' := fun text' equal => resultString ⟨text', equal⟩
          have invoke : Proof.Core.project (Proof.Core.body fs) self2 val2 owner index = ok out := by
            dsimp only [Proof.Core.project, Proof.Core.body]
            have continuation := called
            obtain ⟨view2, hv2, called⟩ := bind_eq_ok called
            obtain ⟨node2, hn2, called⟩ := bind_eq_ok called
            have stored := view_val_slot (names := names) hv2 hn2
            have notStringNode : ∀ text', node2 ≠ .Str text' := by
              intro text' equal
              rw [equal] at stored
              exact notString text' (string_slot_code hc stored)
            rw [hv2, bind_ok, hn2, bind_ok]
            cases node2 <;> first
              | exact (notStringNode _ rfl).elim
              | simpa only [bind_ok] using continuation
          obtain ⟨G3, Δ3, hg3, hf3, hinv3, hx3, cache3, flow3, hq3⟩ :=
            project_nonstring_dependency_body ordinary notString hinv2 cache2 hc
              (by rw [hf2.depth, hf1.depth]; exact hscc _ (hscb _ hba))
              (huc _ (hf2.allows (hub _ (hf1.allows hu))))
              (named.imp fun _ named => (hx1.trans hx2).cname named) invoke
          refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3), hinv3,
            hx1.trans (hx2.trans hx3), cache3, flow1.trans (flow2.trans flow3), fun handle success => ?_⟩
          obtain ⟨result, hr, hscr, hur, hatr⟩ := hq3 handle success
          refine ⟨result, hr, fun k hk => hscr k (hscc k (hscb k hk)), hur.trans (huc.trans hub), ?_⟩
          have hb' := dependency_value_atOrigin_grow hatb (hg2.trans hg3 hx2).locals
          have hc' := dependency_value_atOrigin_grow (hatc.restrict hub) hg3.locals
          intro replay current permitted parameters scope
          have expanded := hb' replay current permitted
            (parameters.trans (hf2.trans hf3).extends_.params) (scope.trans (hf2.trans hf3).scope)
          have reduced := hc' replay current permitted (parameters.trans hf3.extends_.params) (scope.trans hf3.scope)
          have projected := (hatr.restrict (huc.trans hub)) replay current permitted parameters scope
          refine ⟨.strProj expanded.1 reduced.1 projected.1, ?_⟩
          intro root frameSupport valueSupport ownerSupport
          have strChecked := expanded.2 root frameSupport valueSupport
          have bSupport : Supported source
              (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value b) :=
            strChecked.formSupport.child (by simp [subjectChildren, formSubjects])
          have reducedCheck := reduced.2 root frameSupport bSupport
          have cSupport : Supported source
              (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value c) :=
            reducedCheck.formSupport.child (by simp [subjectChildren, formSubjects])
          have projectCheck := projected.2 root frameSupport cSupport ownerSupport
          exact .strProj strChecked reducedCheck projectCheck frameSupport
            (supported_project valueSupport ownerSupport
              (projectCheck.formSupport.child (by simp [subjectChildren, formSubjects])))
  · exact project_nonstring_dependency_body ordinary (fun text equal => isString ⟨text, equal⟩)
      hinv cache ha hba hu named called

end Kernel.Proof.ModelConstruction
