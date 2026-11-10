import Proof.Spec.ExecutionValueArguments
import Proof.Nbe.ManyBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
universe v
variable {V : Type v} {source : Reading V}

/-- Batched value applications retain ordinary elimination evidence and
scoped replay for every supported declaration root on the same result. -/
def DependencyManyEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (fn : CVal) (arguments : List CVal) (index : Nat) (frame : Ctx) (result : CVal) : Prop :=
  Derives W frame (.applyElims fn (appElims (arguments.drop index)) result) ∧ ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame frame) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value fn) →
    (∀ argument ∈ arguments, Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value argument)) →
    DependencyDerives history root W source frame (.applyElims fn (appElims (arguments.drop index)) result)

/-- The value-argument loop's companion induction contract retains its
actual results and reusable memo provenance through optimized lambda entry. -/
def DependencyManySemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (applyArgs : Slice nbe.V → nbe.Engine → nbe.V → Usize →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ args self fn index out, applyArgs args self fn index = ok out →
    ∀ ghost frame fnValue arguments origin, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) fn fnValue →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val arguments →
      fnValue.Below frame.depth → (∀ argument ∈ arguments, argument.Below frame.depth) →
      origin.Allows frame → (ghost.handles.val fn).Refines origin →
      (∀ argument ∈ args.val, (ghost.handles.val argument).Refines origin) →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost => ValOut
          (fun k => fnValue.Below k ∧ ∀ argument ∈ arguments, argument.Below k) origin
          (fun replay result => DependencyManyEvidence history W source fnValue arguments index.val replay result)
          laterFrame laterGhost)

/-- Prefix replay retains the original forward application path and scoped
checks for each root, source function and argument list. -/
def DependencyValuesPrefixEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (ghost : Ghost) (origin : LocalOrigin) (frame : Ctx) (arguments : List CVal)
    (index : Nat) (fn : CVal) (remaining : Nat) (result : CVal) : Prop :=
  AtOrigin ghost origin frame (fun replay => ValuesPrefix W replay arguments index fn remaining result ∧ ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value fn) →
    (∀ argument ∈ arguments, Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value argument)) →
    ScopedValuesPrefix W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
      replay arguments index fn remaining result)

/-- Forward-prefix provenance replays at a supported frame after local growth. -/
theorem DependencyValuesPrefixEvidence.grow {history W ghost later origin frame arguments index fn remaining result}
    (evidence : DependencyValuesPrefixEvidence history W source ghost origin frame arguments index fn remaining result)
    (growth : LocalTable.Grows ghost.locals later.locals) :
    DependencyValuesPrefixEvidence history W source later origin frame arguments index fn remaining result := by
  intro replay current permitted parameters scope
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  obtain ⟨ordinary, checked⟩ := evidence (replay.restrictTo ghost.locals) rfl
    (by cases origin <;> exact permitted) parameters scope
  refine ⟨ordinary.locals_mono extension, ?_⟩
  intro root support functionSupport argumentsSupport
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  exact (checked root restricted functionSupport argumentsSupport).locals_mono extension support

/-- Batched value application follows ordinary elimination derivations, including lambda batches. -/
theorem apply_many_loop_dependency_body {history W names fs}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (applyFn : DependencyApplySemantics history W source names (Proof.Core.apply fs))
    (loop : DependencyManySemantics history W source names (Proof.Core.apply_many_loop fs)) :
    DependencyManySemantics history W source names (Proof.Core.apply_many_loop (Proof.Core.body fs)) := by
  intro args self f i out h G Δ a xs o hinv cache ha has hba hbas huo huf huas
  have finish : ∀ (self' : nbe.Engine) f' (next : Usize) G' Δ' a',
      GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names self' →
      EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names self') →
      ReadsVal (Rd.ofEngine names self') f' a' →
      ScopedBy (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) a' →
      (G'.handles.val f').Refines o →
      EvalSupportCache history W source G' (Rd.ofEngine names self') →
      DependencyFrameFlow history source Δ Δ' →
      DependencyValuesPrefixEvidence history W source G' o Δ' xs i.val a next.val a' →
      Proof.Core.apply_many_loop fs args self' f' next = ok out →
      DependencyEnginePost history W source names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun replay result => DependencyManyEvidence history W source a xs i.val replay result) Δ' G') := by
    intro self' f' next G' Δ' a' hg hf hinv' hx hr hsc huse prefixCache prefixFlow hprefix hcall
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, cache2, flow2, hq2⟩ :=
      loop args self' f' next out hcall G' Δ' a' xs o hinv' prefixCache hr
        (readsVals_mono has hx) (by rw [hf.depth]; exact hsc _ ⟨hba, hbas⟩)
        (by rw [hf.depth]; exact hbas) (hf.allows huo) huse (readsVals_origins hg has huas)
    refine ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hinv2, hx.trans hx2, cache2, prefixFlow.trans flow2, fun r hrr => ?_⟩
    obtain ⟨b, hread, hsc2, huse2, hat2⟩ := hq2 r hrr
    refine ⟨b, hread, fun k hk => hsc2 k ⟨hsc k hk, hk.2⟩, huse2, ?_⟩
    have hp := hprefix.grow hg2.locals
    intro Δ'' hc ho hp' hs
    have path := hp Δ'' hc ho (hp'.trans hf2.extends_.params) (hs.trans hf2.scope)
    have tail := hat2 Δ'' hc ho hp' hs
    refine ⟨path.1.finish tail.1, ?_⟩
    intro root frameSupport functionSupport argumentsSupport
    have checkedPath := path.2 root frameSupport functionSupport argumentsSupport
    exact checkedPath.finish functionSupport argumentsSupport
      (tail.2 root frameSupport (checkedPath.result_support functionSupport) argumentsSupport)
  dsimp only [Proof.Core.apply_many_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hslot := view_val_slot (names := names) hv hn
    obtain ⟨s, hstep, h⟩ := bind_eq_ok h
    have nonlam : ∀ (r : core.result.Result nbe.V nbe.Failure) self1 arg b,
        Proof.Core.apply fs self f arg = ok (r, self1) →
        ReadsVal (Rd.ofEngine names self) arg b → xs[i.val]? = some b →
        (G.handles.val arg).Refines o →
        (match r with
        | .Ok val => do
          let i2 ← i + 1#usize
          ok (Sum.inl (self1, val, i2))
        | .Err _ => ok (Sum.inr (r, self1))) = ok s →
        DependencyEnginePost history W source names G Δ self out
          (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
            (fun replay result => DependencyManyEvidence history W source a xs i.val replay result) Δ' G') := by
      intro r self1 arg b happ hb hbi hub hs
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, hq1⟩ :=
        applyFn self f arg _ happ G Δ a b hinv cache ha hb hba
          (hbas b (List.mem_of_getElem? hbi)) (huf _ huo) (hub _ huo)
      have hop : (G.pairOrigin f arg).Refines o := LocalOrigin.Refines.join huf hub
      cases r with
      | Err err =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨next, hnext, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hnext' : next.val = i.val + 1 := by
          have ht := UScalar.add_equiv i 1#usize
          rw [hnext] at ht
          exact ht.2.1
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq1 val rfl
        apply finish self1 val next G1 Δ1 c hg1 hf1 hinv1 hx1 hc
          (fun k hk => hscc k ⟨hk.1, hk.2 b (List.mem_of_getElem? hbi)⟩)
          (huc.trans hop) cache1 flow1 ?_ h
        intro Δ'' hcur ho hp hs
        rw [hnext']
        have checked := (hatc.restrict hop) Δ'' hcur ho hp hs
        refine ⟨.next hbi checked.1 .done, ?_⟩
        intro root frameSupport functionSupport argumentsSupport
        exact .next hbi (checked.2 root frameSupport functionSupport
          (argumentsSupport _ (List.mem_of_getElem? hbi))) .done
    cases node with
    | Lam d env body =>
      obtain ⟨τ, rfl, hτ⟩ := ha.lam_inv hslot
      obtain ⟨hol, hfree⟩ := hinv.handles.lam_parts hslot
      obtain ⟨⟨⟨env1, body1, next⟩, self1⟩, henter, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G1, hg1, hinv1, hx1, τ', hτ', hscτ', huτ', b, hbi, hpath⟩ :=
        enter_lams_spec henter hinv hτ has huo (hol.trans huf) huas
          (fun hf => huf.ne_independent (hfree hf))
      have hobody : (G1.termOrigin W Δ env1 body1).Refines o :=
        LocalOrigin.Refines.join huτ' (termOrigin_refines huo
          (fun hf => huf.ne_independent (hfree (hpath.free_body hf))))
      have cache1 := cache.mono hx1.toStoreExtends hg1
        (congrArg Prod.fst (enter_lams_support_tables henter))
      obtain ⟨⟨r, self2⟩, heval, hstep⟩ := bind_eq_ok hstep
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, cache2, flow2, hq2⟩ :=
        evaluate self1 env1 body1 _ heval G1 Δ τ' hinv1 cache1 hτ'
          (hscτ' _ hba hbas) (huτ' _ huo)
          (hpath.scoped (hinv.termScopes.closures f _ hslot (huf _ huo)).2)
      cases r with
      | Err err =>
        cases Result.ok_injective hstep
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf2, hinv2, hx1.trans hx2, cache2, flow2, fun _ h => by cases h⟩
      | Ok val =>
        cases Result.ok_injective hstep
        obtain ⟨c, hc, hscc, huc, hatc, depC⟩ := hq2 val rfl
        apply finish self2 val next G2 Δ2 c (hg1.trans hg2 hx1) hf2 hinv2 (hx1.trans hx2) hc
          (fun k hk => hscc k (hscτ' k hk.1 hk.2)) (huc.trans hobody) cache2 flow2 ?_ h
        intro Δ'' hcur ho hp hs
        obtain ⟨v, hv, hprefix⟩ := hpath.prefix ((hatc.restrict hobody) Δ'' hcur ho)
        refine ⟨.next hbi (.beta hv) hprefix, ?_⟩
        intro root frameSupport functionSupport argumentsSupport
        obtain ⟨domainSupport, captures, bodySupport⟩ := functionSupport.lam_parts
        have argumentSupport := argumentsSupport _ (List.mem_of_getElem? hbi)
        have entered := EnterArgs.dependency_support matching termsWF hpath
          (captures.capture_push argumentSupport) bodySupport argumentsSupport
        have bodyCheck := (depC.restrict hobody) root Δ'' hcur ho frameSupport entered.1 entered.2
        obtain ⟨fn, evaluated, applications⟩ := EnterArgs.dependency_prefix matching termsWF hpath
          (captures.capture_push argumentSupport) bodySupport argumentsSupport bodyCheck
        exact .next hbi (scoped_beta functionSupport argumentSupport evaluated) applications
    | _ =>
      obtain ⟨arg, harg, hstep⟩ := bind_eq_ok hstep
      have hargi : args.val[i.val]? = some arg := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at harg
        split at harg
        · simp at harg
        · rename_i x hx
          cases Result.ok_injective harg
          exact hx
      obtain ⟨b, hbi, hb⟩ := readsVals_index has i.val arg hargi
      obtain ⟨⟨r, self1⟩, happ, hstep⟩ := bind_eq_ok hstep
      exact nonlam r self1 arg b happ hb hbi (huas arg (List.mem_of_getElem? hargi)) hstep
  · cases Result.ok_injective h
    have hge : xs.length ≤ i.val := by
      rename_i hge
      have hlen := has.length_eq
      have hlen' : (Slice.len args).val = args.val.length := by simp [Slice.len]
      simp only [UScalar.lt_equiv] at hge
      rw [hlen'] at hge
      omega
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, cache, .refl _ _ _, fun r hr => ?_⟩
    cases hr
    refine ⟨a, ha, fun _ hk => hk.1, huf, fun replay _ _ _ _ => ?_⟩
    dsimp only [DependencyManyEvidence]
    simp only [List.drop_eq_nil_iff.mpr hge, appElims, List.map_nil]
    refine ⟨.elimsNil, fun root frameSupport functionSupport _ => ?_⟩
    exact .elimsNil frameSupport (supported_apply_elims functionSupport (by simp) functionSupport)


/-- Entry-point application starts the companion value loop at its first
argument while retaining every value of the supplied argument slice. -/
def DependencyApplyManySemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (applyArgs : nbe.Engine → nbe.V → Slice nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self fn args out, applyArgs self fn args = ok out →
    ∀ ghost frame fnValue arguments origin, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) fn fnValue →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val arguments →
      fnValue.Below frame.depth → (∀ argument ∈ arguments, argument.Below frame.depth) →
      origin.Allows frame → (ghost.handles.val fn).Refines origin →
      (∀ argument ∈ args.val, (ghost.handles.val argument).Refines origin) →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost => ValOut
          (fun k => fnValue.Below k ∧ ∀ argument ∈ arguments, argument.Below k) origin
          (fun replay result => DependencyManyEvidence history W source fnValue arguments 0 replay result)
          laterFrame laterGhost)

/-- Batched application delegates to the actual companion loop at index zero. -/
theorem apply_many_dependency_body {history W names fs}
    (loop : DependencyManySemantics history W source names (Proof.Core.apply_many_loop fs)) :
    DependencyApplyManySemantics history W source names (Proof.Core.apply_many (Proof.Core.body fs)) := by
  intro self fn args out called
  simpa only [show (0#usize : Usize).val = 0 from rfl] using loop args self fn 0#usize out called


end Kernel.Proof.ModelConstruction
