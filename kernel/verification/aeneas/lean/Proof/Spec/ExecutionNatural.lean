import Proof.Spec.ExecutionCodes
import Proof.Spec.ExecutionValue
import Proof.Nbe.ReductionNat

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe
universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The complete support of a numeral-recognition judgment is its input. -/
private theorem supported_asNat {input k}
    (support : Supported source allowed (.value input)) :
    Supported source allowed (.form (.asNat input k)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_singleton] at member
  subst child
  exact support

private theorem supported_whnf {input result}
    (inputSupport : Supported source allowed (.value input))
    (resultSupport : Supported source allowed (.value result)) :
    Supported source allowed (.form (.whnf input result)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rfl
  · exact inputSupport
  · exact resultSupport

private theorem scoped_whnf_trans_aux {W frame form}
    (derived : ScopedDerives W source allowed frame form) :
    match form with
    | .whnf input middle => ∀ result, ScopedDerives W source allowed frame (.whnf middle result) →
        ScopedDerives W source allowed frame (.whnf input result)
    | _ => True := by
  induction derived <;> try trivial
  case whnfRefl => exact fun _ tail => tail
  case whnfStep step more frameSupport formSupport ihStep ihMore =>
    intro result tail
    exact .whnfStep step (ihMore result tail) frameSupport
      (supported_whnf (formSupport.child (by simp [subjectChildren, formSubjects]))
        (tail.formSupport.child (by simp [subjectChildren, formSubjects])))

private theorem scoped_whnf_trans {W frame input middle result}
    (first : ScopedDerives W source allowed frame (.whnf input middle))
    (tail : ScopedDerives W source allowed frame (.whnf middle result)) :
    ScopedDerives W source allowed frame (.whnf input result) :=
  scoped_whnf_trans_aux first result tail

/-- Recognition composes scoped normalization with the same recognized code. -/
private theorem scoped_asNat_whnf {W frame input middle k}
    (reduced : ScopedDerives W source allowed frame (.whnf input middle))
    (recognized : ScopedDerives W source allowed frame (.asNat middle k)) :
    ScopedDerives W source allowed frame (.asNat input k) := by
  cases recognized with
  | asLit normalized frameSupport _ =>
    exact .asLit (scoped_whnf_trans reduced normalized) frameSupport
      (supported_asNat (reduced.formSupport.child (by simp [subjectChildren, formSubjects])))
  | asZero normalized known frameSupport _ =>
    exact .asZero (scoped_whnf_trans reduced normalized) known frameSupport
      (supported_asNat (reduced.formSupport.child (by simp [subjectChildren, formSubjects])))
  | asSucc normalized known tail frameSupport support =>
    exact .asSucc (scoped_whnf_trans reduced normalized) known tail frameSupport
      (supported_asNat (reduced.formSupport.child (by simp [subjectChildren, formSubjects])))

private theorem scoped_asNat_lit {W frame k}
    (frameSupport : Supported source allowed (.frame frame))
    (inputSupport : Supported source allowed (.value (.nat k))) :
    ScopedDerives W source allowed frame (.asNat (.nat k) k) :=
  .asLit (.whnfRefl frameSupport (supported_whnf inputSupport inputSupport)) frameSupport
    (supported_asNat inputSupport)

private theorem scoped_asNat_zero {W frame n us}
    (known : W.known.nat_zero = some n)
    (frameSupport : Supported source allowed (.frame frame))
    (inputSupport : Supported source allowed (.value (.neutral (.const n us .Constructor) []))) :
    ScopedDerives W source allowed frame (.asNat (.neutral (.const n us .Constructor) []) 0) :=
  .asZero (.whnfRefl frameSupport (supported_whnf inputSupport inputSupport)) known frameSupport
    (supported_asNat inputSupport)

private theorem scoped_asNat_succ {W frame n us predecessor k}
    (known : W.known.nat_succ = some n)
    (frameSupport : Supported source allowed (.frame frame))
    (inputSupport : Supported source allowed (.value (.neutral (.const n us .Constructor) [.app predecessor])))
    (tail : ScopedDerives W source allowed frame (.asNat predecessor k)) :
    ScopedDerives W source allowed frame (.asNat (.neutral (.const n us .Constructor) [.app predecessor]) (k + 1)) :=
  .asSucc (.whnfRefl frameSupport (supported_whnf inputSupport inputSupport)) known tail frameSupport
    (supported_asNat inputSupport)

/-- Numeral recognition retains dependency evidence on its actual input
code and the returned natural after accounting for the successor accumulator. -/
def DependencyAsNatLoopSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (recognize : nbe.V → nbe.Engine → U64 →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ value self successors out, recognize value self successors = ok out →
    ∀ ghost frame input, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) value input → input.Below frame.depth → ghost.UsableVal frame value →
      DependencyEnginePost history W source names ghost frame self out (fun laterFrame laterGhost _ output =>
        ∀ number, output = some number → ∃ k, Spec.NatReads number (k + successors.val) ∧
          AtOrigin laterGhost (ghost.handles.val value) laterFrame
            (fun replay => DependencyValueEvidence history W source input (.asNat input k) replay))

/-- Numeral recognition accounts for each successor traversed by the loop. -/
theorem as_nat_loop_dependency_body {history W names fs}
    (reduce : DependencyValueSemantics history W source names Form.whnf (Proof.Core.whnf fs))
    (loop : DependencyAsNatLoopSemantics history W source names (Proof.Core.as_nat_loop fs)) :
    DependencyAsNatLoopSemantics history W source names (Proof.Core.as_nat_loop (Proof.Core.body fs)) := by
  intro v self succs out h G Δ a hinv cache ha hb hu
  dsimp only [Proof.Core.as_nat_loop, Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg, hfg, hinv1, hx, cache1, flow1, hq⟩ := reduce self v _ hw G Δ a hinv cache ha hb hu
  cases r with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg, hfg, hinv1, hx, cache1, flow1, fun _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨b, hr, hsc, hus, hat⟩ := hq val rfl
    dsimp! at h
    suffices post : DependencyEnginePost history W source names G1 Δ1 en out (fun d g _ o =>
        ∀ n, o = some n → ∃ k, Spec.NatReads n (k + succs.val) ∧
          AtOrigin g (G1.handles.val val) d fun d' => DependencyValueEvidence history W source b (.asNat b k) d') by
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, cache2, flow2, hq2⟩ := post
      refine ⟨G2, Δ2, hg.trans hg2 hx, hfg.trans hfg2, hinv2, hx.trans hx2, cache2, flow1.trans flow2, fun o ho n hn => ?_⟩
      obtain ⟨k, hk, hat2⟩ := hq2 o ho n hn
      have hat1 := (dependency_value_atOrigin_grow hat hg2.locals).frameGrows hfg2
      refine ⟨k, hk, ?_⟩
      intro d hd hu hp hs
      obtain ⟨reduced, checkedReduce⟩ := hat1 d hd hu hp hs
      obtain ⟨recognized, checkedNat⟩ := hat2 d hd (hus d hu) hp hs
      refine ⟨asNat_whnf reduced recognized, ?_⟩
      intro root frameSupport inputSupport
      have reduction := checkedReduce root frameSupport inputSupport
      have middleSupport := reduction.formSupport.child (child := .value b)
        (by simp [subjectChildren, formSubjects])
      exact scoped_asNat_whnf reduction (checkedNat root frameSupport middleSupport)
    have finishNone (hret : out = (.Ok none, en)) : DependencyEnginePost history W source names G1 Δ1 en out
        (fun d g _ o => ∀ n, o = some n → ∃ k, Spec.NatReads n (k + succs.val) ∧
          AtOrigin g (G1.handles.val val) d fun d' => DependencyValueEvidence history W source b (.asNat b k) d') := by
      subst out
      exact ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _, cache1, .refl _ _ _,
        fun _ ho _ hn => by cases ho; cases hn⟩
    cases hr with
    | @nat _ i k hv hn =>
      obtain ⟨num, hnum, hk⟩ := hn
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok, lift,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, U32.cast_Usize_val_eq,
        alloc.vec.Vec.getElem?_Nat_eq, hnum, Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec] at h
      cases Result.ok_injective h
      refine ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _, cache1, .refl _ _ _,
        fun o ho n hn => ?_⟩
      cases ho
      cases hn
      exact ⟨k, by simpa [Spec.NatReads] using congrArg (· + succs.val) hk,
        fun _ _ _ _ _ => ⟨.asLit .whnfRefl, fun _ frameSupport inputSupport =>
          scoped_asNat_lit frameSupport inputSupport⟩⟩
    | @neutral _ head sp ch es hv hh hsp =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at h
      cases hh with
      | rigid ht =>
        dsimp! at h
        exact finishNone (Result.ok_injective h).symm
      | loc hl ht =>
        dsimp! at h
        exact finishNone (Result.ok_injective h).symm
      | @const c levels cl us hlevels =>
        cases cl <;> dsimp! at h
        all_goals try exact finishNone (Result.ok_injective h).symm
        simp only [option_u32_eq, bind_ok] at h
        by_cases hzall : some c = en.known.nat_zero ∧ sp = 0#u32
        · obtain ⟨hz, hzsp⟩ := hzall
          simp only [hz, hzsp, decide_true, ite_true, bind_ok] at h
          repeat' (first | dsimp! at h | simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, bind_ok] at h)
          cases Result.ok_injective h
          have hnil : es = [] := by
            rw [hzsp] at hsp
            cases hsp with
            | nil => rfl
            | snoc hne => exact absurd rfl hne
          subst es
          have hzero' : W.known.nat_zero = some c := by
            rw [hinv1.world.known]
            exact hz.symm
          refine ⟨G1, Δ1, GhostExtends.refl G1 _, FrameGrows.refl Δ1, hinv1, EngineExtends.refl _, cache1, .refl _ _ _,
            fun o ho n hn => ?_⟩
          cases ho
          cases hn
          exact ⟨0, by simp [Spec.NatReads], fun _ _ _ _ _ => ⟨.asZero .whnfRefl hzero', fun _ frameSupport inputSupport =>
              scoped_asNat_zero hzero' frameSupport inputSupport⟩⟩
        · split at h <;> rename_i hz
          all_goals try
            have hspne : sp ≠ 0#u32 := fun hs => hzall ⟨of_decide_eq_true hz, hs⟩
            rw [ite_eq_right hspne] at h
          all_goals
            repeat' (first | dsimp! at h | simp only [bind_ok] at h)
            split at h
            · rename_i hsucc
              obtain ⟨len, hlen, h⟩ := bind_eq_ok h
              split at h
              · rename_i hone
                obtain ⟨proj, hproj, h⟩ := bind_eq_ok h
                split at h
                · exact finishNone (Result.ok_injective h).symm
                · rename_i hnoproj
                  obtain ⟨succs', hsuccs, h⟩ := bind_eq_ok h
                  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                  obtain ⟨arg, harg, h⟩ := bind_eq_ok h
                  have hlen' := spine_len_spec hinv1.store.spines hsp hlen
                  have hproj' := (has_projections_spec hinv1.store.spines hsp hproj).mp (by simpa using hnoproj)
                  have hes : ∃ ca, es = [.app ca] := by
                    have hlength : es.length = 1 := by simpa [hone] using hlen'.symm
                    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlength
                    obtain ⟨ca, hca⟩ := hproj' e (by simp [he])
                    exact ⟨ca, by rw [he, hca]⟩
                  obtain ⟨ca, rfl⟩ := hes
                  obtain ⟨node, av, hne, hn, hp, he, hra⟩ := spine_reads_singleton hsp
                  have hargs' := args_singleton_spec hne hn hp he hargs
                  have harg' : arg = av := by
                    have hlist : args.data.slice.val = [av] := hargs'
                    simp [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
                      Slice.index_usize, hlist] at harg
                    exact harg.symm
                  subst arg
                  have hb' : ca.Below Δ1.depth := by
                    have hb0 := hsc _ hb
                    rw [hfg.depth]
                    exact hb0.2.1
                  have huse : G1.UsableVal Δ1 av := by
                    obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
                    have ho := hinv1.handles.slots val slot hs
                    rw [hsl] at ho
                    have hn0 := hinv1.handles.spines sp node hne hn
                    exact (hn0.2.2 av he).2 _ (ho.2.1 _ (hus _ (hfg.usable hu)))
                  obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, cache2, flow2, hq2⟩ :=
                    loop av en succs' out h G1 Δ1 ca hinv1 cache1 hra hb' huse
                  have hsuccs' : succs'.val = succs.val + 1 := by
                    have he := UScalar.add_equiv succs 1#u64
                    rw [hsuccs] at he
                    simpa using he.2.1
                  have hsuc : W.known.nat_succ = some c := by
                    rw [hinv1.world.known]
                    exact (of_decide_eq_true hsucc).symm
                  obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
                  have ho := hinv1.handles.slots val slot hs
                  rw [hsl] at ho
                  have href := ((hinv1.handles.spines sp node hne hn).2.2 av he).2.trans ho.2.1
                  refine ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, cache2, flow2, fun o ho n hn => ?_⟩
                  obtain ⟨k, hk, hatk⟩ := hq2 o ho n hn
                  exact ⟨k + 1, by simpa only [hsuccs', Nat.add_assoc, Nat.add_comm 1] using hk,
                    ((hatk.restrict href).mono fun _ evidence =>
                      ⟨.asSucc .whnfRefl hsuc evidence.1, fun root frameSupport inputSupport =>
                        scoped_asNat_succ hsuc frameSupport inputSupport
                          (evidence.2 root frameSupport (inputSupport.constructor_field (index := 0) (by simp)))⟩)⟩
              · exact finishNone (Result.ok_injective h).symm
            · exact finishNone (Result.ok_injective h).symm
    | lam hv he | pi hv he | lamType hv hd he | sort hv hl | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      cases Result.ok_injective hv1
      simp only [hv1, nbe.View.nat_value, hv2, bind_ok] at h
      exact finishNone (Result.ok_injective h).symm

/-- Numeral recognition with no accumulated successors retains the same
number and dependency-scoped derivation as its generated loop. -/
def DependencyAsNatSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (recognize : nbe.Engine → nbe.V →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self value out, recognize self value = ok out →
    ∀ ghost frame input, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) value input → input.Below frame.depth → ghost.UsableVal frame value →
      DependencyEnginePost history W source names ghost frame self out (fun laterFrame laterGhost _ output =>
        ∀ number, output = some number → ∃ k, Spec.NatReads number k ∧
          AtOrigin laterGhost (ghost.handles.val value) laterFrame
            (fun replay => DependencyValueEvidence history W source input (.asNat input k) replay))

/-- The generated entry point delegates to recognition at zero successors. -/
theorem as_nat_dependency_body {history W names fs}
    (loop : DependencyAsNatLoopSemantics history W source names (Proof.Core.as_nat_loop fs)) :
    DependencyAsNatSemantics history W source names (Proof.Core.as_nat (Proof.Core.body fs)) := by
  intro self value out called
  simpa using loop value self 0#u64 out called

end Kernel.Proof.ModelConstruction
