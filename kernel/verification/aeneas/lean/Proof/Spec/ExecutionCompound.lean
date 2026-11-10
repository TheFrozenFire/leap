import Proof.Spec.ExecutionProjection
import Proof.Spec.ExecutionApplication
import Proof.Spec.ExecutionClosures
import Proof.Spec.ExecutionLet

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
universe v
variable {V : Type v} {source : Reading V}

/-- Compound evaluation composes the actual application, let and projection
calls with closure allocation, retaining companion caches and frame support. -/
theorem eval_compound_dependency_body {history W names fs}
    (ordinary : CoreSpec W names fs) (matching : ReadingMatches W source)
    (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (application : DependencyEvalSemantics history W source names (Proof.Core.eval_app fs))
    (letLoop : DependencyLetSemantics history W source names (Proof.Core.eval_let fs))
    (project : DependencyProjectSemantics history W source names (Proof.Core.project fs)) :
    DependencyEvalSemantics history W source names (Proof.Core.eval_compound (Proof.Core.body fs)) := by
  intro self env e out called G Δ σ hinv cache henv hb hu hterms
  have expanded := called
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at expanded
  obtain ⟨view, hview, expanded⟩ := bind_eq_ok expanded
  obtain ⟨node, hnode, expanded⟩ := bind_eq_ok expanded
  have hn := hinv.world.terms view e node hview hnode
  cases node with
  | App f a => exact application self env e out expanded G Δ σ hinv cache henv hb hu hterms
  | Lam d b =>
    obtain ⟨expression, reading⟩ := world_term_reading matching termsWF hn
    exact eval_compound_closure_dependency_body ordinary matching hinv cache henv hb hu hterms reading
      (.inl ⟨_, _, hn⟩) called
  | Pi d b =>
    obtain ⟨expression, reading⟩ := world_term_reading matching termsWF hn
    exact eval_compound_closure_dependency_body ordinary matching hinv cache henv hb hu hterms reading
      (.inr ⟨_, _, hn⟩) called
  | Let type value body => exact letLoop self env value body out expanded G Δ σ e type hinv cache henv hb hu hterms hn
  | Proj n i s =>
    obtain ⟨⟨r, self1⟩, he, expanded⟩ := bind_eq_ok expanded
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, hq1⟩ :=
      evaluate self env s _ he G Δ σ hinv cache henv hb hu
        (hterms.sub hn (by simp [nodeChildren]))
    cases r with
    | Err err =>
      cases Result.ok_injective expanded
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨a, ha, hsc, huse, hat, depA⟩ := hq1 val rfl
      have hua : G1.UsableVal Δ1 val :=
        huse Δ1 (hf1.allows (LocalOrigin.join_allows hu (termOrigin_allows W Δ s)))
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, cache2, flow2, hq2⟩ :=
        project self1 val n i out expanded G1 Δ1 a hinv1 cache1 ha
          (by rw [hf1.depth]; exact hsc _ hb) hua (hinv1.projName hn)
      have ho : (G.termOrigin W Δ env s).Refines (G.termOrigin W Δ env e) :=
        LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
          ((termOrigin_subterm (fun hf => HasFree.sub hn (by simp [nodeChildren]) hf)).trans
            (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e)))
      have ho2 := huse.trans ho
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, cache2,
        flow1.trans flow2, fun v hv => ?_⟩
      obtain ⟨b, hb2, hsc2, hu2, hat2⟩ := hq2 v hv
      refine ⟨b, hb2, fun k hk => hsc2 k (hsc k hk), hu2.trans ho2, ?_, ?_⟩
      · have hat1 := (hat.restrict ho).grow hg2.locals
        apply AtOrigin.evidence (Δ := Δ2) (f := .eval σ e b) ?_ trivial
        intro replay current permitted parameters scope
        exact .proj hn
          (hat1 replay current permitted)
          (((hat2.restrict ho2) replay current permitted parameters scope).1)
      · have headDependency := (depA.restrict ho).grow hg2.locals
        apply DependencyEvalEvidence.of_atOrigin (frame := Δ2)
        intro replay current permitted parameters scope root frameSupport captures terms
        have subjectSupport := supported_node_child (child := s) matching termsWF hn (by simp [nodeChildren]) terms
        have subjectChecked := headDependency root replay current permitted frameSupport captures subjectSupport
        have ownerSupport := supported_projection_owner matching termsWF hn terms
        have projected := ((hat2.restrict ho2) replay current permitted parameters scope).2 root
          frameSupport (supported_eval_parts subjectChecked.formSupport).2.2 ownerSupport
        exact scoped_eval_projection hn captures terms subjectChecked projected
  | _ => simp at expanded

end Kernel.Proof.ModelConstruction
