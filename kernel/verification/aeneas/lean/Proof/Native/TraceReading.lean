import Proof.Native.ExprTraceGraph

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Name coherence and the two independently read universe-binder lists of
a declaration comparison. Coherence is established by name interning; the
lists bind their mathematical names by position. -/
structure BoundInputs (m : native.Match) (ps qs : List Name) : Prop where
  actualNames : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b
  referenceNames : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
    Spec.CNameReads m.reference.input.env b nm → a = b
  params : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps
  referenceParams : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs
  actualStorage : Spec.ArenaWF m.env.name_keys
  referenceStorage : Spec.ArenaWF m.reference.input.env.name_keys
  storage : MatchStorage m

/-- Matcher state growth retains all bound-reading inputs. -/
theorem BoundInputs.frame {m out : native.Match} {ps qs} (h : BoundInputs m ps qs)
    (hf : MatchFrame m out) : BoundInputs out ps qs := by
  rcases hf with ⟨ha, he, hr, hp, hq⟩
  exact ⟨by simpa only [he] using h.actualNames, by simpa only [hr] using h.referenceNames,
    by simpa only [he, hp] using h.params, by simpa only [hr, hq] using h.referenceParams,
    by simpa only [he] using h.actualStorage, by simpa only [hr] using h.referenceStorage, h.storage.frame ⟨ha, he, hr, hp, hq⟩⟩

/-- A finite expression trace preserves its two readings under the common
positional universe arguments, from locally checked input memo graphs. -/
theorem ExprTrace.reads {m out : native.Match} {a b : U32} (ht : ExprTrace m a b out)
    {ps qs : List Name} (hi : BoundInputs m ps qs)
    (hg : ExprGraphOpen m []) (hl : LevelGraphOpen m []) {A B : Expr}
    (ha : Spec.ExprReads m.actual m.env Spec.noLocals a A)
    (hb : Spec.ExprReads m.reference.input.t m.reference.input.env Spec.noLocals b B)
    (us : List Level) (hu : us.length = ps.length) :
    A.instantiateLevelParams ps us = B.instantiateLevelParams qs us := by
  obtain ⟨hout, hlout⟩ := ht.graph hi.storage [] hg hl
  have he : ExprGraph out (cacheKeys out.expressions) (cacheKeys out.levels) :=
    fun p q hm => hout p q hm (by simp)
  have hle : LevelGraph out (cacheKeys out.levels) := fun p q hm => hlout p q hm (by simp)
  have hi' := hi.frame ht.growth.1.frame
  rcases ht.growth.1.frame with ⟨hactual, henv, href, hparams, hrefparams⟩
  exact he.reads hle hi'.actualStorage hi'.referenceStorage hi'.actualNames hi'.referenceNames hi'.params hi'.referenceParams
    (by simpa only [henv, hactual] using ha) (by simpa only [href] using hb)
    ht.growth.2 us hu

end Kernel.Proof.Native
