import Layered.Check.VerifierStart
import Layered.Check.VerifierBuilders

/-!
# The frame of the native verifier's builders

A step of the verifier (`Step`) privately extends its term store and extends its metadata arena.
Handles a builder returns are live in the store it returns (`Live`), and stay live along steps.
Every builder keeps the verifier state; a schema check keeps it when it succeeds, and on a refusal
the frame comes from `HoldsRefusalFrame`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The verifier state of a verifier's engine. -/
def VS (rows : U32 → Option env.Decl) (Δ : Ctx) (v : native.Verifier) : Prop :=
  ∃ G, VerifierState rows G Δ v.en

/-- A step of the verifier: the term store privately extends and the metadata arena extends. -/
structure Step (v w : native.Verifier) : Prop where
  src : StoreOK v.en.t.u.levels v.en.t.scope
  ext : TermsPrivExt v.en.t w.en.t
  metas : ArenaExtends v.en.t.scope.«meta» w.en.t.scope.«meta»

theorem VS.store {rows Δ} {v : native.Verifier} (h : VS rows Δ v) :
    StoreOK v.en.t.u.levels v.en.t.scope := by
  obtain ⟨_, s⟩ := h; exact s.store

theorem VS.base {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : TermsPrivExt v.en.t v.en.t := by
  obtain ⟨_, s⟩ := h; exact TermsPrivExt.of_base s.store s.levels s.inst

theorem Step.refl {rows Δ} {v : native.Verifier} (h : VS rows Δ v) : Step v v :=
  ⟨h.store, h.base, ArenaExtends.refl _⟩

theorem Step.trans {u v w : native.Verifier} (a : Step u v) (b : Step v w) : Step u w :=
  ⟨a.src, a.ext.trans b.ext, a.metas.trans b.metas⟩

/-- A handle of the verifier's term store. -/
def Live (v : native.Verifier) (x : U32) : Prop := x.val < arenaLen v.en.t.scope.nodes

theorem Live.lift {v w : native.Verifier} {x : U32} (h : Live v x) (g : Step v w) : Live w x :=
  Nat.lt_of_lt_of_le h (arenaLen_le_of_extends g.src.terms.nodesWF g.ext.1.terms.nodesWF g.ext.nodesExt)

theorem Live.raw {v : native.Verifier} {x : U32} (base : TermsPrivExt v.en.t v.en.t) (h : Live v x) :
    ∃ raw, RawTermDenotes (arenaCell v.en.t.scope.nodes) x raw :=
  base.1.terms.decodes x h

/-- The step and state of a builder whose result keeps the verifier's other engine fields. -/
theorem built_frame {rows Δ} {v w : native.Verifier} (hv : VS rows Δ v)
    (hen : w.en = {v.en with t := w.en.t}) (growth : TermsPrivExt v.en.t w.en.t)
    (metas : ArenaExtends v.en.t.scope.«meta» w.en.t.scope.«meta») : Step v w ∧ VS rows Δ w := by
  obtain ⟨G, s⟩ := hv
  refine ⟨⟨s.store, growth, metas⟩, G, ?_⟩
  rw [hen]
  exact (s.terms growth).1

/-- A refusal of a schema check privately extends the term store and the metadata arena. It is
stated for the verifier's engines (`VerifierState`: an empty metadata overlay, the `natFree` world),
and covers both kinds of refusal: a false verdict, and a failure read back by `diagnostic::verdict`. -/
def HoldsRefusalFrame (rows : U32 → Option env.Decl) : Prop :=
  ∀ {G Δ} {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32},
    VerifierState rows G Δ v.en →
    ty.val < arenaLen v.en.t.scope.nodes → lhs.val < arenaLen v.en.t.scope.nodes →
    rhs.val < arenaLen v.en.t.scope.nodes → (∀ p ∈ ctx.val, p.2.val < arenaLen v.en.t.scope.nodes) →
    native.Verifier.holds v ctx ty lhs rhs = ok (none, w) →
    TermsPrivExt v.en.t w.en.t ∧ ArenaExtends v.en.t.scope.«meta» w.en.t.scope.«meta»

end Layered.Check
