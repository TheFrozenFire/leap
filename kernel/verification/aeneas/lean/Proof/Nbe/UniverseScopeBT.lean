import Proof.Nbe.LocalContext

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A target frame preserves local readings and supports every universe level
supported by the source frame. -/
structure ScopeSupports (Δ Δ' : Ctx) : Prop where
  locals : LocalsExtend Δ Δ'
  levels : ∀ u, Δ.Allows u → Δ'.Allows u

/-- Checking in a selected scope keeps its parameters in both frames. -/
theorem ScopeSupports.rescope {Δ Δ'} (h : ScopeSupports Δ Δ') (ps sc) :
    ScopeSupports (Δ.rescope ps sc) (Δ'.rescope ps sc) :=
  ⟨h.locals, fun _ hu => hu⟩

/-- Grade-conditional level checks persist under universe support. -/
theorem ScopeSupports.allowsIf {Δ Δ'} (h : ScopeSupports Δ Δ') {g : Grade} {u}
    (hu : g = .full → Δ.Allows u) : g = .full → Δ'.Allows u :=
  fun hg => h.levels _ (hu hg)

/-- Constant safety and its universe-argument checks persist together. -/
theorem ScopeSupports.checksIf {Δ Δ'} (h : ScopeSupports Δ Δ') {g : Grade} {d : DeclInfo}
    {us : List Lvl} (hu : g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) :
    g = .full → d.Safe ∧ ∀ u ∈ us, Δ'.Allows u :=
  fun hg => ⟨(hu hg).1, fun u hm => h.levels u ((hu hg).2 u hm)⟩

/-- Every judgment, including full inference and value typing, persists when
the target frame supports the source's level checks and local readings. -/
theorem Derives.scope_support {W Δ f} (h : Derives W Δ f) :
    ∀ {Δ'}, ScopeSupports Δ Δ' → Derives W Δ' f := by
  induction h
  all_goals
    intro Δ' hx
    apply_case_rule Derives
  all_goals
    first
    | assumption
    | apply_hyp_to hx
    | apply_hyp_to (hx.rescope _ _)
    | exact hx.locals _ _ ‹_›
    | exact hx.allowsIf ‹_›
    | exact hx.checksIf ‹_›
    | exact hx.levels _ ‹_›
    | (intro hc; apply_hyp_to hc hx)

/-- Adding universe parameters preserves every supported level. -/
theorem Ctx.Allows.params_mono {Δ Δ' : Ctx}
    (hp : ∀ p ∈ Δ.params, p ∈ Δ'.params) {u} (hu : Δ.Allows u) : Δ'.Allows u := by
  intro φ ψ hφψ
  exact hu φ ψ (fun p hm => hφψ p (hp p hm))

/-- Judgments persist when local declarations persist and universe parameters
are added, at any checking depth or scope identity. -/
theorem Derives.params_mono {W Δ Δ' f} (h : Derives W Δ f)
    (hl : LocalsExtend Δ Δ') (hp : ∀ p ∈ Δ.params, p ∈ Δ'.params) : Derives W Δ' f :=
  h.scope_support ⟨hl, fun _ hu => hu.params_mono hp⟩

/-- A judgment checked with no universe parameters replays at any parameters
and checking-scope identity, keeping the frame's local declarations. -/
theorem Derives.rescope_of_empty {W} {Δ : Ctx} {f sc} (h : Derives W (Δ.rescope [] sc) f)
    (ps sc') : Derives W (Δ.rescope ps sc') f :=
  h.params_mono (fun _ _ hl => hl) (by simp [Ctx.rescope])

end Kernel.Proof.Nbe
