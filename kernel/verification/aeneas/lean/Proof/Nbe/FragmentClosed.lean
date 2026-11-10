import Proof.Nbe.FragmentBody
import Proof.Nbe.FragmentRun

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The closed fragment

**What it proves** (`fragment_closes`). Over a ghost trace of recorded
derivations, every obligation of the fragment holds at every instance of the
support order, under every designation map, level bound and pair of
valuations binding the designations, given the steps of four hypothesis
families. The obligations are:
- **link interpretation** (`ProvInterpT`): linked complete codes that are not λ
  types denote equally, the source at the source valuation;
- **type coherence** (`TypeCohT`): recorded value types of a link's endpoints,
  up to tag variants, mean equally through recorded Π-only certificates;
- **inference coherence** (`InferCohT`): two recorded inferences of one
  occurrence under linked captures give types meaning equally;
- **body coherence** (`BodyCoherenceT`): a closure body's generic inference,
  its actual evaluation and an infer-only value type of the result give types
  meaning equally.

**Boundary.** Terms are fragment terms (`FragTerm`): bound variables, λs whose
domains are bound variables or sorts (`FragDom`) and whose bodies are again
such terms (`FragUnder`), and applications of bound variables to bound
variables at the top of a closure body. Reflexive links and body coherence's
generic captures are fragment values (`FragVal`): sorts, rigid variables of
fragment values' types, and closures of fragment λs over fragment values. An
application occurrence's function cells are fragment values (`AppFunFrag`), so
no variable of Π type is applied. Certificates of the coherence kinds are Π
certificates (`ViewCert.NoInst`); a Π certificate's binder type may differ from
its domain through a recorded conversion (`BinderConvT`). Designations are
binders, the valuations relating the binders' types (`BinderTypes`).

**Hypothesis families.** Conversion soundness (`ConvInterpT`), uniqueness of
value types (`TypeJoinT`), the soundness of full inference and
instantiation (`InferSoundT`, `InstSoundT`), origin–observation coherence
(`OriginCohT`), and evaluation and weak-head soundness (`EvalSoundT`,
`WhnfSoundT`) enter as steps: at an instance and a
valuation, the family's claim from every obligation and family strictly
below the instance, under every designation map, bound and valuations
(`FragBelow`). A family's step is a later case of the same induction.

**The order.** Instances are ordered by their roots' support, then the
kind's rank (`supportOrder`). Every call the obligations make is strictly
below in support, dropping a typing node, a generic inference node or an
inference node: the application body's child drops the parent's generic
inference, which is where an additive rank fails
(`app_rank_fails`, `RankObstruction.lean`). Link interpretation calls no other kind
(`ProvInterpT.step`). The one step at equal support on record,
interpretation → run soundness (`linkRun_le`), is not taken inside the
fragment.

**Constraints on future steps.** Conversion soundness and uniqueness of value
types have the lowest rank, so their steps call the obligations only strictly
below in support.

**The full theorem's items.** Applying a variable of Π type, whose neutral
results are typed by instantiating the variable's type across the two
valuations (the README's item on applying a variable of Π type). Infer-only
applications under a λ, whose argument typing, function-type certificate and
weak-head soundness come from the earlier full check, the inference coherence
carrying it, and `WhnfSound` (`FragmentInfer.lean`). Domains that are
arbitrary terms, whose evaluation links need evaluation soundness of arbitrary
terms. -/

universe v

variable {V : Type v} [SetTheory V]

/-- Every obligation and hypothesis family strictly below instance `o`. -/
def FragBelow (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (cert : CVal → Prop) (o : SupInst) : Prop :=
  ∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o'

/-- **Body coherence's step**: a bound variable, a λ or an application. -/
theorem BodyCoherenceT.step {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : FragBelow W R Δ tr cert o) (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) :
    BodyCoherenceT W R Δ tr arg M K θs θ o := by
  intro hb hbt hK hMK σg σa b g ps sc bt r τ S ng ne nv κbt κτ Sbt Sτ X Y hfrag hsg hcg hgv hca hl hg he hv
    hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ hdg hdv hdc hdc' ho hX hY
  cases hfrag with
  | under hu =>
    cases hu with
    | bound hn =>
      exact BodyCoherenceT.var_case IH hb hbt hK hMK hn (.under (.bound hn)) hsg hcg hgv hca hl hg he hv hκbt hκτ
        hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ hdg hdv hdc hdc' ho hX hY
    | lam hn hd hbody =>
      exact BodyCoherenceT.lam_case IH hR hcert hW hΔc hfr hb hbt hK hMK hn (.under (.lam hn hd hbody)) hsg hcg hgv
        hca hl hg he hv hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ hdg hdv hdc hdc' ho hX hY
  | app hn hf ha =>
    exact BodyCoherenceT.app_case IH hb hbt hK hMK hn hf ha hcg hgv hca hl hg he hv hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁
      hw₂ hdg hdv hdc hdc' ho hX hY

/-- **The closed fragment holds at every instance**, given the hypothesis
families' steps. -/
theorem fragment_closes {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c) (hW : WorldComplete W)
    (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hconv : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, ConvInterpT W R Δ tr θ cert o)
    (hjoin : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, TypeJoinT W R Δ tr θ cert o)
    (hinfer : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, InferSoundT W R Δ tr θ o)
    (hinst : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, InstSoundT W R Δ tr θ o)
    (horigin : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, OriginCohT W R Δ tr θ o)
    (heval : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, EvalSoundT W R Δ tr θ o)
    (hwhnf : ∀ o, FragBelow W R Δ tr cert o → ∀ θ, WhnfSoundT W R Δ tr θ o) :
    ∀ o arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o :=
  fragment_of_steps fun o IH _ _ _ θs θ =>
    { interp := ProvInterpT.step hR hfr
      typeCoh := TypeCohT.of_linkClaims IH fun hb hbt hK hMK _ _ _ p =>
        (TypeCohT.of_link hR hcert hW hΔc hfr hb hbt hK hMK p).1
      inferCoh := InferCohT.step IH hR hcert hW hΔc hfr
      body := BodyCoherenceT.step IH hR hcert hW hΔc hfr
      conv := hconv o IH θ
      convSource := hconv o IH θs
      typeJoin := hjoin o IH θ
      typeJoinSource := hjoin o IH θs
      infer := hinfer o IH θs
      inst := hinst o IH θs
      originCoh := horigin o IH θs
      eval := heval o IH θs
      whnf := hwhnf o IH θs }

end Kernel.Proof.Nbe
