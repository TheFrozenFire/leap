import Layered.Check.WorkerCertificate
import Layered.Check.ParseSoundness

/-! Metalean typing and environment extension for the derivations returned by a worker. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Layered.Nbe Layered.Nbe.Sound

namespace Layered.Check

theorem DeclDerivesCert.metalean_sound {W : World} {g : GenContextC} {d : env.Decl}
    {value : Option U32} {thm : Bool} (cert : DeclDerivesCert W d value thm)
    (known : GenKnownMatch W g) : DeclMetaleanSound W g d value thm := by
  obtain ⟨Δ, τ, u, empty, safe, params, inferred, sort, prop, checked⟩ := cert
  intro L agree ps safeL
  obtain ⟨lv, ty, den, tele, typing, prop', unique, values⟩ :=
    closedDerivations_metalean_sound known empty safe inferred sort prop checked L agree (ps.trans params.symm) safeL
  refine ⟨lv, ty, den, tele, typing, prop', .snoc L.hE (.«axiom» ⟨lv, typing⟩), unique, ?_⟩
  intro v hv
  obtain ⟨body, denV, teleV, typingV, uniqV⟩ := values v hv
  exact ⟨body, denV, teleV, typingV, .snoc L.hE (.«def» ⟨lv, typing⟩ typingV),
    .snoc L.hE (.«opaque» typingV ⟨lv, typing⟩), uniqV⟩

end Layered.Check
