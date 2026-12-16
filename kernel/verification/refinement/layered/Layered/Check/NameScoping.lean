import Layered.Check.QuoteInv

/-!
# Names of Raw Terms Avoiding New Declarations

The declaration names a raw term mentions, and the transport of "avoids the names `S_new`" between raw
terms, term DAGs, engine locals and checker steps. Together with the free-local scoping of `Scoping`, a
term whose raw term avoids `S_new` and mentions only allowed locals is clean in a world that does not
declare `S_new` and whose builtins avoid it; quoting keeps both.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

section
variable {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

end

theorem LocalsScoped.add {nodes : scope_backend.Storage} {L : List (U32 × Option U32)}
    {F : Nat → Prop} {k : Nat} {ty : U32} {val : Option U32} (h : LocalsScoped nodes L F)
    (hk : L[k]? = some (ty, val)) (hty : RawScoped nodes ty (fun i => F i ∧ i < k))
    (hval : ∀ e, val = some e → RawScoped nodes e (fun i => F i ∧ i < k)) :
    LocalsScoped nodes L (fun i => F i ∨ i = k) := by
  intro k' ty' val' hk' hF'
  by_cases hFk : F k'
  · obtain ⟨h1, h2⟩ := h k' ty' val' hk' hFk
    have hm : ∀ i, (F i ∧ i < k') → (F i ∨ i = k) ∧ i < k' := fun i hi => ⟨.inl hi.1, hi.2⟩
    exact ⟨h1.mono (TermArenasExtend.refl _) hm, fun e he => (h2 e he).mono (TermArenasExtend.refl _) hm⟩
  · obtain rfl := hF'.resolve_left hFk
    rw [hk] at hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
    have hm : ∀ i, (F i ∧ i < k') → (F i ∨ i = k') ∧ i < k' := fun i hi => ⟨.inl hi.1, hi.2⟩
    exact ⟨hty.mono (TermArenasExtend.refl _) hm, fun e he => (hval e he).mono (TermArenasExtend.refl _) hm⟩
/-- A physical row edge survives a world with more rows and nodes. -/
theorem _root_.Layered.Nbe.CRowEdge.transfer {W W' : World} {n m : U32} (hdecl : ∀ d, W.decl n = some d → W'.decl n = some d)
    (hxn : ∀ e x, W.node e = some x → W'.node e = some x) (h : CRowEdge W n m) : CRowEdge W' n m := by
  cases h with
  | ty hd hc => exact .ty (hdecl _ hd) (cTermNames_sub hxn hc)
  | defVal hd hs hk hc => exact .defVal (hdecl _ hd) hs hk (cTermNames_sub hxn hc)
  | recRuleCtor hd hk hm => exact .recRuleCtor (hdecl _ hd) hk hm
  | recRuleRhs hd hk hm hc => exact .recRuleRhs (hdecl _ hd) hk hm (cTermNames_sub hxn hc)
  | ctorInduct hd hk => exact .ctorInduct (hdecl _ hd) hk
  | recInduct hd hk => exact .recInduct (hdecl _ hd) hk
  | indCtor hd hk hc => exact .indCtor (hdecl _ hd) hk hc
  | indAll hd hk hc => exact .indAll (hdecl _ hd) hk hc

theorem maskWorld_decl_some {W : World} {S : U32 → Bool} {n : U32} {d : DeclInfo}
    (h : (maskWorld W S).decl n = some d) : S n = false ∧ W.decl n = some d := by
  simp only [maskWorld] at h
  split at h
  · cases h
  · rename_i hs; exact ⟨by simpa using hs, h⟩


end Layered.Check
