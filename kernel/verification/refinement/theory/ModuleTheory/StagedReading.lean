module

public import ModuleTheory.ReadingTransport
public import SessionTheory.Inductive.Coherence

@[expose] public section

/-! # Transport of a certified staged reading -/

set_option autoImplicit false

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement
open Leap.SessionTheory

namespace Leap.ModuleTheory

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}

/-- The placed tree retains the certified projection readings. Coherence at
the target stage supplies the universal conversion for that same tree. -/
theorem certifiedTypedRead_placed {r : HeadRen ζ₁ ζ₂} {ιB : IndSig}
    {I : Inductive ζ₁ ιB} {J : Inductive ζ₂ ιB}
    (hBase : EnvMap E₁ E₂ r)
    (baseSeed : r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
      (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs)
    (wfTarget : EnvWF E₂) (wellFormedBlock : InductiveBlockWF E₂ J)
    {K₁ : HeadRuleSet (ζ₁.snoc (.inductive ιB))} {K₂ : HeadRuleSet (ζ₂.snoc (.inductive ιB))}
    (hE : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive J)) (r.liftSelf (.inductive ιB)))
    (stageTarget : K₂ = stageFRules ∨ K₂ = stageCRules ∨ K₂ = stageR0Rules)
    (hK : MapsToHeadRen K₁ (r.liftSelf (.inductive ιB)) K₂)
    {next₁ : punitEnv.as ⟶ (E₁.snoc (.inductive I)).as}
    {next₂ : punitEnv.as ⟶ (E₂.snoc (.inductive J)).as}
    {a b : Cells Nat} {ρ : Reloc} {root : Nat}
    {B₁ : BindingTable Nat (E₁.snoc (.inductive I)) next₁}
    {B₂ : BindingTable Nat (E₂.snoc (.inductive J)) next₂}
    (placed : TreePlaced a b ρ root)
    (bindings : TreeBindingsPlaced a ρ root B₁ B₂ (r.liftSelf (.inductive ιB)))
    {ps : List Nat} {hn : ps.Nodup} (hm : (ps.map ρ.name).Nodup)
    {n m : Nat} {Ξ : LocalTele (ζ₁.snoc (.inductive ιB)) ps.length n m}
    {free : Nat → Option (Var n)}
    {t : Expr (ζ₁.snoc (.inductive ιB)) ps.length n}
    {T : Expr (ζ₁.snoc (.inductive ιB)) ps.length m}
    (ctx : CtxWFR (E₁.snoc (.inductive I)) K₁ Ξ.toCtx)
    (read : Leap.SessionTheory.TypedReadC id E₁ pre₁ I K₁ B₁ a.node a.level ps hn Ξ free root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := r.liftSelf (.inductive ιB)
    let Ξ' := arityTele hlen (localTeleMapHead extended Ξ)
    let t' := arityExpr hlen (t.mapHead extended)
    Leap.SessionTheory.TypedReadC id E₂ pre₂ J K₂ B₂ b.node b.level
      (ps.map ρ.name) hm Ξ' free (ρ.node root) t' (arityExpr hlen (T.mapHead extended)) := by
  dsimp only
  obtain ⟨reading, typing, context⟩ :=
    certifiedReadTyping_placed hBase baseSeed hE hK placed bindings hm ctx read
  exact Leap.SessionTheory.typedReadC_of_exprDenotesC id wfTarget wellFormedBlock stageTarget context reading typing

end Leap.ModuleTheory
