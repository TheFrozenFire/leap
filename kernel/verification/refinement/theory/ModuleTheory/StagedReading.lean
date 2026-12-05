module

public import ModuleTheory.References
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

/-- The family-stage binding selected for a constructor operand follows
placement, including a failed family test that uses the predecessor route. -/
theorem certifiedFamilyRead_placed {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) (wf : EnvWF Wt.E) {ι : IndSig} {I : Inductive Ws.ζ ι}
    (blockWF : InductiveBlockWF Ws.E I)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (tree : TreePlaced source.cells target.cells ρ root)
    (refs : TreeRefsPlaced φ ρ source target root)
    {occS occT : Nat → Placement} (occ : ∀ s : Fin ι.nsorts, occT s.val = φ (occS s.val))
    {decor : IndBlockDecor (Ws.E.snoc (.inductive I)) .here}
    {B₁ : BindingTable Nat (Ws.E.snoc (.inductive I)) (Env.Prefix.trans Ws.pre (.step .refl))}
    {B₂ : BindingTable Nat (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (Env.Prefix.trans Wt.pre (.step .refl))}
    {famS famT : Nat → Fin ι.nsorts → Prop} {spellS spellT : Lean.Name → Fin ι.nsorts → Prop}
    (familyS : FamilyStageTableAt (TWorld.pubAt Ws source) I decor occS famS spellS B₁)
    (familyT : FamilyStageTableAt (TWorld.pubAt Wt target) (inductiveMapHead m.ρ I)
      (indBlockDecorMapHead (m.ρ.liftSelf (.inductive ι)) decor) occT famT spellT B₂)
    (fam : ∀ n, TreeDeclOperand source.cells root n → ∀ s, famT (ρ.decl n) s ↔ famS n s)
    (spell : ∀ k, TreeSpelling source.cells root k → ∀ s, spellT k s ↔ spellS k s)
    {ps : List Nat} {hs : ps.Nodup} (ht : (ps.map ρ.name).Nodup)
    {t T : Expr (Ws.ζ.snoc (.inductive ι)) ps.length 0}
    (read : TypedReadC id Ws.E Ws.pre I stageFRules B₁ source.cells.node source.cells.level
      ps hs .nil (fun _ => none) root t T) :
    let hlen : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    let extended := m.ρ.liftSelf (.inductive ι)
    TypedReadC id Wt.E Wt.pre (inductiveMapHead m.ρ I) stageFRules B₂ target.cells.node target.cells.level
      (ps.map ρ.name) ht .nil (fun _ => none) (ρ.node root)
      (arityExpr hlen (t.mapHead extended)) (arityExpr hlen (T.mapHead extended)) := by
  dsimp only
  have mapped : EnvMap (Ws.E.snoc (.inductive I)) (Wt.E.snoc (.inductive (inductiveMapHead m.ρ I)))
      (m.ρ.liftSelf (.inductive ι)) :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead m.ρ I)) m.env rfl
  have bindings := refs.family m occ rfl familyS familyT fam spell
  have placed := certifiedTypedRead_placed m.env m.seed wf (inductiveBlockWF_mapHead m.env blockWF)
    mapped (.inl rfl) (MapsToHeadRen.noRec_liftSelf m.ρ) (Ξ := .nil) tree bindings ht (by constructor) read
  have arityNil {u v : Nat} (h : u = v) :
      arityTele h (.nil : LocalTele (Wt.ζ.snoc (.inductive ι)) u 0 0) = .nil := by
    cases h
    rfl
  simpa only [localTeleMapHead, arityNil] using placed

/-- The expected constructor type uses the same permutation and
transported written-field telescope as the target decoration. -/
theorem submittedCtorType_placed {r : HeadRen ζ₁ ζ₂} {ι : IndSig} {I : Inductive ζ₁ ι}
    (env : EnvMap E₁ E₂ r) {decor : IndBlockDecor (E₁.snoc (.inductive I)) .here}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {type : Expr (ζ₁.snoc (.inductive ι)) ι.nlevels 0}
    (read : TypeEqR (E₁.snoc (.inductive I)) stageFRules .nil type
      (ctorHeadSpec (E₁.snoc (.inductive I)) .here s c Level.param
        (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type) :
    let J := inductiveMapHead r I
    let extended := r.liftSelf (.inductive ι)
    let target : IndBlockDecor (E₂.snoc (.inductive J)) .here := indBlockDecorMapHead extended decor
    TypeEqR (E₂.snoc (.inductive J)) stageFRules .nil (type.mapHead extended)
      (ctorHeadSpec (E₂.snoc (.inductive J)) .here s c Level.param
        (target.ctorPerm (.inl s) c) (target.srcFields (.inl s) c)).type := by
  dsimp only
  have mapped : EnvMap (E₁.snoc (.inductive I)) (E₂.snoc (.inductive (inductiveMapHead r I)))
      (r.liftSelf (.inductive ι)) :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive (inductiveMapHead r I)) env rfl
  have moved := typeEqR_mapHead mapped (MapsToHeadRen.noRec_liftSelf r) read
  rw [ctorHeadSpec_type_mapHead mapped] at moved
  exact moved

end Leap.ModuleTheory
