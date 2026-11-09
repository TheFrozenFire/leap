import Proof.Nbe.Contracts
import Proof.Nbe.ReductionSpines
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.NeedsBR

/-- Applying stored eliminations preserves their common origin and scope bounds. -/
def ApplyElimsSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self v (els : Slice nbe.Elim) out, Proof.Core.apply_elims fs self v els = ok out →
    ∀ G Δ a es key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      List.Forall₂ (Reads (Rd.ofEngine names self) .elim) els.val es →
      ScopedBy key a → (∀ k, key k → CElim.BelowAll k es) →
      UsableBy o (G.handles.val v) → ElimsOrigins G.handles o els.val → key Δ.depth → o.Allows Δ →
      EnginePost W names G Δ self out
        (fun d g => ValOut key o (fun d' r => Derives W d' (.applyElims a es r)) d g)

/-- A boolean binder callback relates its captured value to the fresh argument. -/
def BinderBoolContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → Prop)
    (f : nbe.V → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ P self x out, f P (self, x) = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) P a →
      ReadsVal (Rd.ofEngine names self) x b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ P → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun d g _ r => r = true →
        AtOrigin g (G.pairOrigin P x) d fun d' => rel d' a b)

/-- The binder helper preserves the invariant and invokes its callback at a fresh rigid variable.
This is the allocation helper obligation used by Reduction's binder test. -/
def UnderBoolSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (inst : core.ops.function.FnOnce nbe.V (nbe.Engine × nbe.V)
      (core.result.Result Bool nbe.Failure × nbe.Engine))
    (rel : Ctx → CVal → CVal → Prop), BinderBoolContract W names rel inst.call_once →
    ∀ self dom P out, nbe.Engine.under inst self dom P = ok out →
    ∀ G Δ a D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) P a →
      ReadsVal (Rd.ofEngine names self) dom D → a.Below Δ.depth → D.Below Δ.depth →
      G.UsableVal Δ P → G.UsableVal Δ dom →
      EnginePost W names G Δ self out (fun d g _ r => r = true →
        AtOrigin g (G.pairOrigin P dom) d fun d' =>
          ∃ k, a.Fresh k ∧ D.Fresh k ∧ rel d' a (.rigidVar k D))

/-- Universe-substitution roots at matching declaration arity preserve the engine invariant and are independent empty environments. -/
def SubstRootSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n levels out, nbe.Engine.subst_root self n levels = ok out →
    ∀ G Δ us d, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
      W.decl n = some d → d.params.length = us.length →
      EnginePost W names G Δ self out (fun _ g R root =>
        EnvRep R root (CEnv.root d.params us) ∧ g.handles.env root = .independent)

/-- Installed definition syntax has no free locals in the engine's frozen term view. -/
def DefinitionSyntaxSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self G Δ n d value hints, Inv W G Δ names self → W.decl n = some d →
    d.kind = .Definition value hints → ¬ HasFree W value

/-- Level-list comparison preserves the invariant and identifies equal level readings. -/
def LevelsEqSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self al bl out, nbe.Engine.levels_eq self al bl = ok out →
    ∀ G Δ us vs, Inv W G Δ names self →
      (Rd.ofEngine names self).LvlsReads al us → (Rd.ofEngine names self).LvlsReads bl vs →
      EnginePost W names G Δ self (.Ok out.1, out.2) (fun _ _ _ b => b = true → us = vs)

/-- Constant interning returns an independent named constant and preserves the engine invariant. -/
def ConstantSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n levels out, nbe.Engine.constant self n levels = ok out →
    ∀ G Δ us, Inv W G Δ names self → (∃ nm, Spec.CNameReads self.env n nm) →
      (Rd.ofEngine names self).LvlsReads levels us →
      EnginePost W names G Δ self (.Ok out.1, out.2)
        (fun d g => ValOut (fun _ => True) .independent (fun _ a => W.Named n us a) d g)

/-- Applying an argument slice preserves the common scope and origin. -/
def ApplyManySpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self v (args : Slice nbe.V) out, Proof.Core.apply_many fs self v args = ok out →
    ∀ G Δ a codes key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ScopedBy key a → UsableBy o (G.handles.val v) →
      ArgsIn (Rd.ofEngine names self) G key o args.val codes → key Δ.depth → o.Allows Δ →
      EnginePost W names G Δ self out (fun d g =>
        ValOut key o (fun d' r => Derives W d' (.applyElims a (appElims codes) r)) d g)

/-- The nonrecursive-structure reader recognizes the world's declaration metadata. -/
def NonrecStructureSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self G Δ n, Inv W G Δ names self →
    ∀ b, nbe.View.nonrec_structure
      ⟨self.t, self.s, self.nodes, self.meta, self.env, self.locals.deref, self.known⟩ n = ok b →
      b = true → NonrecStructure W n

/-- Installed constructor field counts fit the projection-index representation. -/
def ConstructorFieldsBound (W : World) : Prop :=
  ∀ n d parent params fields, W.decl n = some d → d.kind = .Constructor parent params fields →
    fields.val ≤ U32.max

/-- Structurally matching worlds retain the installer's representable constructor-field counts. -/
theorem constructorFieldsBound_of_matching {W names engine}
    (matching : StructuralWorldMatches W names engine) : ConstructorFieldsBound W := by
  intro handle declaration parent params fields found kind
  obtain ⟨raw, present, reading⟩ := matching.declLookup found
  exact matching.constructorFields handle raw present parent params fields (reading.kind.symm.trans kind)

end Kernel.Proof.Nbe.NeedsBR
