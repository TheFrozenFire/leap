module

public import ModuleTheory.Catalogue
public import ModuleTheory.References

/-! # Constant admission and retained constant steps at captures -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

variable {H : Type}

/-- A closed declaration operand reads using the table and cells at its site. -/
def ClosedReadAt (index : H → Nat) (W : TWorld) (c : Capture H) (ps : List H) (nd : ps.Nodup)
    (root : H) (e T : Expr W.ζ ps.length 0) : Prop :=
  TypedRead index W.E .all (TWorld.pubAt W c) c.cells.node c.cells.level ps nd .nil (fun _ => none) root e T

private theorem arityTele_nil {ζ : Sigs} {u v : Nat} (hlen : u = v) :
    arityTele hlen (LocalTele.nil : LocalTele ζ u 0 0) = .nil := by
  cases hlen
  rfl

/-- A relocated closed operand has the same typing under the head map. -/
theorem ClosedReadAt.placed {Ws Wt : TWorld} {φ : Placement → Placement}
    (m : WMor Ws Wt φ) (wf : EnvWF Wt.E) {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (tree : TreePlaced source.cells target.cells ρ root)
    (refs : TreeRefsPlaced φ ρ source target root)
    {ps : List Nat} {nd : ps.Nodup} (nd' : (ps.map ρ.name).Nodup)
    {e T : Expr Ws.ζ ps.length 0} (read : ClosedReadAt id Ws source ps nd root e T) :
    let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
    ClosedReadAt id Wt target (ps.map ρ.name) nd' (ρ.node root)
      (arityExpr len (e.mapHead m.ρ)) (arityExpr len (T.mapHead m.ρ)) := by
  have mapped := typedRead_placed m.env wf tree (refs.pub m) nd'
    (Ξ := .nil) (free := fun _ => none) .nil read
  dsimp only at mapped ⊢
  let len : ps.length = (ps.map ρ.name).length := (List.length_map _).symm
  change TypedRead id Wt.E .all (TWorld.pubAt Wt target) target.cells.node target.cells.level
    (ps.map ρ.name) nd' (arityTele len .nil) (fun _ => none) (ρ.node root)
    (arityExpr len (e.mapHead m.ρ)) (arityExpr len (T.mapHead m.ρ)) at mapped
  rw [arityTele_nil] at mapped
  exact mapped


/-- Constant steps bind the new head at the item's placement. An opaque row
can be replayed from its signature when the retained format erases its value. -/
noncomputable def StepConstAt (C : CaptureData Nat) (h : ModuleCut Nat)
    (o : Placement) (sigSite valueSite : ReadSite Nat) (sig : SignatureView Nat)
    (value : Option Nat) (isTheorem : Bool) (kind : ConstKind) (W₀ W₁ : TWorld) : Prop :=
  let sigCapture := capAt id C h o sigSite
  let valueCapture := capAt id C h o valueSite
  ∃ (nd : sig.params.Nodup) (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (entry : Entry W₀.ζ (.const kind sig.params.length)),
    ClosedReadAt id W₀ sigCapture sig.params nd sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A : .sort u) ∧ (isTheorem = true → u = .zero) ∧
    (match kind with
     | .axiom => value = none ∧ HEq entry (Entry.axiom A)
     | .def => ∃ v t, value = some v ∧ ClosedReadAt id W₀ valueCapture sig.params nd v t A ∧
         (W₀.E[.nil] ⊢ t : A) ∧ HEq entry (Entry.def A t)
     | .opaque => HEq entry (Entry.opaque A) ∧ ∀ v, value = some v →
         ∃ t, ClosedReadAt id W₀ valueCapture sig.params nd v t A ∧ (W₀.E[.nil] ⊢ t : A)) ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc (.const kind sig.params.length), HEq W₁.E (W₀.E.snoc entry) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext ([(o, .const kind sig.params.length (hζ ▸ Head.here))])



end Leap.ModuleTheory
