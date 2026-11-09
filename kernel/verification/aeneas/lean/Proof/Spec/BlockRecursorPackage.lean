import Proof.Spec.BlockRuleReading
import Proof.Spec.BlockRecursorSplit

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local InstalledOrdinaryBlock Constructor ConstructorView Block mentionsLocal)

variable {W : Nbe.World}

namespace Pkg

variable (b : InstalledOrdinaryBlock W)

/-- The generated motive locals, in mutual order. -/
def motiveLocals : List Local := b.generation.motives.map (·.motive)

/-- The generated minor locals, in block constructor order. -/
def minorLocals : List Local := b.generation.minors.map (·.minor)

/-- The recursors' shared prefix: parameters, motives, minors. -/
def prefixLocals : List Local := params b ++ motiveLocals b ++ minorLocals b

/-- The readings of the recursors' shared prefix. -/
noncomputable def pre (acval : Name → (Name → Nat) → Term) (env : Env) (ψ : Name → Nat) : List Term :=
  readTele acval env (place (prefixLocals b) 0) 0 (prefixLocals b) ψ

/-- The position among the minors of member `c`'s constructor `j`: its position in block constructor order. -/
def minorIndex (c j : Nat) : Nat :=
  match (ctorsOf b c)[j]? with
  | some (ctor, _) => b.block.constructors.findIdx (·.signature.name == ctor.signature.name)
  | none => 0

end Pkg

theorem readTele_congr {acval : Name → (Name → Nat) → Term} {env : Env} {pairs₁ pairs₂ : List (Nat × Nat)}
    (ψ : Name → Nat) : ∀ (d : Nat) (xs : List Local),
      (∀ x ∈ xs, ∀ y, mentionsLocal y x.type = true → levelOf pairs₁ y = levelOf pairs₂ y) →
      readTele acval env pairs₁ d xs ψ = readTele acval env pairs₂ d xs ψ
  | _, [], _ => rfl
  | d, x :: xs, h => by
    simp only [readTele]
    rw [readAt_congr (h x (List.mem_cons_self ..)) d ψ,
      readTele_congr ψ (d + 1) xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

variable {b : InstalledOrdinaryBlock W} {acval : Name → (Name → Nat) → Term} {env : Env} {r : BlockReading}

theorem Pkg.prefixLocals_length :
    (Pkg.prefixLocals b).length = (Pkg.params b).length + (Pkg.names b).length + b.block.constructors.length := by
  have hm := b.generation.motivesChecked.length_eq
  have hc := b.generation.checked.constructors.length_eq
  have hmin := b.generation.minorsChecked.length_eq
  simp only [Pkg.prefixLocals, Pkg.motiveLocals, Pkg.minorLocals, List.length_append, List.length_map,
    List.length_zip, ← hc, Nat.min_self] at hmin ⊢
  rw [← hm, ← hmin, Pkg.names, Block.names, List.length_map]

/-- **The prefix holds the parameters and one motive per member.** -/
theorem Pkg.prefixLength (reading : BlockReadsPackage b acval env r) (ψ : Name → Nat) :
    r.nP + r.names.length ≤ (Pkg.pre b acval env ψ).length := by
  rw [Pkg.pre, readTele_length, Pkg.prefixLocals_length, reading.paramCount, reading.memberNames]
  omega

/-- **The prefix starts with the block's parameter readings.** -/
theorem Pkg.preParams (reading : BlockReadsPackage b acval env r) (ψ : Name → Nat) :
    (Pkg.pre b acval env ψ).take r.nP = r.params ψ := by
  have h0 : 0 < (Pkg.names b).length := by
    have := b.generation.checked.shape.1
    simp only [Pkg.names, Block.names, List.length_map]
    exact List.length_pos_iff.mpr this
  obtain ⟨i, tail, idx, u, -, hop, -⟩ := reading.indexReadings 0 h0
  obtain ⟨hnd, hsup⟩ := Opens.support hop (by simp)
  rw [reading.paramReadings, reading.paramCount, Pkg.pre, Pkg.prefixLocals, List.append_assoc,
    readTele_append, List.take_left' (readTele_length ψ 0 _), place_append]
  refine readTele_congr ψ 0 _ fun x hx y hy => ?_
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  have hs := hsup k x hk
  simp only [List.nil_append] at hs
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (hs.mentions y hy)
  obtain ⟨m, hm⟩ := List.getElem?_of_mem (List.mem_of_mem_take hz)
  have hnd' : ((Pkg.params b).map Local.id).Nodup := by simpa using hnd
  have hl := lookup_place (base := 0) hnd' hm
  simp only [levelOf, lookup_append_left hl, hl]

/-- **Every constructor's minor lies in the prefix.** -/
theorem Pkg.minorBound (reading : BlockReadsPackage b acval env r) :
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
      r.nP + r.names.length + Pkg.minorIndex b c j < (Pkg.pre b acval env ψ).length := by
  intro c hc j hj ψ
  rw [reading.constructors, List.length_map] at hj
  obtain ⟨⟨ctor, view⟩, hcv⟩ : ∃ p, (Pkg.ctorsOf b c)[j]? = some p := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts hcv
  have hctor : ctor ∈ b.block.constructors := (List.of_mem_zip hmem).1
  have hlt : Pkg.minorIndex b c j < b.block.constructors.length := by
    simp only [Pkg.minorIndex, hcv]
    exact List.findIdx_lt_length_of_exists ⟨ctor, hctor, by simp⟩
  rw [Pkg.pre, readTele_length, Pkg.prefixLocals_length, reading.paramCount, reading.memberNames]
  omega

universe v

/-- **The installed block's recursor matching**: the six matching facts for the block reading's recursor tower over the generated prefix and minor positions, for any graph family whose induction hypotheses are the tower's graph lookups. -/
theorem Pkg.blockRecursorMatching {V : Type v} [SetTheory V] {cval : Name → (Name → Nat) → V}
    {level : (Name → Nat) → Nat} {ψ : Name → Nat} {ρ : Nat → V}
    (reading : BlockReadsPackage b acval env r) (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (constructorLeaves : ∀ c, c < r.names.length → ∀ (j : Nat) (cA : ConstantVal × Nat),
      (r.ctors c)[j]? = some cA → ∀ ψ : Name → Nat, acval cA.1.name ψ = r.constructorLeaf (V := V) c j ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (F : BlockRecursorFamily (r.blockRecursorTower (V := V) (Pkg.pre b acval env) (Pkg.minorIndex b) level
      (Pkg.minorBound reading)) ψ ρ)
    (hih : F.ihGraph = (r.blockRecursorTower (V := V) (Pkg.pre b acval env) (Pkg.minorIndex b) level
      (Pkg.minorBound reading)).ihGraph ψ ρ) :
    BlockRecursorMatching model F :=
  r.blockRecursorMatching shape positive holeGraded agrees memberLeaves constructorLeaves model
    (Pkg.prefixLength reading) (Pkg.preParams reading) F hih

end Kernel.Proof.ModelConstruction
