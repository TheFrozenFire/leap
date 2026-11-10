import Proof.Spec.BlockRuleLayout

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor mentionsLocal)

universe v

theorem levelOf_place {L : List Local} (hnd : (L.map Local.id).Nodup) {a : Nat} {x : Local}
    (h : L[a]? = some x) : levelOf (place L 0) x.id = a := by
  simp [levelOf, lookup_place (base := 0) hnd h]

theorem shiftE_consList_take {V : Type v} {xs : List V} {n K : Nat} (hlen : xs.length = n + K) (ρ : Nat → V) :
    shiftE K 0 (consList xs ρ) = consList (xs.take n) ρ := by
  funext i
  simp only [shiftE, Nat.not_lt_zero, if_false]
  conv_lhs => rw [← List.take_append_drop n xs, consList_append]
  have hd : (xs.drop n).length = K := by simp [hlen]
  rw [← hd, consList_apply_add]

variable {acval : Name → (Name → Nat) → Term} {E : Env} {b : GeneratedPackage}

/-- A local of `L₁ ++ L₂ ++ L₃` placed at its position: `L₁`'s locals keep their positions, `L₃`'s sit `|L₂|` above their positions in `L₁ ++ L₃`. -/
theorem levelOf_insert {L₁ L₂ L₃ : List Local} (hnd : ((L₁ ++ L₂ ++ L₃).map Local.id).Nodup) {y : Nat}
    (hy : y ∈ (L₁ ++ L₃).map Local.id) :
    levelOf (place (L₁ ++ L₂ ++ L₃) 0) y = (shiftUp L₁.length)^[L₂.length] (levelOf (place (L₁ ++ L₃) 0) y) ∧
      levelOf (place (L₁ ++ L₃) 0) y < (L₁ ++ L₃).length := by
  have hnd' : ((L₁ ++ L₃).map Local.id).Nodup := hnd.sublist (by
    simp only [List.map_append]; exact (List.sublist_append_left _ _).append (List.Sublist.refl _))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
  have halt := (List.getElem?_eq_some_iff.mp ha).1
  rw [levelOf_place hnd' ha, shiftUp_iterate]
  refine ⟨?_, halt⟩
  by_cases h : a < L₁.length
  · rw [List.getElem?_append_left h] at ha
    rw [levelOf_place hnd (by rw [List.append_assoc, List.getElem?_append_left h]; exact ha), if_neg (by omega)]
  · rw [List.getElem?_append_right (by omega)] at ha
    rw [levelOf_place hnd (a := a + L₂.length) (by
      rw [List.getElem?_append_right (by simp; omega)]; simpa [show a + L₂.length - (L₁.length + L₂.length) =
        a - L₁.length by omega] using ha), if_pos (by omega)]

/-- **The rule's fields fit as the stored fields**: at a prefix of the prefix's length, values fit the rule's field telescope exactly when they fit the constructor's stored fields at the prefix's parameters. -/
theorem Pkg.rule_fields_fit (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J)
    (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {k : Nat} {ctor : Constructor}
    {view : ConstructorView} {m : Minor} (hc : b.block.constructors[k]? = some ctor)
    (hv : b.generation.checked.views[k]? = some view) (hm : b.generation.minors[k]? = some m)
    {V : Type v} [SetTheory V] (ψ : Name → Nat) {xs : List V} (hxs : xs.length = (Pkg.prefixLocals b).length)
    (ρ : Nat → V) (fs : List V) :
    SpineFit (consList xs ρ) (readTele acval E (place (Pkg.prefixLocals b ++ m.fields) 0)
        (Pkg.prefixLocals b).length m.fields ψ) fs ↔
      SpineFit (consList (xs.take (Pkg.params b).length) ρ)
        (readTele acval E (Pkg.storedLayout b view) (Pkg.params b).length view.fields ψ) fs := by
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨hsnd, hgood, -⟩ := Pkg.view_good reads hc hv
  have hrnd := Pkg.prefix_nodup hm (fields_locals_sublist m)
  rw [hfields] at hrnd ⊢
  set P := Pkg.params b
  set K := (Pkg.motiveLocals b ++ Pkg.minorLocals b).length
  have hQ : Pkg.prefixLocals b = P ++ (Pkg.motiveLocals b ++ Pkg.minorLocals b) := by
    simp [Pkg.prefixLocals, P]
  have hQlen : (Pkg.prefixLocals b).length = P.length + K := by rw [hQ, List.length_append]
  have hstored : Pkg.storedLayout b view = place (P ++ view.fields) 0 := by
    rw [place_append, Nat.zero_add]; rfl
  rw [hstored, hQlen, hQ]
  rw [hQ] at hrnd
  have h := spineFit_readTele_shift (V := V) (E := E) (ψ := ψ) (pairs₁ := place (P ++ view.fields) 0)
    (pairs₂ := place (P ++ (Pkg.motiveLocals b ++ Pkg.minorLocals b) ++ view.fields) 0) (p := P.length) (K := K)
    hacl view.fields P.length le_rfl ?_ (consList xs ρ) fs
  · rw [Nat.sub_self, shiftE_consList_take (hxs.trans hQlen)] at h
    exact h
  intro i x hx
  have hg := hgood i x hx
  have hA : ∀ y ∈ (P ++ view.fields.take i).map Local.id, ∃ lv, (place (P ++ view.fields) 0).lookup y = some lv ∧
      lv < P.length + i := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
    have halt := (List.getElem?_eq_some_iff.mp ha).1
    have ha' : (P ++ view.fields)[a]? = some z := by
      by_cases h : a < P.length
      · rw [List.getElem?_append_left h] at ha ⊢; exact ha
      · rw [List.getElem?_append_right (by omega)] at ha ⊢
        rw [List.getElem?_take] at ha
        split at ha
        · exact ha
        · exact nomatch ha
    refine ⟨a, by simpa using lookup_place (base := 0) hsnd ha', ?_⟩
    simp at halt; omega
  refine ⟨fun y hy => ?_, denote_good hA (hg.mono fun y hy => by simpa using hy) ψ⟩
  have hyA : y ∈ (P ++ view.fields.take i).map Local.id := by simpa using hg.2.2 y hy
  obtain ⟨lv, hl, hlt⟩ := hA y hyA
  have hyB : y ∈ (P ++ view.fields).map Local.id := by
    simp only [List.map_append, List.mem_append] at hyA ⊢
    exact hyA.imp_right fun h => by rw [List.map_take] at h; exact List.mem_of_mem_take h
  obtain ⟨hshift, -⟩ := levelOf_insert hrnd hyB
  refine ⟨by simp [levelOf, hl]; exact hlt, ?_⟩
  simpa [K] using hshift

end Kernel.Proof.ModelConstruction
