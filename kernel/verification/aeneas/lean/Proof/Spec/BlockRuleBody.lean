import Proof.Spec.BlockRuleFields

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor renameLocals apps arguments
  recursiveCall)

universe v

theorem renameLocals_apps (g : Nat → Nat) : ∀ (args : List ConLeche.Expr) (f : ConLeche.Expr),
    renameLocals g (apps f args) = apps (renameLocals g f) (args.map (renameLocals g))
  | [], _ => rfl
  | a :: args, f => renameLocals_apps g args (.app f a)

theorem apps_eq_mkAppN : ∀ (args : List ConLeche.Expr) (f : ConLeche.Expr), apps f args = ConLeche.Expr.mkAppN f args
  | [], _ => rfl
  | a :: args, f => apps_eq_mkAppN args (.app f a)

theorem denoteSpine_of_forall₂ {acval : Name → (Name → Nat) → Term} {E : Env} {ψ : Name → Nat} {d : Nat} :
    ∀ {args : List ConLeche.Expr} {vs : List Term}, List.Forall₂ (fun a v => denote acval E ψ d a = some v) args vs →
      DenoteSpine acval E ψ d args vs
  | _, _, .nil => .nil
  | _, _, .cons h rest => .cons h (denoteSpine_of_forall₂ rest)

theorem forall₂_denote_of_good {acval : Name → (Name → Nat) → Term} {E : Env} {ψ : Name → Nat} {d : Nat}
    {pairs : List (Nat × Nat)} {A : List Nat} (hlook : ∀ y ∈ A, ∃ lv, pairs.lookup y = some lv ∧ lv < d) :
    ∀ (args : List ConLeche.Expr), (∀ a ∈ args, Good E A a) →
      ∃ vs, List.Forall₂ (fun a v => denote acval E ψ d (renameLocals (levelOf pairs) a) = some v) args vs
  | [], _ => ⟨[], .nil⟩
  | a :: args, h => by
    obtain ⟨v, hv⟩ := denote_good hlook (h a (List.mem_cons_self ..)) ψ
    obtain ⟨vs, hvs⟩ := forall₂_denote_of_good hlook args fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨v :: vs, .cons hv hvs⟩

theorem interp_bvar_consList {V : Type v} [SetTheory V] {zs : List V} {a : Nat} (ha : a < zs.length)
    (ρ : Nat → V) : interp V (consList zs ρ) (.bvar (zs.length - 1 - a)) = zs.getD a pt := by
  show consList zs ρ (zs.length - 1 - a) = _
  rw [consList_getD_of_lt _ _ _ (by omega), show zs.length - 1 - (zs.length - 1 - a) = a by omega]

variable {acval : Name → (Name → Nat) → Term} {E : Env} {b : GeneratedPackage}

theorem denote_local {L : List Local} (hnd : (L.map Local.id).Nodup) {a : Nat} {x : Local}
    (h : L[a]? = some x) (ψ : Name → Nat) :
    denote acval E ψ L.length (renameLocals (levelOf (place L 0)) x.expr) = some (.bvar (L.length - 1 - a)) := by
  show denote acval E ψ L.length (.fvar (levelOf (place L 0) x.id) _) = _
  rw [denote_fvar, levelOf_place hnd h]

/-- The block position of a constructor is the position the minor index finds by name. -/
theorem Pkg.minorIndex_eq {c j k : Nat} {ctor : Constructor} {view : ConstructorView}
    (hcv : (Pkg.ctorsOf b c)[j]? = some (ctor, view)) (hc : b.block.constructors[k]? = some ctor) :
    Pkg.minorIndex b c j = k := by
  have hnd := b.generation.checked.shape.2.1
  rw [List.nodup_append] at hnd
  have hnames := hnd.2.1
  simp only [Pkg.minorIndex, hcv]
  obtain ⟨hklt, hkeq⟩ := List.getElem?_eq_some_iff.mp hc
  rw [List.findIdx_eq hklt]
  refine ⟨by simp [hkeq], fun i hi => ?_⟩
  have hne : (b.block.constructors.map (·.signature.name))[i]'(by simp; omega) ≠
      (b.block.constructors.map (·.signature.name))[k]'(by simp; omega) := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnames).mp heq
    omega
  simpa [hkeq] using hne

/-- **The rule body's reading**: the minor's level applied to the fields' levels and the recursive calls' readings. -/
theorem Pkg.ruleBody_reads (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) (ψ : Name → Nat) :
    ∃ Cs, List.Forall₂ (fun (fr : Local × Kernel.Proof.Inductive.Recursion) C =>
        denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
          (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0))
            (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
              (Pkg.minorLocals b) fr.1 fr.2)) = some C) m.recursive Cs ∧
      denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
        (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0)) (Pkg.ruleBody b m)) =
        some (Term.mkAppN (.bvar ((Pkg.prefixLocals b ++ m.fields).length - 1 -
            ((Pkg.params b).length + (Pkg.motiveLocals b).length + k)))
          ((List.range m.fields.length).map (fun i =>
              Term.bvar ((Pkg.prefixLocals b ++ m.fields).length - 1 - ((Pkg.prefixLocals b).length + i))) ++ Cs)) := by
  set L := Pkg.prefixLocals b ++ m.fields
  have hnd : (L.map Local.id).Nodup := Pkg.prefix_nodup hm (fields_locals_sublist m)
  have hbody := Pkg.ruleBody_good reads consts hc hv hm
  have hlook : ∀ y ∈ L.map Local.id, ∃ lv, (place L 0).lookup y = some lv ∧ lv < L.length := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
    exact ⟨a, by simpa using lookup_place (base := 0) hnd ha, (List.getElem?_eq_some_iff.mp ha).1⟩
  have hargs := (good_apps_inv _ hbody).2
  obtain ⟨Cs, hCs⟩ := forall₂_denote_of_good (acval := acval) (ψ := ψ) hlook
    (m.recursive.map fun fr => recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b)
      (Pkg.motiveLocals b) (Pkg.minorLocals b) fr.1 fr.2)
    (fun a ha => hargs a (List.mem_append_right _ ha))
  refine ⟨Cs, List.forall₂_map_left_iff.mp hCs, ?_⟩
  have hQlen : (Pkg.prefixLocals b).length = (Pkg.params b).length + (Pkg.motiveLocals b).length +
      (Pkg.minorLocals b).length := by simp [Pkg.prefixLocals]; omega
  have hkN : k < (Pkg.minorLocals b).length := by
    simpa [Pkg.minorLocals] using (List.getElem?_eq_some_iff.mp hm).1
  have hminor : L[(Pkg.params b).length + (Pkg.motiveLocals b).length + k]? = some m.minor := by
    rw [List.getElem?_append_left (by omega), Pkg.prefixLocals, List.getElem?_append_right (by simp),
      List.length_append, Nat.add_sub_cancel_left]
    simp [Pkg.minorLocals, List.getElem?_map, hm]
  have hfield : ∀ i (hi : i < m.fields.length), L[(Pkg.prefixLocals b).length + i]? = some m.fields[i] := by
    intro i hi
    rw [List.getElem?_append_right (by omega)]
    simp
  have hF : List.Forall₂ (fun a v => denote acval E ψ L.length (renameLocals (levelOf (place L 0)) a) = some v)
      (arguments m.fields) ((List.range m.fields.length).map fun i =>
        Term.bvar (L.length - 1 - ((Pkg.prefixLocals b).length + i))) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [arguments], fun i h1 h2 => ?_⟩
    simp only [arguments, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact denote_local hnd (hfield i (by simpa [arguments] using h1)) ψ
  have h : List.Forall₂ (fun a v => denote acval E ψ L.length (renameLocals (levelOf (place L 0)) a) = some v)
      (arguments m.fields ++ m.recursive.map fun fr => recursiveCall b.recnames
        (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b) (Pkg.minorLocals b) fr.1 fr.2)
      ((List.range m.fields.length).map (fun i =>
        Term.bvar (L.length - 1 - ((Pkg.prefixLocals b).length + i))) ++ Cs) := List.rel_append hF hCs
  rw [Pkg.ruleBody, renameLocals_apps, apps_eq_mkAppN]
  exact denote_mkAppN (denoteSpine_of_forall₂ (List.forall₂_map_left_iff.mpr h)) (denote_local hnd hminor ψ)

/-- The body reading at a prefix and fields: the minor's value applied to the fields and the calls' values. -/
theorem interp_body_reading {V : Type v} [SetTheory V] {xs fs : List V} {n a : Nat} (ha : a < xs.length)
    (hn : fs.length = n) (Cs : List Term) (ρ : Nat → V) :
    interp V (consList (xs ++ fs) ρ) (Term.mkAppN (.bvar ((xs.length + n) - 1 - a))
        ((List.range n).map (fun i => Term.bvar ((xs.length + n) - 1 - (xs.length + i))) ++ Cs)) =
      (fs ++ Cs.map (interp V (consList (xs ++ fs) ρ))).foldl SetTheory.app (xs.getD a pt) := by
  have hlen : (xs ++ fs).length = xs.length + n := by simp [hn]
  rw [interp_mkAppN_foldl, List.map_append, List.map_map, ← hlen, interp_bvar_consList (by simp; omega),
    List.getD_append _ _ _ _ ha]
  congr 2
  apply List.ext_getElem (by simp [hn])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.length_map, List.length_range] at h1 ⊢
  rw [interp_bvar_consList (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < fs.length by omega)]

end Kernel.Proof.ModelConstruction
