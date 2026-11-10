import Proof.Spec.BlockRuleCallLayout

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor Recursion renameLocals
  mentionsLocal apps arguments recursiveCall bindLambda)

universe v

theorem sublist_flatMap_of_mem {α β : Type} {f : α → List β} {x : α} :
    ∀ {l : List α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | y :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem h).trans (List.sublist_append_right _ _)

/-- A recursive field's argument locals sit among its minor premise's locals, after the fields and before the minor. -/
theorem Minor.arguments_sublist {m : Minor} (hlen : m.hypotheses.length = m.recursive.length) {f : Local}
    {r : Recursion} (hfr : (f, r) ∈ m.recursive) :
    (m.fields ++ r.arguments ++ [m.minor]).Sublist m.locals := by
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hfr
  have hq' : q < m.hypotheses.length := by have := (List.getElem?_eq_some_iff.mp hq).1; omega
  have hmem : (m.hypotheses[q], (f, r)) ∈ m.hypotheses.zip m.recursive := by
    rw [List.mem_iff_getElem?]
    exact ⟨q, by simp [List.getElem?_zip_eq_some, hq, List.getElem?_eq_getElem hq']⟩
  have hsub := sublist_flatMap_of_mem (f := fun (p : Local × Local × Recursion) => p.2.2.arguments ++ [p.1]) hmem
  simp only [Minor.locals]
  exact ((List.Sublist.refl _).append ((List.sublist_append_left _ _).trans hsub)).append (List.Sublist.refl _)

variable {acval : Name → (Name → Nat) → Term} {E : Env} {b : GeneratedPackage}

/-- The prefix, a minor premise's fields and one recursive field's argument locals are distinct. -/
theorem Pkg.call_nodup {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) {f : Local} {r : Recursion} (hfr : (f, r) ∈ m.recursive) :
    ((Pkg.prefixLocals b ++ m.fields ++ r.arguments).map Local.id).Nodup := by
  obtain ⟨-, -, -, hhyps, -⟩ := Pkg.minorChecked hc hv hm
  simpa [List.append_assoc] using Pkg.prefix_nodup hm (Minor.arguments_sublist hhyps.length_eq hfr)

/-- A recursive call is good: its argument telescope over the prefix and fields, and its body over them and the arguments. -/
theorem Pkg.call_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) {f : Local} {r : Recursion} (hfr : (f, r) ∈ m.recursive) :
    GoodTele E ((Pkg.prefixLocals b ++ m.fields).map Local.id) r.arguments ∧
      Good E ((Pkg.prefixLocals b ++ m.fields ++ r.arguments).map Local.id)
        (apps (.const (b.recnames r.target) (b.generation.universes.map Level.param))
          (arguments (Pkg.params b) ++ arguments (Pkg.motiveLocals b) ++ arguments (Pkg.minorLocals b) ++
            r.indices ++ [apps f.expr (arguments r.arguments)])) := by
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨j, hj, -, hargs, htgt, hidx⟩ := Pkg.recursion_good reads hc hv hm hfr
  rw [hfields]
  have hf : f ∈ view.fields := List.mem_of_getElem? hj
  have hsub : ∀ y ∈ (Pkg.params b).map Local.id ++ (view.fields.take j).map Local.id,
      y ∈ (Pkg.prefixLocals b ++ view.fields).map Local.id := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · simp only [Pkg.prefixLocals, List.map_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl hy))
    · simp only [List.map_append, List.mem_append]; exact Or.inr (ids_take_mem hy)
  refine ⟨hargs.mono (by simpa using hsub), good_apps _ (good_const (consts.1 _ htgt).2) fun e he => ?_⟩
  have hpre : ∀ x ∈ Pkg.prefixLocals b, x.id ∈ (Pkg.prefixLocals b ++ view.fields ++ r.arguments).map Local.id :=
    fun x hx => mem_ids_append_left (mem_ids_append_left (local_mem_ids hx))
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (((he | he) | he) | he) | rfl
  · exact good_arguments (fun x hx => hpre x (by simp only [Pkg.prefixLocals, List.mem_append]; exact Or.inl (Or.inl hx))) e he
  · exact good_arguments (fun x hx => hpre x (by simp [Pkg.prefixLocals, hx])) e he
  · exact good_arguments (fun x hx => hpre x (by simp [Pkg.prefixLocals, hx])) e he
  · refine (hidx e he).mono fun y hy => ?_
    rw [List.map_append, List.mem_append] at hy
    rcases hy with hy | hy
    · exact mem_ids_append_left (hsub y (by simpa using hy))
    · exact mem_ids_append_right hy
  · exact good_apps _ (good_fvar (mem_ids_append_left (mem_ids_append_right (local_mem_ids hf))))
      (good_arguments fun x hx => mem_ids_append_right (local_mem_ids hx))

theorem mentions_apps_arg {y : Nat} {f : ConLeche.Expr} {args : List ConLeche.Expr} {a : ConLeche.Expr}
    (ha : a ∈ args) (h : mentionsLocal y a = true) : mentionsLocal y (apps f args) = true := by
  by_contra hn
  have := (mentionsLocal_apps (i := y) args f (by simpa using hn)).2 a ha
  simp_all

/-- A recursive call mentions only the prefix and the constructor's fields. -/
theorem Pkg.call_mentions {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) {f : Local} {r : Recursion} (hfr : (f, r) ∈ m.recursive) {y : Nat}
    (hy : mentionsLocal y (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b)
      (Pkg.motiveLocals b) (Pkg.minorLocals b) f r) = true) :
    y ∈ (Pkg.prefixLocals b ++ m.fields).map Local.id :=
  Pkg.rule_teleMentions hc hv hm (Or.inl (mentions_apps_arg (List.mem_append_right _
    (List.mem_map.mpr ⟨(f, r), hfr, rfl⟩)) hy))

theorem denote_const_closed {acval : Name → (Name → Nat) → Term} {E : Env} {ψ : Name → Nat} {d : Nat}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {n : Name} {us : List Level} {T : Term}
    (h : denote acval E ψ d (.const n us) = some T) : Term.Closed T := by
  rw [denote] at h
  split at h
  · split at h
    · cases h; exact hcl _ _
    · exact nomatch h
  · exact nomatch h

/-- **A recursive call reads as a λ-tower** over its arguments' types, placed after the prefix and the fields, of the target recursor leaf applied to the prefix, the target indices and the field applied to the arguments. -/
theorem Pkg.call_interp (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {recLeaf : Nat → (Name → Nat) → Term} {ψ : Name → Nat}
    (recLeaves : ∀ c', c' < b.block.names.length → ∀ d, denote acval E ψ d
      (.const (b.recnames (b.block.names.getD c' .anonymous)) (b.generation.universes.map Level.param)) =
        some (recLeaf c' ψ))
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) {f : Local} {r : Recursion} (hfr : (f, r) ∈ m.recursive) {i : Nat}
    (hi : m.fields[i]? = some f) {V : Type v} [SetTheory V] (ρ : Nat → V) {xs fs : List V}
    (hxs : xs.length = (Pkg.prefixLocals b).length) (hfs : fs.length = m.fields.length) :
    ∃ C, denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
        (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0))
          (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
            (Pkg.minorLocals b) f r)) = some C ∧
      interp V (consList (xs ++ fs) ρ) C =
        lamTowerA (consList (xs ++ fs) ρ) [] (readTele acval E (place (Pkg.prefixLocals b ++ m.fields ++ r.arguments) 0)
            (Pkg.prefixLocals b ++ m.fields).length r.arguments ψ)
          (fun zs σ => (xs ++ r.indices.map (fun e => interp V σ (readAt acval E
              (place (Pkg.prefixLocals b ++ m.fields ++ r.arguments) 0)
              ((Pkg.prefixLocals b ++ m.fields).length + r.arguments.length) e ψ)) ++
            [zs.foldl SetTheory.app (fs.getD i pt)]).foldl SetTheory.app
              (interp V ρ (recLeaf (b.block.names.idxOf r.target) ψ))) := by
  set L := Pkg.prefixLocals b ++ m.fields
  set L' := L ++ r.arguments
  have nd := Pkg.call_nodup hc hv hm hfr
  obtain ⟨htele, hbody⟩ := Pkg.call_good reads consts hc hv hm hfr
  obtain ⟨-, -, -, htgt, -⟩ := (Pkg.recursion_good reads hc hv hm hfr).choose_spec
  have hlookL : ∀ y ∈ L.map Local.id, ∃ lv, (place L' 0).lookup y = some lv ∧ lv < L.length := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
    have hz' : L'[a]? = some z := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha
    exact ⟨a, by have h := lookup_place (base := 0) nd hz'; rwa [Nat.zero_add] at h, (List.getElem?_eq_some_iff.mp ha).1⟩
  have hlookA : ∀ (a : Nat) (x : Local), r.arguments[a]? = some x → (place L' 0).lookup x.id = some (L.length + a) := by
    intro a x hx
    have hx' : L'[L.length + a]? = some x := by rw [List.getElem?_append_right (by omega)]; simpa using hx
    have h := lookup_place (base := 0) nd hx'; rwa [Nat.zero_add] at h
  -- the call reads alike placing its arguments
  have hswitch : denote acval E ψ L.length (renameLocals (levelOf (place L 0))
      (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
        (Pkg.minorLocals b) f r)) = denote acval E ψ L.length (renameLocals (levelOf (place L' 0))
      (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
        (Pkg.minorLocals b) f r)) := by
    refine denote_erasedEq (renameLocals_erasedEq _ fun y hy => ?_) _
    obtain ⟨lv, hl, -⟩ := hlookL y (Pkg.call_mentions hc hv hm hfr hy)
    have hnd : (L.map Local.id).Nodup := by
      rw [List.map_append] at nd; exact (List.nodup_append.mp nd).1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Pkg.call_mentions hc hv hm hfr hy)
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
    rw [levelOf_place hnd ha]
    have hz' : L'[a]? = some z := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha
    exact (levelOf_place nd hz').symm
  obtain ⟨B, hB, hcall⟩ := denote_bindLambda_good (acval := acval) (E := E) (pairs := place L' 0) (d := L.length)
    (Γ := L) (xs := r.arguments) hlookL hlookA htele hbody ψ
  refine ⟨_, hswitch.trans hcall, ?_⟩
  have hnames : b.block.names.idxOf r.target < b.block.names.length := List.idxOf_lt_length_of_mem htgt
  have hleaf := recLeaves _ hnames (L.length + r.arguments.length)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnames, List.getElem_idxOf, Option.getD_some] at hleaf
  have hlclosed := denote_const_closed hcl hleaf
  -- the body's reading
  have hQ : arguments (Pkg.params b) ++ arguments (Pkg.motiveLocals b) ++ arguments (Pkg.minorLocals b) =
      arguments (Pkg.prefixLocals b) := by simp [arguments, Pkg.prefixLocals]
  have hQlen : (Pkg.prefixLocals b).length ≤ L.length := by simp [L]
  have hloc : ∀ (a : Nat) (x : Local), L'[a]? = some x →
      denote acval E ψ (L.length + r.arguments.length) (renameLocals (levelOf (place L' 0)) x.expr) =
        some (.bvar (L.length + r.arguments.length - 1 - a)) := by
    intro a x hx
    have h := denote_local (acval := acval) (E := E) nd hx ψ
    rwa [show L'.length = L.length + r.arguments.length by simp [L']] at h
  have hvQ : List.Forall₂ (fun e t => denote acval E ψ (L.length + r.arguments.length)
      (renameLocals (levelOf (place L' 0)) e) = some t) (arguments (Pkg.prefixLocals b))
      ((List.range (Pkg.prefixLocals b).length).map fun a => Term.bvar (L.length + r.arguments.length - 1 - a)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [arguments], fun a h1 h2 => ?_⟩
    simp only [arguments, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    simp only [arguments, List.length_map] at h1
    exact hloc a _ (by rw [List.getElem?_append_left (by simp [L]; omega), List.getElem?_append_left h1]; simp)
  have hidxGood : ∀ e ∈ r.indices, Good E (L'.map Local.id) e := fun e he =>
    (good_apps_inv _ hbody).2 e (by simp [he])
  have hvI : List.Forall₂ (fun e t => denote acval E ψ (L.length + r.arguments.length)
      (renameLocals (levelOf (place L' 0)) e) = some t) r.indices
      (r.indices.map fun e => readAt acval E (place L' 0) (L.length + r.arguments.length) e ψ) := by
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun e he => ?_
    obtain ⟨T, hT⟩ := denote_good_place (n := L'.length) nd
      (by rw [List.take_of_length_le (le_refl _)]; exact hidxGood e he) ψ
    rw [show L'.length = L.length + r.arguments.length by simp [L']] at hT
    rw [readAt, hT]; rfl
  obtain ⟨fi, hfi⟩ : ∃ fi, L'[(Pkg.prefixLocals b).length + i]? = some fi ∧ fi = f := by
    refine ⟨f, ?_, rfl⟩
    rw [List.getElem?_append_left (by simp [L]; have := (List.getElem?_eq_some_iff.mp hi).1; omega),
      List.getElem?_append_right (by omega)]
    simpa using hi
  have hvF : denote acval E ψ (L.length + r.arguments.length) (renameLocals (levelOf (place L' 0))
      (apps f.expr (arguments r.arguments))) = some (Term.mkAppN
        (.bvar (L.length + r.arguments.length - 1 - ((Pkg.prefixLocals b).length + i)))
        ((List.range r.arguments.length).map fun a => Term.bvar (L.length + r.arguments.length - 1 - (L.length + a)))) := by
    rw [renameLocals_apps, apps_eq_mkAppN]
    refine denote_mkAppN (denoteSpine_of_forall₂ ?_) (hfi.2 ▸ hloc _ _ hfi.1)
    rw [List.forall₂_iff_get]
    refine ⟨by simp [arguments], fun a h1 h2 => ?_⟩
    simp only [arguments, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    simp only [arguments, List.length_map, List.length_map] at h1
    exact hloc _ _ (by rw [List.getElem?_append_right (by omega)]; simp [h1])
  have hBeq : B = Term.mkAppN (recLeaf (b.block.names.idxOf r.target) ψ)
      ((List.range (Pkg.prefixLocals b).length).map (fun a => Term.bvar (L.length + r.arguments.length - 1 - a)) ++
        r.indices.map (fun e => readAt acval E (place L' 0) (L.length + r.arguments.length) e ψ) ++
        [Term.mkAppN (.bvar (L.length + r.arguments.length - 1 - ((Pkg.prefixLocals b).length + i)))
          ((List.range r.arguments.length).map fun a => Term.bvar (L.length + r.arguments.length - 1 - (L.length + a)))]) := by
    have h := denote_mkAppN (acval := acval) (env := E) (φ := ψ) (d := L.length + r.arguments.length)
      (denoteSpine_of_forall₂ (List.forall₂_map_left_iff.mpr (List.rel_append (List.rel_append hvQ hvI)
        (List.Forall₂.cons hvF List.Forall₂.nil)))) hleaf
    beta_reduce at h
    rw [renameLocals_apps, apps_eq_mkAppN, hQ] at hB
    exact Option.some.inj (hB.symm.trans h)
  rw [interp_mkLamsAV_lamTowerA B _ _ []]
  refine lamTowerA_congr_fit _ _ _ _ _ fun zs hzs => ?_
  have hzl : zs.length = r.arguments.length := by rw [hzs.length_eq, readTele_length]
  have hZ : consList zs (consList (xs ++ fs) ρ) = consList (xs ++ fs ++ zs) ρ := by
    simp only [consList_append]
  have hZlen : (xs ++ fs ++ zs).length = L.length + r.arguments.length := by
    simp [L, hxs, hfs, hzl]; omega
  have hbv : ∀ a, a < L.length + r.arguments.length →
      interp V (consList (xs ++ fs ++ zs) ρ) (.bvar (L.length + r.arguments.length - 1 - a)) =
        (xs ++ fs ++ zs).getD a pt := fun a ha => by
    rw [← hZlen]; exact interp_bvar_consList (by omega) ρ
  have hilt : i < m.fields.length := (List.getElem?_eq_some_iff.mp hi).1
  have hA : ((List.range (Pkg.prefixLocals b).length).map fun a =>
      Term.bvar (L.length + r.arguments.length - 1 - a)).map (interp V (consList (xs ++ fs ++ zs) ρ)) = xs := by
    apply List.ext_getElem (by simp [hxs])
    intro a h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hbv a (by simp [L]; omega), List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega),
      List.getD_eq_getElem]
  have hC : interp V (consList (xs ++ fs ++ zs) ρ)
      (Term.mkAppN (.bvar (L.length + r.arguments.length - 1 - ((Pkg.prefixLocals b).length + i)))
        ((List.range r.arguments.length).map fun a => Term.bvar (L.length + r.arguments.length - 1 - (L.length + a)))) =
      zs.foldl SetTheory.app (fs.getD i pt) := by
    rw [interp_mkAppN_foldl, hbv _ (by simp [L]; omega),
      List.getD_append _ _ _ _ (by simp [hxs, hfs]; omega),
      List.getD_append_right _ _ _ _ (by omega), show (Pkg.prefixLocals b).length + i - xs.length = i by omega]
    congr 1
    apply List.ext_getElem (by simp [hzl])
    intro a h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hbv _ (by omega), List.getD_append_right _ _ _ _ (by simp [hxs, hfs, L]),
      show L.length + a - (xs ++ fs).length = a by simp [hxs, hfs, L], List.getD_eq_getElem]
  simp only [List.nil_append]
  rw [hBeq, interp_mkAppN_foldl, interp_closed V hlclosed _ ρ, List.map_append, List.map_append,
    List.map_singleton, hZ, hA, hC, List.map_map]
  rfl

end Kernel.Proof.ModelConstruction
