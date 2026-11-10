import Proof.Spec.BlockRuleReady
import Proof.Spec.OpeningsAgree

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor Motive Recursion Former Block
  Checking Opens FullTelescope FamilyApp bindPi bindLambda apps arguments motiveType minorType hypothesisType
  recursiveCall MotiveChecked MinorChecked FieldClassification RecursiveArgument ConstructorChecked)

/-- **(Q) The package's constants read in the image**: its type formers and constructors at the block's levels, and its recursors at the generated universes. -/
def PackageConstantsRead (E : Env) (b : GeneratedPackage) : Prop :=
  (∀ n ∈ b.block.names, Readable E (.const n b.block.levels) ∧
    Readable E (.const (b.recnames n) (b.generation.universes.map Level.param))) ∧
  ∀ c ∈ b.block.constructors, Readable E (.const c.signature.name b.block.levels)

variable {E : Env} {b : GeneratedPackage}

theorem forall₂_of_mem_zip {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x y}, (x, y) ∈ xs.zip ys → R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hr rest, _, _, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hr
    · exact forall₂_of_mem_zip rest h

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | _, _, .nil, _, h => nomatch h
  | _, y :: _, .cons hr rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, List.mem_cons_self .., hr⟩
    · obtain ⟨y', hy', hr'⟩ := forall₂_mem_left rest h
      exact ⟨y', List.mem_cons_of_mem _ hy', hr'⟩

theorem goodTele_singleton {A : List Nat} {x : Local} (h : Good E A x.type) : GoodTele E A [x] := by
  intro i y hy
  cases i with
  | zero => cases hy; simpa using h
  | succ i => exact nomatch hy

theorem good_arguments {A : List Nat} {xs : List Local} (h : ∀ x ∈ xs, x.id ∈ A) :
    ∀ a ∈ arguments xs, Good E A a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact good_fvar (h x hx)

theorem mem_ids_append_left {xs ys : List Local} {y : Nat} (h : y ∈ xs.map Local.id) :
    y ∈ (xs ++ ys).map Local.id := by simp only [List.map_append]; exact List.mem_append_left _ h

theorem mem_ids_append_right {xs ys : List Local} {y : Nat} (h : y ∈ ys.map Local.id) :
    y ∈ (xs ++ ys).map Local.id := by simp only [List.map_append]; exact List.mem_append_right _ h

theorem local_mem_ids {xs : List Local} {x : Local} (h : x ∈ xs) : x.id ∈ xs.map Local.id :=
  List.mem_map_of_mem h

theorem Pkg.phase_before : Checking.interpretation b.phases.before b.block.universes ∈ Pkg.phases b := by
  simp [Pkg.phases]

theorem Pkg.phase_withFormers : Checking.interpretation b.phases.withFormers b.block.universes ∈ Pkg.phases b := by
  simp [Pkg.phases]

theorem Pkg.phase_withConstructors :
    Checking.interpretation b.phases.withConstructors b.recursorUniverses ∈ Pkg.phases b := by
  simp [Pkg.phases]

/-- The parameters are distinct and their types are good. -/
theorem Pkg.params_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) :
    ((Pkg.params b).map Local.id).Nodup ∧ GoodTele E [] (Pkg.params b) := by
  obtain ⟨i, hi⟩ : ∃ i, i ∈ b.block.formers := by
    cases h : b.block.formers with
    | nil => exact absurd h b.generation.checked.shape.1
    | cons i _ => exact ⟨i, by simp⟩
  obtain ⟨-, tail, idx, u, hop, -⟩ := b.generation.checked.formers i hi
  refine ⟨by simpa [Pkg.params] using (Opens.support hop (by simp)).1, ?_⟩
  simpa [Pkg.params] using opens_goodTele (reads _ Pkg.phase_before) hop (by simp)

theorem Pkg.mem_names {i : Former} (hi : i ∈ b.block.formers) : i.signature.name ∈ b.block.names :=
  List.mem_map_of_mem hi

/-- A member's motive expression is its motive local. -/
theorem Pkg.motiveExpr_good {n : Name} (hn : n ∈ b.block.names) {A : List Nat}
    (hA : ∀ y ∈ (Pkg.motiveLocals b).map Local.id, y ∈ A) : Good E A (b.generation.motiveExpr n) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  have hlen := b.generation.motivesChecked.length_eq
  have hk' : k < b.generation.motives.length := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
  have hmem : (i, b.generation.motives[k]) ∈ b.block.formers.zip b.generation.motives := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hk, List.getElem?_eq_getElem hk']⟩
  rw [b.generation.motiveLookup _ _ hmem]
  exact good_fvar (hA _ (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hk'))))

/-- A motive's type is good over the parameters. -/
theorem Pkg.motive_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {i : Former} {mo : Motive} (hmo : (i, mo) ∈ b.block.formers.zip b.generation.motives) :
    Good E ((Pkg.params b).map Local.id) mo.motive.type := by
  obtain ⟨⟨tail, u, -, tail', hop, -, -⟩, -, hmaj, hmot⟩ := forall₂_of_mem_zip b.generation.motivesChecked hmo
  have hJ := reads _ Pkg.phase_withConstructors
  have hpnd := (Pkg.params_good reads).1
  have hidx : GoodTele E ((Pkg.params b).map Local.id) mo.indices := opens_goodTele hJ hop hpnd
  have hi : i ∈ b.block.formers := (List.of_mem_zip hmo).1
  have hmajor : Good E ((Pkg.params b ++ mo.indices).map Local.id) mo.major.type := by
    rw [hmaj]
    refine good_apps _ (good_const (consts.1 _ (Pkg.mem_names hi)).1) ?_
    have harg : arguments b.generation.checked.params ++ arguments mo.indices =
        arguments (Pkg.params b ++ mo.indices) := by simp [arguments, Pkg.params]
    rw [harg]
    exact good_arguments fun x hx => local_mem_ids hx
  rw [hmot, motiveType]
  refine good_bindPi _ _ hidx (good_bindPi [mo.major] _ (goodTele_singleton (by simpa using hmajor)) good_sort)

theorem ids_take_mem {xs : List Local} {j y : Nat} (h : y ∈ (xs.take j).map Local.id) : y ∈ xs.map Local.id := by
  rw [List.map_take] at h; exact List.mem_of_mem_take h

/-- Constructor `k`'s view: its fields open after the parameters with good types, and its result indices are good. -/
theorem Pkg.view_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) {k : Nat} {ctor : Constructor}
    {view : ConstructorView} (hc : b.block.constructors[k]? = some ctor)
    (hv : b.generation.checked.views[k]? = some view) :
    ((Pkg.params b ++ view.fields).map Local.id).Nodup ∧
      GoodTele E ((Pkg.params b).map Local.id) view.fields ∧
      ∀ e ∈ view.indices, Good E ((Pkg.params b ++ view.fields).map Local.id) e := by
  obtain ⟨-, -, ⟨tail, -, tail', hop, hwh, -⟩, -, hfam, -⟩ := forall₂_getElem? b.generation.checked.constructors hc hv
  have hJ := reads _ Pkg.phase_withFormers
  obtain ⟨hpnd, -⟩ := Pkg.params_good reads
  refine ⟨(Opens.support hop hpnd).1, opens_goodTele hJ hop hpnd, fun e he => ?_⟩
  have hres := whnf_good hJ hwh
  rw [hfam.2.2.1] at hres
  exact (good_apps_inv _ hres).2 e (List.mem_append_right _ he)

theorem Pkg.minorChecked {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) :
    MinorChecked (Checking.interpretation b.phases.withConstructors b.recursorUniverses) b.block
      b.generation.checked.params b.generation.motiveExpr ctor view m :=
  forall₂_getElem? b.generation.minorsChecked (k := k) (x := (ctor, view))
    (by simp [List.getElem?_zip_eq_some, hc, hv]) hm

theorem mem_recursive {m : Minor} {f : Local} {r : Recursion} (h : (f, r) ∈ m.recursive) :
    ∃ j : Nat, m.fields[j]? = some f ∧ m.classification[j]? = some (some r) := by
  obtain ⟨⟨f', r'⟩, hmem, heq⟩ := List.mem_filterMap.mp h
  cases r' with
  | none => simp at heq
  | some r' =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨j, hj1, hj2⟩ := zip_getElem?_of_mem hmem
    exact ⟨j, hj1, hj2⟩

/-- A recursive field's recursion: its argument telescope opens the field's type after the parameters and earlier fields, and its target indices are good. -/
theorem Pkg.recursion_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) {k : Nat} {ctor : Constructor}
    {view : ConstructorView} {m : Minor} (hc : b.block.constructors[k]? = some ctor)
    (hv : b.generation.checked.views[k]? = some view) (hm : b.generation.minors[k]? = some m)
    {f : Local} {r : Recursion} (hfr : (f, r) ∈ m.recursive) :
    ∃ j : Nat, view.fields[j]? = some f ∧
      ((Pkg.params b ++ view.fields.take j ++ r.arguments).map Local.id).Nodup ∧
      GoodTele E ((Pkg.params b ++ view.fields.take j).map Local.id) r.arguments ∧
      r.target ∈ b.block.names ∧
      ∀ e ∈ r.indices, Good E ((Pkg.params b ++ view.fields.take j ++ r.arguments).map Local.id) e := by
  obtain ⟨hfields, -, hclass, -, -⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨j, hj, hjc⟩ := mem_recursive hfr
  obtain ⟨result, ⟨tail, hop, hwh, -⟩, hfam⟩ := hclass j f (some r) hj hjc
  rw [hfields] at hj hop hwh
  have hJ := reads _ Pkg.phase_withConstructors
  have hΓ : ((Pkg.params b ++ view.fields.take j).map Local.id).Nodup :=
    ((Pkg.view_good reads hc hv).1).sublist (by
      simp only [List.map_append]
      exact (List.Sublist.refl _).append ((List.take_sublist _ _).map _))
  refine ⟨j, hj, (Opens.support hop hΓ).1, opens_goodTele hJ hop hΓ, hfam.1, fun e he => ?_⟩
  have hres := whnf_good hJ hwh
  rw [hfam.2.2.1] at hres
  exact (good_apps_inv _ hres).2 e (List.mem_append_right _ he)

/-- A minor premise's type is good over the parameters and motives. -/
theorem Pkg.minor_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) :
    Good E ((Pkg.params b ++ Pkg.motiveLocals b).map Local.id) m.minor.type := by
  obtain ⟨hfields, -, -, hhyps, hmin⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨-, hft, hidx⟩ := Pkg.view_good reads hc hv
  have hctor : ctor ∈ b.block.constructors := List.mem_of_getElem? hc
  obtain ⟨-, -, -, i, hi, hparent, -⟩ := b.generation.checked.shape.2.2.2.1 ctor hctor
  have hpn : ctor.parent ∈ b.block.names := hparent ▸ Pkg.mem_names hi
  have hyp : ∀ h ∈ m.hypotheses,
      Good E ((Pkg.params b ++ Pkg.motiveLocals b ++ view.fields).map Local.id) h.type := by
    intro h hh
    obtain ⟨⟨f, r⟩, hfr, hty⟩ := forall₂_mem_left hhyps hh
    obtain ⟨j, hj, -, hargs, htgt, hidx'⟩ := Pkg.recursion_good reads hc hv hm hfr
    have hf : f ∈ view.fields := List.mem_of_getElem? hj
    rw [hty, hypothesisType]
    refine good_bindPi _ _ (hargs.mono (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) (good_app (good_apps _ (Pkg.motiveExpr_good htgt
      (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) fun e he => (hidx' e he).mono (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take)))
      (good_apps _ (good_fvar ?_) (good_arguments fun x hx => ?_)))
    · simp only [List.map_append, List.mem_append]; exact Or.inl (Or.inr (local_mem_ids hf))
    · simp only [List.map_append, List.mem_append]; exact Or.inr (local_mem_ids hx)
  rw [hmin, minorType, hfields]
  refine good_bindPi _ _ (hft.mono (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) (good_bindPi _ _ (fun n h hh => (hyp h
    (List.mem_of_getElem? hh)).mono (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) (good_app (good_apps _ (Pkg.motiveExpr_good hpn
    (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) fun e he => (hidx e he).mono (by intro y hy; aesop (add safe forward ids_take_mem, safe forward List.mem_of_mem_take))) (good_apps _ (good_const (consts.2 _ hctor))
    fun a ha => ?_)))
  rw [show arguments b.generation.checked.params ++ arguments view.fields =
    arguments (Pkg.params b ++ view.fields) by simp [arguments, Pkg.params]] at ha
  exact good_arguments (fun x hx => by have := local_mem_ids hx; aesop) a ha

theorem Pkg.ctor_view_of_minor {k : Nat} {m : Minor} (hm : b.generation.minors[k]? = some m) :
    ∃ ctor view, b.block.constructors[k]? = some ctor ∧ b.generation.checked.views[k]? = some view := by
  have h1 := b.generation.minorsChecked.length_eq
  have h2 := b.generation.checked.constructors.length_eq
  have hk := (List.getElem?_eq_some_iff.mp hm).1
  rw [List.length_zip, ← h2, Nat.min_self] at h1
  exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩

/-- **The recursors' prefix telescope is good**: parameters, then motives over the parameters, then minor premises over the parameters and motives. -/
theorem Pkg.prefix_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b) :
    GoodTele E [] (Pkg.prefixLocals b) := by
  obtain ⟨-, hp⟩ := Pkg.params_good reads
  refine goodTele_append (goodTele_append hp fun i x hx => ?_) fun i x hx => ?_
  · simp only [Pkg.motiveLocals, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨mo, hmo, rfl⟩ := hx
    have hlen := b.generation.motivesChecked.length_eq
    have hi : i < b.block.formers.length := by have := (List.getElem?_eq_some_iff.mp hmo).1; omega
    have hmem : (b.block.formers[i], mo) ∈ b.block.formers.zip b.generation.motives := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by simp [List.getElem?_zip_eq_some, hmo, List.getElem?_eq_getElem hi]⟩
    exact (Pkg.motive_good reads consts hmem).mono (by intro y hy; aesop)
  · simp only [Pkg.minorLocals, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨ctor, view, hc, hv⟩ := Pkg.ctor_view_of_minor hm
    exact (Pkg.minor_good reads consts hc hv hm).mono (by intro y hy; aesop)

/-- **The generated rule's body is good** over the prefix and the constructor's fields. -/
theorem Pkg.ruleBody_good (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) :
    Good E ((Pkg.prefixLocals b ++ m.fields).map Local.id) (Pkg.ruleBody b m) := by
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  have hmin : m.minor ∈ Pkg.minorLocals b := List.mem_map_of_mem (List.mem_of_getElem? hm)
  have hmin' : m.minor.id ∈ (Pkg.prefixLocals b).map Local.id := by
    simp only [Pkg.prefixLocals, List.map_append, List.mem_append]
    exact Or.inr (local_mem_ids hmin)
  refine good_apps _ (good_fvar (mem_ids_append_left hmin')) fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · exact good_arguments (fun x hx => mem_ids_append_right (local_mem_ids hx)) a ha
  obtain ⟨⟨f, r⟩, hfr, rfl⟩ := List.mem_map.mp ha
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
  have hargs' : GoodTele E ((Pkg.prefixLocals b ++ view.fields).map Local.id) r.arguments :=
    hargs.mono (by simpa using hsub)
  refine good_bindLambda _ _ hargs' (good_apps _ (good_const (consts.1 _ htgt).2) fun e he => ?_)
  have hpre : ∀ x ∈ Pkg.prefixLocals b, x.id ∈ (Pkg.prefixLocals b ++ view.fields).map Local.id ++
      r.arguments.map Local.id := fun x hx => List.mem_append_left _ (mem_ids_append_left (local_mem_ids hx))
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (((he | he) | he) | he) | rfl
  · exact good_arguments (fun x hx => hpre x (by simp only [Pkg.prefixLocals, List.mem_append]; exact Or.inl (Or.inl hx))) e he
  · exact good_arguments (fun x hx => hpre x (by simp [Pkg.prefixLocals, hx])) e he
  · exact good_arguments (fun x hx => hpre x (by simp [Pkg.prefixLocals, hx])) e he
  · refine (hidx e he).mono fun y hy => ?_
    rw [List.map_append, List.mem_append] at hy
    rcases hy with hy | hy
    · exact List.mem_append_left _ (hsub y (by simpa using hy))
    · exact List.mem_append_right _ hy
  · refine good_apps _ (good_fvar (List.mem_append_left _ (mem_ids_append_right (local_mem_ids hf))))
      (good_arguments fun x hx => List.mem_append_right _ (local_mem_ids hx))

end Kernel.Proof.ModelConstruction
